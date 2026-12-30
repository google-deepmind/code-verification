/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug01Witness
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify3a
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Mutated `SignalMessage::new` Contract for `Synthetic/Bug01` (`Bug01.SignalMessageNew`)

Proves the layout-generic `0-sorry` `AbiCallOk` contract `bug01_signal_message_new_ok` for the
patched `SignalMessage::new` machine code atom (`BugInjectionMutantAtoms`) compiled under
`synthetic-addr-key-leak`, where `addresses` is populated with `Some(mac_key.to_vec())` instead of
`serialize_addresses(sender, recipient)`. Matches `SpqrSendExtDeps.signalMessageNewCallSpec`
with `smBuild := bug01SignalMessageNew F` for arbitrary `ct`, `pqMsg`, `addrOwn`, and
`serializedAddrs`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace BugInjection.Proofs.Computational.Bug01.SignalMessageNew

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_mono bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memsetUninitSpec
)
open VerifiedLibraries.RustStd (
  rustDeallocSym rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey IdentityKey SignalMessage ProtoSignalMessage
  currentVersion versionByte serializeContent computeMac
)
open CryptoVerification.LibsignalProtoCodec (
  protoSignalCodec encodeBytesField encodeUint32Field encodeKey
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word PublicKeyAt IdentityKeyAt
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSpec_frameX16
  publicKeySerializeSpec_frameX30 public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys prostEncodeVarintVecAtom
  prostEncodeVarintCapSpec prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  encLenWireSignalMessageAtom varintLen varintLen_bounds optU32FieldLen optBytesFieldLen
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWireSignalMessageHdr ProtoWireSignalMessageAt protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec wireSignalMessageEncodedLenSpec_frameX16
  wireSignalMessageEncodedLenSpec_frameX30 wire_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacAtom computeMacPhysAfter computeMacSlotsAfter computeMacSpec
  computeMacSpec_frameX16 computeMacSpec_frameX30 compute_mac_atom_of_code_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed smNewSlotsNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  signalMessageNewSym protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed
  mallocPhysCost_le_stepPhys bytesMergeStepPhys_mono mallocSlotsCost_le_32
  spqrProto_encodeVarint_length encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
  reaches_forget_ptsTo reaches_mat_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (signalMessageNewCallSpec)
open BugInjection.Proofs.Computational.Tier1b.Bug01Witness (bug01SignalMessageNew)

abbrev bug01SmNewAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom

abbrev mutEncLenWireSmAtomId : AtomSep.ObjLink.AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId

abbrev mutEncodeVarintAtomId : AtomSep.ObjLink.AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutComputeMacAtomId : AtomSep.ObjLink.AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  wireSignalMessageEncodedLenSpec_frameX16 wireSignalMessageEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  computeMacSpec_frameX16 computeMacSpec_frameX30

/-! ## 1. Pure Helpers, Wire Header, & Budget Arithmetic -/

private theorem smNewStackNeed_ge_6144 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : 6144 ≤ smNewStackNeed m := by
  unfold smNewStackNeed; omega

private theorem smNewStackNeed_malloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : m.mallocStackNeed ≤ smNewStackNeed m - 384 := by
  unfold smNewStackNeed; simp only [Nat.max_def]; split <;> omega

private theorem smNewStackNeed_free {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : m.freeStackNeed ≤ smNewStackNeed m - 384 := by
  unfold smNewStackNeed; simp only [Nat.max_def]; split <;> omega

private theorem smNewStackNeed_pkser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : 32 + m.mallocStackNeed ≤ smNewStackNeed m - 384 := by
  unfold smNewStackNeed; simp only [Nat.max_def]; split <;> omega

private theorem smNewStackNeed_computeMac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    496 + max 4640 (max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ smNewStackNeed m - 384 := by
  unfold smNewStackNeed
  have h1 : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := by
    simp only [Nat.max_def]; split <;> omega
  have h2 : m.freeStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed := by
    simp only [Nat.max_def]; split <;> omega
  omega

private theorem word64_readSlice16_0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [AtomSep.readSlice_zero_full (by simp [AtomSep.Pure.leBytes64_length]),
      AtomSep.word64OfBytesLE_append_leBytes64_zero]

private theorem word64_readSlice16_8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [AtomSep.readSlice_zero_full (by simp [AtomSep.Pure.leBytes64_length]),
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem mov_w_trunc32 (x : BitVec 64) (c : BitVec 32) (h : x.truncate 32 = c) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 x))) = c.zeroExtend 64 := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc8_zext64 (v : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  bv_omega

private theorem bv64_add_bound {p : BitVec 64} {off n cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64) (h : off + n ≤ cap) :
    (p + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have := Nat.mod_le (p.toNat + off) (2 ^ 64)
  omega

private theorem zeroExtend64_trunc32_zeroExtend64 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) =
      BitVec.zeroExtend 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_zext64_u8 (v : BitVec 8) :
    BitVec.truncate 32 (v.zeroExtend 64) = v.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem versionByte_u64_trunc8 (ver : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
       BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ver <<< 4)))) = versionByte ver := by
  unfold versionByte currentVersion
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem bit63_false_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem eq_zero_of_bv64_beq_zero {n : Nat} (hlt : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : n = 0 := by
  rw [beq_iff_eq] at h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact ht

private theorem eq_zero_of_bv64_bne_false {n : Nat} (hlt : n < 2 ^ 64)
    (h : (BitVec.ofNat 64 n != 0#64) = false) : n = 0 := by
  rw [bne_eq_false_iff_eq] at h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact ht

private theorem simdCsEq_step' {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
    (h8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (h9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 := by
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨by rw [d8, h8, e8], by rw [d9, h9, e9], by rw [d10, h10, e10], by rw [d11, h11, e11],
         by rw [d12, h12, e12], by rw [d13, h13, e13], by rw [d14, h14, e14], by rw [d15, h15, e15]⟩

private def bug01WireHdr (pkBuf ctBuf pqBuf macBuf : BitVec 64)
    (ctLen pqLen : Nat) (counter prevCounter : BitVec 32) : ProtoWireSignalMessageHdr where
  ratchetKey := some ⟨33, pkBuf, 33⟩
  ciphertext := some ⟨ctLen, ctBuf, ctLen⟩
  pqRatchet := if pqLen = 0 then none else some ⟨pqLen, pqBuf, pqLen⟩
  addresses := some ⟨32, macBuf, 32⟩
  counter := some counter
  previousCounter := some prevCounter

private def bug01ProtoMsg (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (macKey : BitVec 256) : ProtoSignalMessage where
  ratchetKey := some srk.serialize
  counter := some counter
  previousCounter := some prevCounter
  ciphertext := some ct
  pqRatchet := if pqMsg.isEmpty then none else some pqMsg
  addresses := some (keyToBytes32 macKey)

private theorem bug01_encodedLen_eq (pkBuf ctBuf pqBuf macBuf : BitVec 64)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (macKey : BitVec 256) :
    protoWireSignalMessageEncodedLen
      (bug01WireHdr pkBuf ctBuf pqBuf macBuf ct.length pqMsg.length counter prevCounter) =
      (protoSignalCodec.encode (bug01ProtoMsg srk counter prevCounter ct pqMsg macKey)).length := by
  have hpk33 : srk.serialize.length = 33 := by simp [PublicKey.serialize, srk.bytes.toList_length]
  have hmk32 : (keyToBytes32 macKey).length = 32 := by simp [keyToBytes32]
  apply protoWireSignalMessageEncodedLen_eq
  · simp [bug01WireHdr, bug01ProtoMsg, hpk33]
  · rfl
  · rfl
  · rfl
  · cases pqMsg <;> simp [bug01WireHdr, bug01ProtoMsg]
  · simp [bug01WireHdr, bug01ProtoMsg, hmk32]

private theorem bug01_encodedLen_le (pkBuf ctBuf pqBuf macBuf : BitVec 64)
    (ctLen pqLen : Nat) (counter prevCounter : BitVec 32) :
    protoWireSignalMessageEncodedLen
      (bug01WireHdr pkBuf ctBuf pqBuf macBuf ctLen pqLen counter prevCounter) ≤
      ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen bug01WireHdr
  dsimp only [Option.map, optBytesFieldLen, optU32FieldLen]
  have h1 := (varintLen_bounds 33#64).2
  have h2 := (varintLen_bounds (counter.zeroExtend 64)).2
  have h3 := (varintLen_bounds (prevCounter.zeroExtend 64)).2
  have h4 := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2
  have h5 : optBytesFieldLen
      (Option.map WireVecSlot.len (if pqLen = 0 then none else some ⟨pqLen, pqBuf, pqLen⟩)) ≤
      11 + pqLen := by
    by_cases hp : pqLen = 0
    · simp [hp, optBytesFieldLen]
    · simp only [hp, ↓reduceIte, Option.map, optBytesFieldLen]
      have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; omega
  have h6 := (varintLen_bounds 32#64).2
  dsimp only [Option.map, optBytesFieldLen] at h5
  omega

private def pa1 (pa : Nat) : Nat := pa - mallocPhysCost 32 - mallocPhysCost 33
private def sa1 (sa : Nat) : Nat := sa - mallocSlotsCost 32 - mallocSlotsCost 33
private def pa2 (c pa : Nat) : Nat := if c = 0 then pa1 pa else pa1 pa - mallocPhysCost c
private def sa2 (c sa : Nat) : Nat := if c = 0 then sa1 sa else sa1 sa - mallocSlotsCost c
private def pa3 (c p pa : Nat) : Nat := if p = 0 then pa2 c pa else pa2 c pa - mallocPhysCost p
private def sa3 (c p sa : Nat) : Nat := if p = 0 then sa2 c sa else sa2 c sa - mallocSlotsCost p

private theorem bug01_budgets_ok (ctLen pqLen cap physAvail slotsAvail : Nat)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    let paEnc := pa3 ctLen pqLen physAvail - mallocPhysCost cap
    let saEnc := sa3 ctLen pqLen slotsAvail - mallocSlotsCost cap
    mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail ∧
    mallocPhysCost 33 ≤ physAvail - mallocPhysCost 32 ∧
    mallocSlotsCost 33 ≤ slotsAvail - mallocSlotsCost 32 ∧
    mallocPhysCost ctLen ≤ pa1 physAvail ∧ mallocSlotsCost ctLen ≤ sa1 slotsAvail ∧
    mallocPhysCost pqLen ≤ pa2 ctLen physAvail ∧ mallocSlotsCost pqLen ≤ sa2 ctLen slotsAvail ∧
    mallocPhysCost cap ≤ pa3 ctLen pqLen physAvail ∧ mallocSlotsCost cap ≤ sa3 ctLen pqLen slotsAvail ∧
    2 * mallocPhysCost 33 ≤ paEnc ∧ 2 * mallocSlotsCost 33 ≤ saEnc ∧
    mallocPhysCost ctLen ≤ computeMacPhysAfter paEnc ∧
    mallocSlotsCost ctLen ≤ computeMacSlotsAfter saEnc ∧
    mallocPhysCost pqLen ≤
      (if ctLen = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ctLen) ∧
    mallocSlotsCost pqLen ≤
      (if ctLen = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ctLen) ∧
    physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
      (let p1 := if ctLen = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ctLen
       if pqLen = 0 then p1 else p1 - mallocPhysCost pqLen) ∧
    slotsAvail - smNewSlotsNeed ≤
      (let s1 := if ctLen = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ctLen
       if pqLen = 0 then s1 else s1 - mallocSlotsCost pqLen) := by
  dsimp only [pa3, sa3, pa2, sa2, pa1, sa1]
  have hp32 : mallocPhysCost 32 ≤ 1081344 := by decide
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
  have hs32 : mallocSlotsCost 32 ≤ 32 := mallocSlotsCost_le_32 32
  have hs33 : mallocSlotsCost 33 ≤ 32 := mallocSlotsCost_le_32 33
  have hpc := mallocPhysCost_le_stepPhys ctLen
  have hpp := mallocPhysCost_le_stepPhys pqLen
  have hpcap : mallocPhysCost cap ≤ bytesMergeStepPhys (ctLen + pqLen + 256) :=
    Nat.le_trans (mallocPhysCost_le_stepPhys cap) (bytesMergeStepPhys_mono hcap_le)
  have hsc := mallocSlotsCost_le_32 ctLen
  have hsp := mallocSlotsCost_le_32 pqLen
  have hscap := mallocSlotsCost_le_32 cap
  unfold signalMessageNewPhysNeed at hphys ⊢
  unfold smNewSlotsNeed at hslots ⊢
  unfold computeMacPhysAfter computeMacSlotsAfter
  generalize (1081344 : Nat) = K at hphys hp32 hp33 ⊢
  generalize mallocPhysCost 32 = m32 at hp32 ⊢
  generalize mallocPhysCost 33 = m33 at hp33 ⊢
  generalize mallocSlotsCost 32 = s32 at hs32 ⊢
  generalize mallocSlotsCost 33 = s33 at hs33 ⊢
  generalize mallocPhysCost ctLen = mc at hpc ⊢
  generalize mallocPhysCost pqLen = mp at hpp ⊢
  generalize mallocPhysCost cap = mcap at hpcap ⊢
  generalize bytesMergeStepPhys ctLen = bc at hphys hpc ⊢
  generalize bytesMergeStepPhys pqLen = bp at hphys hpp ⊢
  generalize bytesMergeStepPhys (ctLen + pqLen + 256) = bcap at hphys hpcap ⊢
  generalize mallocSlotsCost ctLen = sc at hsc ⊢
  generalize mallocSlotsCost pqLen = sp at hsp ⊢
  generalize mallocSlotsCost cap = scap at hscap ⊢
  by_cases hc0 : ctLen = 0 <;> by_cases hp0 : pqLen = 0 <;>
    simp only [hc0, hp0, ↓reduceIte] <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

private theorem versionByte_u32_trunc8 (ver : BitVec 8) :
    (4#32 ||| ((BitVec.truncate 32 (ver.zeroExtend 64)) <<< 4)).truncate 8 =
      versionByte ver := by
  revert ver; decide

private theorem zext32_trunc8_eq (ver : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (ver.zeroExtend 64))) = ver := by
  revert ver; decide

private theorem bug01_serializeContent_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8)) (macKey : BitVec 256) :
    [versionByte ver] ++
      ([0x0a#8] ++ encodeVarint 33#64 ++ srk.serialize) ++
      ([0x10#8] ++ encodeVarint (counter.zeroExtend 64)) ++
      ([0x18#8] ++ encodeVarint (prevCounter.zeroExtend 64)) ++
      ([0x22#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct) ++
      (if pqMsg.length = 0 then []
       else [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg) ++
      ([0x32#8] ++ encodeVarint 32#64 ++ keyToBytes32 macKey) =
    serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg
      (some (keyToBytes32 macKey)) := by
  have hpk33 : srk.serialize.length = 33 := by simp [PublicKey.serialize, srk.bytes.toList_length]
  have hmk32 : (keyToBytes32 macKey).length = 32 := by simp [keyToBytes32]
  have hf1 : encodeBytesField 1 (some srk.serialize) =
      [0x0a#8] ++ encodeVarint 33#64 ++ srk.serialize := by
    rw [encodeBytesField_eq_spqr (by decide : encodeKey 1 .lengthDelimited = [0x0a#8]), hpk33]
  have hf2 : encodeUint32Field 2 (some counter) =
      [0x10#8] ++ encodeVarint (counter.zeroExtend 64) :=
    encodeUint32Field_eq_spqr (by decide : encodeKey 2 .varint = [0x10#8]) counter
  have hf3 : encodeUint32Field 3 (some prevCounter) =
      [0x18#8] ++ encodeVarint (prevCounter.zeroExtend 64) :=
    encodeUint32Field_eq_spqr (by decide : encodeKey 3 .varint = [0x18#8]) prevCounter
  have hf4 : encodeBytesField 4 (some ct) =
      [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct :=
    encodeBytesField_eq_spqr (by decide : encodeKey 4 .lengthDelimited = [0x22#8]) ct
  have hf5 : encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg) =
      if pqMsg.length = 0 then []
      else [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg := by
    cases pqMsg with
    | nil => rfl
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact encodeBytesField_eq_spqr (by decide : encodeKey 5 .lengthDelimited = [0x2a#8]) _
  have hf6 : encodeBytesField 6 (some (keyToBytes32 macKey)) =
      [0x32#8] ++ encodeVarint 32#64 ++ keyToBytes32 macKey := by
    rw [encodeBytesField_eq_spqr (by decide : encodeKey 6 .lengthDelimited = [0x32#8]), hmk32]
  unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
  dsimp only
  rw [hf1, hf2, hf3, hf4, hf5, hf6]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem ptsToU64_of_len8 (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

private theorem computeMac_length (F : ShaCompress) (s r : IdentityKey) (mk : BitVec 256)
    (msg : List (BitVec 8)) : (computeMac F s r mk msg).length = 8 := by
  unfold computeMac CryptoGames.HMAC.hmacSha256Trunc8 CryptoGames.HMAC.hmacWith
    CryptoGames.HMAC.sha256With
  have hvec_len (v : List.Vector (BitVec 32) 8) :
      (List.flatMap (CryptoGames.HMAC.toBEBytes 4) v.toList).length = 32 := by
    have h8 : ∀ xs : List (BitVec 32),
        (xs.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xt ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
          simp [CryptoGames.HMAC.toBEBytes]
        omega
    rw [h8, v.toList_length]
  simp only [List.length_take, hvec_len]; decide

private theorem ptsToU64_pair_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes64_length]

private theorem ptsToU32_pair_split (p : BitVec 64) (a b : BitVec 32) :
    ptsTo p .full (leBytes32 a ++ leBytes32 b) =
      (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  unfold ptsToU32
  rw [ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes32_length]

private theorem stackArgs_split (sp ctPtr localIkPtr remoteIkPtr pqMsgPtr : BitVec 64)
    (ctLen pqLen : Nat) :
    ptsTo sp .full
      (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ctLen) ++
       leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
       leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqLen)) =
      (ptsTo sp .full (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ctLen)) ∗
       ptsTo (sp + 0x10#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
       ptsTo (sp + 0x20#64) .full (leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqLen))) := by
  have hlen16 : ∀ x y : BitVec 64, (leBytes64 x ++ leBytes64 y).length = 16 := by
    intro x y; simp [AtomSep.Pure.leBytes64_length]
  let a := leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ctLen)
  let b := leBytes64 localIkPtr ++ leBytes64 remoteIkPtr
  let c := leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqLen)
  have h1 :
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ctLen) ++
        leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
        leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqLen) = a ++ (b ++ c) := by
    dsimp only [a, b, c]; simp only [List.append_assoc]
  have ha16 : a.length = 16 := hlen16 _ _
  have hb16 : b.length = 16 := hlen16 _ _
  have hc16 : c.length = 16 := hlen16 _ _
  rw [h1, ptsTo_append (bs1 := a) (bs2 := b ++ c) (by rw [ha16, List.length_append, hb16, hc16]; decide),
      ha16, ptsTo_append (bs1 := b) (bs2 := c) (by rw [hb16, hc16]; decide), hb16]
  simp only [BitVec.add_assoc]
  rfl

private def OptTmpBuf (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length

private theorem pack_protoWireSm (p pkBuf ctBuf pqBuf macBuf : BitVec 64)
    (ctLen pqLen : Nat) (counter prevCounter : BitVec 32)
    (hp : p.toNat + 0x70 ≤ 2 ^ 64) (hct63 : ctLen < 2 ^ 63) (hpq63 : pqLen < 2 ^ 63) :
    let pqCapW : BitVec 64 := if pqLen = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqLen
    (ptsTo p .full (leBytes64 33#64 ++ leBytes64 pkBuf) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 33#64 ++ leBytes64 (BitVec.ofNat 64 ctLen)) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 ctBuf ++ leBytes64 (BitVec.ofNat 64 ctLen)) ∗
     ptsTo (p + 0x30#64) .full (leBytes64 pqCapW ++ leBytes64 pqBuf) ∗
     ptsTo (p + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 32#64) ∗
     ptsTo (p + 0x50#64) .full (leBytes64 macBuf ++ leBytes64 32#64) ∗
     ptsTo (p + 0x60#64) .full (leBytes32 1#32 ++ leBytes32 counter) ∗
     ptsTo (p + 0x68#64) .full (leBytes32 1#32 ++ leBytes32 prevCounter)) ⊢
    ProtoWireSignalMessageAt p .full
      (bug01WireHdr pkBuf ctBuf pqBuf macBuf ctLen pqLen counter prevCounter) := by
  intro pqCapW
  simp only [ptsToU64_pair_split, ptsToU32_pair_split]
  have ha : ∀ k1 k2 : BitVec 64, (p + k1) + k2 = p + (k1 + k2) := fun _ _ => BitVec.add_assoc _ _ _
  have hc18 : (0x10#64 + 8#64 : BitVec 64) = 0x18#64 := rfl
  have hc28 : (0x20#64 + 8#64 : BitVec 64) = 0x28#64 := rfl
  have hc38 : (0x30#64 + 8#64 : BitVec 64) = 0x38#64 := rfl
  have hc48 : (0x40#64 + 8#64 : BitVec 64) = 0x48#64 := rfl
  have hc58 : (0x50#64 + 8#64 : BitVec 64) = 0x58#64 := rfl
  have hc64 : (0x60#64 + 4#64 : BitVec 64) = 0x64#64 := rfl
  have hc6c : (0x68#64 + 4#64 : BitVec 64) = 0x6c#64 := rfl
  simp only [ha, hc18, hc28, hc38, hc48, hc58, hc64, hc6c]
  unfold ProtoWireSignalMessageAt bug01WireHdr OptWireVecSlotAt OptU32WordAt
  dsimp only [pqCapW]
  have h0 : p.toNat + 24 ≤ 2 ^ 64 := by omega
  have h18 : (p + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h30 : (p + 0x30#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h48 : (p + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h60 : (p + 0x60#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
  have h68 : (p + 0x68#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
  have h33 : (33 : Nat) < 2 ^ 63 := by decide
  have h32 : (32 : Nat) < 2 ^ 63 := by decide
  by_cases hpq : pqLen = 0
  · simp only [hpq, ↓reduceIte]
    have htail : (ptsToU64 (p + 0x38#64) .full pqBuf ∗ ptsToU64 (p + 0x40#64) .full 0#64) =
        ptsTo (p + 0x38#64) .full (leBytes64 pqBuf ++ leBytes64 0#64) := by
      rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc]; rfl
    have ht16 : (leBytes64 pqBuf ++ leBytes64 0#64).length = 16 := by simp
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 p .full 33#64 ∗ ptsToU64 (p + 8#64) .full pkBuf ∗ ptsToU64 (p + 16#64) .full 33#64) ∗
          (ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 ctLen) ∗
            ptsToU64 (p + 0x20#64) .full ctBuf ∗
            ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 ctLen)) ∗
          (ptsToU64 (p + 0x30#64) .full vecNoneNicheWord ∗
            (ptsToU64 (p + 0x38#64) .full pqBuf ∗ ptsToU64 (p + 0x40#64) .full 0#64)) ∗
          (ptsToU64 (p + 0x48#64) .full 32#64 ∗ ptsToU64 (p + 0x50#64) .full macBuf ∗
            ptsToU64 (p + 0x58#64) .full 32#64) ∗
          (ptsToU32 (p + 0x60#64) .full 1#32 ∗ ptsToU32 (p + 0x64#64) .full counter) ∗
          (ptsToU32 (p + 0x68#64) .full 1#32 ∗ ptsToU32 (p + 0x6c#64) .full prevCounter)) ?_
    refine pure_sepConj_intro_left hp ?_
    refine sepConj_mono (pure_sepConj_intro_left ⟨h0, h33, h33⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨h18, hct63, hct63⟩ (by simp only [ha]; exact Entails.rfl))
      (sepConj_mono ?_
      (sepConj_mono (pure_sepConj_intro_left ⟨h48, h32, h32⟩ (by simp only [ha]; exact Entails.rfl))
      (sepConj_mono (pure_sepConj_intro_left h60 (by simp only [ha]; exact Entails.rfl))
        (pure_sepConj_intro_left h68 (by simp only [ha]; exact Entails.rfl))))))
    rw [htail]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 pqBuf ++ leBytes64 0#64))
    refine pure_sepConj_intro_left ⟨h30, ht16⟩ ?_
    simp only [ha]; exact Entails.rfl
  · simp only [hpq, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 p .full 33#64 ∗ ptsToU64 (p + 8#64) .full pkBuf ∗ ptsToU64 (p + 16#64) .full 33#64) ∗
          (ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 ctLen) ∗
            ptsToU64 (p + 0x20#64) .full ctBuf ∗
            ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 ctLen)) ∗
          (ptsToU64 (p + 0x30#64) .full (BitVec.ofNat 64 pqLen) ∗
            ptsToU64 (p + 0x38#64) .full pqBuf ∗
            ptsToU64 (p + 0x40#64) .full (BitVec.ofNat 64 pqLen)) ∗
          (ptsToU64 (p + 0x48#64) .full 32#64 ∗ ptsToU64 (p + 0x50#64) .full macBuf ∗
            ptsToU64 (p + 0x58#64) .full 32#64) ∗
          (ptsToU32 (p + 0x60#64) .full 1#32 ∗ ptsToU32 (p + 0x64#64) .full counter) ∗
          (ptsToU32 (p + 0x68#64) .full 1#32 ∗ ptsToU32 (p + 0x6c#64) .full prevCounter)) ?_
    refine pure_sepConj_intro_left hp ?_
    refine sepConj_mono (pure_sepConj_intro_left ⟨h0, h33, h33⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨h18, hct63, hct63⟩ (by simp only [ha]; exact Entails.rfl))
      (sepConj_mono (pure_sepConj_intro_left ⟨h30, hpq63, hpq63⟩ (by simp only [ha]; exact Entails.rfl))
      (sepConj_mono (pure_sepConj_intro_left ⟨h48, h32, h32⟩ (by simp only [ha]; exact Entails.rfl))
      (sepConj_mono (pure_sepConj_intro_left h60 (by simp only [ha]; exact Entails.rfl))
        (pure_sepConj_intro_left h68 (by simp only [ha]; exact Entails.rfl))))))

private theorem uninit_of_optWireVecSlot (p : BitVec 64) (opt : Option WireVecSlot) :
    OptWireVecSlotAt p .full opt ⊢ |==> ptsToUninit p 24 := by
  unfold OptWireVecSlotAt
  cases opt with
  | none =>
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hp, ht⟩ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
    have h2 := ptsTo_uninit_of_full (p + 8#64) tail
    simp only [AtomSep.Pure.leBytes64_length] at h1; rw [ht] at h2
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
    rw [show (24 : Nat) = 8 + 16 by decide, ptsToUninit_add (by omega)]
    exact Entails.rfl
  | some s =>
    refine pure_sepConj_elim_left fun ⟨hp, _, _⟩ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 (BitVec.ofNat 64 s.cap))
    have h2 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 s.bufPtr)
    have h3 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 (BitVec.ofNat 64 s.len))
    simp only [AtomSep.Pure.leBytes64_length] at h1 h2 h3
    refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
    have h16 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit (p + 8#64) 16 := by
      rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by bv_omega), BitVec.add_assoc]; rfl
    rw [h16, show (24 : Nat) = 8 + 16 by decide, ptsToUninit_add (by omega)]
    exact Entails.rfl

private theorem uninit_of_optU32Word (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptU32WordAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  unfold OptU32WordAt
  cases opt with
  | none =>
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp, hpad⟩ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes32 0#32)
    have h2 := ptsTo_uninit_of_full (p + 4#64) pad
    simp only [AtomSep.Pure.leBytes32_length] at h1; rw [hpad] at h2
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
    rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by omega)]
    exact Entails.rfl
  | some v =>
    refine pure_sepConj_elim_left fun hp => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes32 1#32)
    have h2 := ptsTo_uninit_of_full (p + 4#64) (leBytes32 v)
    simp only [AtomSep.Pure.leBytes32_length] at h1 h2
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
    rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by omega)]
    exact Entails.rfl

private theorem uninit_of_protoWireSm (p : BitVec 64) (hdr : ProtoWireSignalMessageHdr) :
    ProtoWireSignalMessageAt p .full hdr ⊢ |==> ptsToUninit p 0x70 := by
  unfold ProtoWireSignalMessageAt
  refine pure_sepConj_elim_left fun hp => ?_
  have hb := sepConj_mono (uninit_of_optWireVecSlot p hdr.ratchetKey)
    (sepConj_mono (uninit_of_optWireVecSlot (p + 0x18#64) hdr.ciphertext)
    (sepConj_mono (uninit_of_optWireVecSlot (p + 0x30#64) hdr.pqRatchet)
    (sepConj_mono (uninit_of_optWireVecSlot (p + 0x48#64) hdr.addresses)
    (sepConj_mono (uninit_of_optU32Word (p + 0x60#64) hdr.counter)
      (uninit_of_optU32Word (p + 0x68#64) hdr.previousCounter)))))
  refine Entails.trans hb ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
  have m1 : (ptsToUninit (p + 0x60#64) 8 ∗ ptsToUninit (p + 0x68#64) 8) =
      ptsToUninit (p + 0x60#64) 16 := by
    rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by bv_omega), BitVec.add_assoc]; rfl
  have m2 : (ptsToUninit (p + 0x48#64) 24 ∗ ptsToUninit (p + 0x60#64) 16) =
      ptsToUninit (p + 0x48#64) 40 := by
    rw [show (40 : Nat) = 24 + 16 by decide, ptsToUninit_add (by bv_omega), BitVec.add_assoc]; rfl
  have m3 : (ptsToUninit (p + 0x30#64) 24 ∗ ptsToUninit (p + 0x48#64) 40) =
      ptsToUninit (p + 0x30#64) 64 := by
    conv_rhs => arg 2; rw [show (64 : Nat) = 24 + 40 by decide]
    rw [ptsToUninit_add (by bv_omega), BitVec.add_assoc]; rfl
  have m4 : (ptsToUninit (p + 0x18#64) 24 ∗ ptsToUninit (p + 0x30#64) 64) =
      ptsToUninit (p + 0x18#64) 88 := by
    rw [show (88 : Nat) = 24 + 64 by decide, ptsToUninit_add (by bv_omega), BitVec.add_assoc]; rfl
  have m5 : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 88) = ptsToUninit p 0x70 := by
    rw [show (0x70 : Nat) = 24 + 88 by decide, ptsToUninit_add (by omega)]
  rw [m1, m2, m3, m4, m5]
  exact Entails.rfl

private theorem pack_signalMessageOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr pqOutBuf ctOutBuf serBuf macBuf : BitVec 64)
    (ver : BitVec 8) (macKey : BitVec 256) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg serBs pad7 : List (BitVec 8))
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63)
    (hser63 : serBs.length < 2 ^ 63) (hserPos : 0 < serBs.length)
    (hpqNe : pqOutBuf ≠ 0#64) (hpqBnd : pqOutBuf.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctNe : ctOutBuf ≠ 0#64) (hctBnd : ctOutBuf.toNat + ct.length ≤ 2 ^ 64)
    (hserNe : serBuf ≠ 0#64) (hserBnd : serBuf.toNat + serBs.length ≤ 2 ^ 64)
    (hmacNe : macBuf ≠ 0#64) (hmacBnd : macBuf.toNat + 32 ≤ 2 ^ 64)
    (sm : SignalMessage)
    (hsm_ver : sm.messageVersion = ver)
    (hsm_srk : sm.senderRatchetKey = srk)
    (hsm_ctr : sm.counter = counter)
    (hsm_prev : sm.previousCounter = prevCounter)
    (hsm_ct : sm.ciphertext = ct)
    (hsm_pq : sm.pqRatchet = pqMsg)
    (hsm_ser : sm.serialized = serBs)
    (hsm_addr : sm.addresses = some (keyToBytes32 macKey)) :
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pqMsg.length) ++ leBytes64 pqOutBuf) ∗
     ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqMsg.length) ++ leBytes64 ctOutBuf) ∗
     ptsTo (sretPtr + 0x20#64) .full (leBytes64 (BitVec.ofNat 64 ct.length) ++ leBytes64 serBuf) ∗
     ptsToU64 (sretPtr + 0x30#64) .full (BitVec.ofNat 64 serBs.length) ∗
     ptsToU128 (sretPtr + 0x38#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
     ptsToU128 (sretPtr + 0x48#64) .full (word128OfBytesLE srk.bytes.toList 16) ∗
     ptsTo (sretPtr + 0x58#64) .full (leBytes64 macBuf ++ leBytes64 32#64) ∗
     ptsTo (sretPtr + 0x68#64) .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
     ptsToU8 (sretPtr + 0x70#64) .full ver ∗
     ptsTo (sretPtr + 0x71#64) .full pad7 ∗
     OptTmpBuf block pqOutBuf pqMsg ∗
     OptTmpBuf block ctOutBuf ct ∗
     ptsTo serBuf .full serBs ∗ block serBuf serBs.length ∗
     ptsTo macBuf .full (keyToBytes32 macKey) ∗ block macBuf 32) ⊢
    SignalMessageResultOwn block sretPtr .full (.ok (sm, sm.addresses)) := by
  have ha : ∀ k1 k2 : BitVec 64, (sretPtr + k1) + k2 = sretPtr + (k1 + k2) :=
    fun _ _ => BitVec.add_assoc _ _ _
  have hsrk32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
  have hmk32 : (keyToBytes32 macKey).length = 32 := by simp [keyToBytes32]
  have hsrk_join :
      (ptsToU128 (sretPtr + 0x38#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
       ptsToU128 (sretPtr + 0x48#64) .full (word128OfBytesLE srk.bytes.toList 16)) =
      ptsTo (sretPtr + 0x38#64) .full srk.bytes.toList := by
    rw [ptsTo_split32_2Q (sretPtr + 0x38#64) .full srk.bytes.toList hsrk32, BitVec.add_assoc]; rfl
  simp only [ptsToU64_pair_split, ptsToU32_pair_split, ha,
    show (0x10#64 + 8#64 : BitVec 64) = 0x18#64 from rfl,
    show (0x20#64 + 8#64 : BitVec 64) = 0x28#64 from rfl,
    show (0x58#64 + 8#64 : BitVec 64) = 0x60#64 from rfl,
    show (0x68#64 + 4#64 : BitVec 64) = 0x6c#64 from rfl]
  unfold SignalMessageResultOwn SignalMessageOwn
  dsimp only
  rw [hsm_ver, hsm_srk, hsm_ctr, hsm_prev, hsm_ct, hsm_pq, hsm_ser, hsm_addr]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
  have h0 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have h18 : (sretPtr + 0x18#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have h28 : (sretPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have h38 : (sretPtr + 0x38#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h58 : (sretPtr + 0x58#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hvec_pq :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
       ptsToU64 (sretPtr + 8#64) .full pqOutBuf ∗
       ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
       OptTmpBuf block pqOutBuf pqMsg) ⊢
      RustVecU8Own block sretPtr .full pqMsg := by
    unfold RustVecU8Own OptTmpBuf
    refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
    refine Entails.trans ?_ (sepExists_intro _ pqOutBuf)
    refine pure_sepConj_intro_left ⟨h0, Nat.le_refl _, hpq63, hpqNe, hpqBnd⟩ ?_
    by_cases hp : pqMsg.length = 0
    · simp only [hp, ↓reduceIte]; sep_perm
    · simp only [hp, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_perm
  have hbox_ct :
      (ptsToU64 (sretPtr + 0x18#64) .full ctOutBuf ∗
       ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 ct.length) ∗
       OptTmpBuf block ctOutBuf ct) ⊢
      RustBoxSliceOwn block (sretPtr + 0x18#64) .full ct := by
    unfold RustBoxSliceOwn OptTmpBuf
    refine Entails.trans ?_ (sepExists_intro _ ctOutBuf)
    refine pure_sepConj_intro_left ⟨h18, hct63, hctNe, hctBnd⟩ ?_
    rw [ha]
    by_cases hc : ct.length = 0
    · simp only [hc, ↓reduceIte]; sep_perm
    · simp only [hc, ↓reduceIte]; sep_perm
  have hbox_ser :
      (ptsToU64 (sretPtr + 0x28#64) .full serBuf ∗
       ptsToU64 (sretPtr + 0x30#64) .full (BitVec.ofNat 64 serBs.length) ∗
       ptsTo serBuf .full serBs ∗ block serBuf serBs.length) ⊢
      RustBoxSliceOwn block (sretPtr + 0x28#64) .full serBs := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ serBuf)
    refine pure_sepConj_intro_left ⟨h28, hser63, hserNe, hserBnd⟩ ?_
    rw [ha]
    simp only [show serBs.length ≠ 0 by omega, ↓reduceIte]; sep_perm
  have hpk :
      (ptsToU128 (sretPtr + 0x38#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
       ptsToU128 (sretPtr + 0x48#64) .full (word128OfBytesLE srk.bytes.toList 16)) ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full srk := by
    unfold PublicKeyAt; rw [hsrk_join]; exact pure_sepConj_intro_left h38 Entails.rfl
  have hbox_addr :
      (ptsToU64 (sretPtr + 0x58#64) .full macBuf ∗
       ptsToU64 (sretPtr + 0x60#64) .full 32#64 ∗
       ptsTo macBuf .full (keyToBytes32 macKey) ∗ block macBuf 32) ⊢
      OptBoxSliceOwn block (sretPtr + 0x58#64) .full (some (keyToBytes32 macKey)) := by
    unfold OptBoxSliceOwn RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ macBuf)
    refine pure_sepConj_intro_left ⟨h58, by rw [hmk32]; decide, hmacNe, by rw [hmk32]; exact hmacBnd⟩ ?_
    rw [ha, hmk32]; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 8#64) .full pqOutBuf ∗
          ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          OptTmpBuf block pqOutBuf pqMsg) ∗
        (ptsToU64 (sretPtr + 0x18#64) .full ctOutBuf ∗
          ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 ct.length) ∗
          OptTmpBuf block ctOutBuf ct) ∗
        (ptsToU64 (sretPtr + 0x28#64) .full serBuf ∗
          ptsToU64 (sretPtr + 0x30#64) .full (BitVec.ofNat 64 serBs.length) ∗
          ptsTo serBuf .full serBs ∗ block serBuf serBs.length) ∗
        (ptsToU128 (sretPtr + 0x38#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
          ptsToU128 (sretPtr + 0x48#64) .full (word128OfBytesLE srk.bytes.toList 16)) ∗
        (ptsToU64 (sretPtr + 0x58#64) .full macBuf ∗
          ptsToU64 (sretPtr + 0x60#64) .full 32#64 ∗
          ptsTo macBuf .full (keyToBytes32 macKey) ∗ block macBuf 32) ∗
        (ptsToU32 (sretPtr + 0x68#64) .full counter ∗
          ptsToU32 (sretPtr + 0x6c#64) .full prevCounter ∗
          ptsToU8 (sretPtr + 0x70#64) .full ver ∗
          ptsTo (sretPtr + 0x71#64) .full pad7)) ?_
  exact sepConj_mono hvec_pq (sepConj_mono hbox_ct (sepConj_mono hbox_ser
    (sepConj_mono hpk (sepConj_mono hbox_addr Entails.rfl))))

private theorem bug01Sm_ignore_addrs (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a1 a2 : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    bug01SignalMessageNew F ver macKey a1 srk counter prevCounter ct localIk remoteIk pqMsg =
      bug01SignalMessageNew F ver macKey a2 srk counter prevCounter ct localIk remoteIk pqMsg := rfl

private theorem bug01Sm_ver (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).messageVersion = ver := rfl

private theorem bug01Sm_srk (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).senderRatchetKey = srk := rfl

private theorem bug01Sm_ctr (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).counter = counter := rfl

private theorem bug01Sm_prev (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).previousCounter = prevCounter := rfl

private theorem bug01Sm_ct (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).ciphertext = ct := rfl

private theorem bug01Sm_pq (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).pqRatchet = pqMsg := rfl

private theorem bug01Sm_ser (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).serialized =
      let body := serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg (some (keyToBytes32 macKey))
      body ++ computeMac F localIk remoteIk macKey body := rfl

private theorem bug01Sm_addr (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    (bug01SignalMessageNew F ver macKey a srk counter prevCounter ct localIk remoteIk pqMsg).addresses =
      some (keyToBytes32 macKey) := rfl

attribute [local irreducible]
  bug01SignalMessageNew CryptoGames.LibsignalSession.SignalMessage.new
  CryptoGames.LibsignalSession.computeMac CryptoGames.LibsignalSession.serializeContent
  CryptoGames.HMAC.hmacSha256Trunc8 CryptoGames.HMAC.sha256With

/-! ## 2. Bundled Callee Environment & Stage Lemmas -/

private structure SmNewEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl) : Prop where
  hpl : ProtocolPlacementCore pl
  rt : RuntimeSatisfiesModule pl
  hcore : ctx ⊢ ProtocolCoreCtx pl
  hcrypto : ctx ⊢ ProtocolCryptoCtx pl
  hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl
  hcomputeMac : ctx ⊢ CodeAtomLoaded computeMacAtom pl
  hcode : ctx ⊢ CodeAtomLoaded bug01SmNewAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hno_veneer : ∀ off, pl.veneerAt bug01SmNewAtom.id off = none
  henc : pl.atomAddr mutEncLenWireSmAtomId = pl.atomAddr encLenWireSignalMessageAtom.id
  hvar : pl.atomAddr mutEncodeVarintAtomId = pl.atomAddr prostEncodeVarintVecAtom.id
  hmac : pl.atomAddr mutComputeMacAtomId = pl.atomAddr computeMacAtom.id
  hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
    AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs)
  hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec

set_option maxHeartbeats 600000 in
private theorem stage4_write_sret_and_return {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (env : SmNewEnv (ctx := ctx) F m)
    (rb0 rb4 : MachineRegs) (reqStack : Nat)
    (macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (pkBuf ctTmpBuf pqTmpBuf pqOutBuf ctOutBuf serBuf macBuf : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg serBs : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (paFinal saFinal physAvail slotsAvail : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smNewStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp4 : rb4.sp = rb0.sp - 0x180#64) (hx29 : rb4.x29 = (rb0.sp - 0x180#64) + 0x120#64)
    (hx19 : rb4.x19 = 32#64) (hx20 : rb4.x20 = BitVec.ofNat 64 ct.length)
    (hx21 : rb4.x21 = pqOutBuf) (hx22 : rb4.x22 = sretPtr) (hx23 : rb4.x23 = macBuf)
    (hx24 : rb4.x24 = BitVec.ofNat 64 serBs.length) (hx25 : rb4.x25 = serBuf)
    (hx26 : rb4.x26 = ctOutBuf) (hx27 : rb4.x27 = BitVec.ofNat 64 pqMsg.length)
    (hx28 : rb4.x28 = 33#64) (hsimd4 : SimdCsEq rb0 rb4)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63)
    (hser63 : serBs.length < 2 ^ 63) (hserPos : 0 < serBs.length)
    (hpqNe : pqOutBuf ≠ 0#64) (hpqBnd : pqOutBuf.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctNe : ctOutBuf ≠ 0#64) (hctBnd : ctOutBuf.toNat + ct.length ≤ 2 ^ 64)
    (hserNe : serBuf ≠ 0#64) (hserBnd : serBuf.toNat + serBs.length ≤ 2 ^ 64)
    (hmacNe : macBuf ≠ 0#64) (hmacBnd : macBuf.toNat + 32 ≤ 2 ^ 64)
    (hpkNe : pkBuf ≠ 0#64) (hctTmpNe : ct.length ≠ 0 → ctTmpBuf ≠ 0#64)
    (hpqTmpNe : pqMsg.length ≠ 0 → pqTmpBuf ≠ 0#64)
    (hpa_ge : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ paFinal)
    (hsa_ge : slotsAvail - smNewSlotsNeed ≤ saFinal)
    (sm : SignalMessage)
    (hsm_ver : sm.messageVersion = ver) (hsm_srk : sm.senderRatchetKey = srk)
    (hsm_ctr : sm.counter = counter) (hsm_prev : sm.previousCounter = prevCounter)
    (hsm_ct : sm.ciphertext = ct) (hsm_pq : sm.pqRatchet = pqMsg)
    (hsm_ser : sm.serialized = serBs) (hsm_addr : sm.addresses = some (keyToBytes32 macKey)) :
    let fb := rb0.sp - 0x180#64
    let pqCapW : BitVec 64 := if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x4fc#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow fb (reqStack - 0x180) ∗
       ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
       ptsToU64 (fb + 0x8#64) .full srkPtr ∗
       ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
       ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
       ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
       ptsToUninit (fb + 0x38#64) 4 ∗
       ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
       ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
       ptsToU64 (fb + 0x48#64) .full ctPtr ∗
       ptsToU64 (fb + 0x50#64) .full pqCapW ∗
       ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
       ptsToUninit (fb + 0x60#64) 0xc0 ∗
       ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗
       ptsTo rb0.sp .full stackArgsBytes ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       PublicKeyAt srkPtr dqSrk srk ∗
       ptsTo ctPtr dqCt ct ∗
       IdentityKeyAt localIkPtr dqLik localIk ∗
       IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo pqMsgPtr dqPq pqMsg ∗
       addrOwn ∗
       ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
       OptTmpBuf m.Block ctTmpBuf ct ∗
       OptTmpBuf m.Block pqTmpBuf pqMsg ∗
       OptTmpBuf m.Block pqOutBuf pqMsg ∗
       OptTmpBuf m.Block ctOutBuf ct ∗
       ptsTo serBuf .full serBs ∗ m.Block serBuf serBs.length ∗
       ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
       m.Heap paFinal saFinal)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
            slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
          ptsTo rb0.sp .full stackArgsBytes ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          addrOwn ∗
          m.Heap physAfter slotsAfter) := by
  intro fb pqCapW stackArgsBytes
  have hcode := env.hcode
  have v540 := env.hno_veneer 0x540
  have v554 := env.hno_veneer 0x554
  have v588 := env.hno_veneer 0x588
  have hsrk32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
  have hpk33 : srk.serialize.length = 33 := by simp [PublicKey.serialize, hsrk32]
  have h6144 := smNewStackNeed_ge_6144 m
  have hsp_sub : fb.toNat = rb0.sp.toNat - 0x180 := by
    dsimp only [fb]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 384 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod16 : fb.toNat % 16 = 0 := by have := hsp0.1; omega
  have hreq_sub : 0x180 ≤ reqStack := by omega
  have hreq_ge : 5760 ≤ reqStack - 0x180 := by omega
  have hfree_stk : m.freeStackNeed ≤ reqStack - 0x180 :=
    Nat.le_trans (smNewStackNeed_free m) (Nat.sub_le_sub_right hsp0.2.1 384)
  -- Split `ptsToUninit sretPtr 120` into exact store chunks `[16, 16, 16, 8, 16, 16, 16, 8, 1, 7]`.
  have hsret_split : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗
       ptsToUninit (sretPtr + 0x20#64) 16 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗
       ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗
       ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 8 ∗
       ptsToUninit (sretPtr + 0x70#64) 1 ∗ ptsToUninit (sretPtr + 0x71#64) 7) := by
    rw [show (120 : Nat) = 16 + (16 + (16 + (8 + (16 + (16 + (16 + (8 + (1 + 7)))))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  rw [hsret_split]
  refine reaches_mat_uninit (sretPtr + 0x71#64) 7 (by sep_perm) fun pad7 hpad7 => ?_
  have hpub_open : PublicKeyAt srkPtr dqSrk srk ⊢
      ⌜srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
      ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16) := by
    unfold PublicKeyAt; rw [ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]; exact Entails.rfl
  sep_rw [hpub_open]
  sym_open_inv as ⟨hsrkBnd⟩
  have hrb4_eq : rb4 = { rb4 with
      x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x21 := pqOutBuf, x22 := sretPtr,
      x23 := macBuf, x24 := BitVec.ofNat 64 serBs.length, x25 := serBuf, x26 := ctOutBuf,
      x27 := BitVec.ofNat 64 pqMsg.length, x28 := 33#64, x29 := fb + 0x120#64, sp := fb } := by
    cases rb4; dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp4
    rw [hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp4]
  rw [hrb4_eq] at hsimd4 ⊢
  -- Step `0x4fc .. 0x540`: write all fields of `SignalMessage` into `sretPtr` & resolve `cbz x28` (`33 ≠ 0`)!
  sym_steps
  · -- `0x540`: `__rust_dealloc(pkBuf, 33, 1)`.
    have hpk_uninit : ptsTo pkBuf .full srk.serialize ⊢ |==> ptsToUninit pkBuf 33 := by
      rw [← hpk33]; exact ptsTo_uninit_of_full pkBuf srk.serialize
    refine Reaches.bupd_left
      (Entails.trans (by sep_perm : _ ⊢ ptsTo pkBuf .full srk.serialize ∗ _)
        (Entails.trans (sepConj_mono_left _ hpk_uninit) (bupd_frame_r _ _))) ?_
    have hdealloc_pk := dealloc_no_refund_in_runtime_ctx m pkBuf 33 paFinal saFinal
      env.hpl env.hrt env.hm
    sym_call hdealloc_pk
    have hsimd_pk : SimdCsEq rb0 _ := simdCsEq_step' hsimd4 hcs
    -- `0x544`: `ldr x0, [sp, #0x58]; cbz x20, 0x558`.
    sym_steps
    -- Helper continuation from `0x558` (handles `pqMsg = []` vs `pqMsg ≠ []`).
    have hcont_558 : ∀ (rb558 : MachineRegs),
        rb558.sp = fb → rb558.x29 = fb + 0x120#64 →
        SimdCsEq rb0 rb558 →
        Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x558#64)
          (ctx ∗ regsOwn rb558 ∗ StackBelow fb (reqStack - 0x180) ∗
           ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
           ptsToU64 (fb + 0x8#64) .full srkPtr ∗
           ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
           ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
           ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
           ptsToUninit (fb + 0x38#64) 4 ∗
           ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
           ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
           ptsToU64 (fb + 0x48#64) .full ctPtr ∗
           ptsToU64 (fb + 0x50#64) .full pqCapW ∗
           ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
           ptsToUninit (fb + 0x60#64) 0xc0 ∗
           ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
           ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
           ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
           ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
           ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
           SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
           ptsTo rb0.sp .full stackArgsBytes ∗
           ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
           PublicKeyAt srkPtr dqSrk srk ∗
           ptsTo ctPtr dqCt ct ∗
           IdentityKeyAt localIkPtr dqLik localIk ∗
           IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
           ptsTo pqMsgPtr dqPq pqMsg ∗
           addrOwn ∗
           OptTmpBuf m.Block pqTmpBuf pqMsg ∗
           m.Heap paFinal saFinal)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
            ∃ₛ physAfter slotsAfter : Nat,
              ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
                slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
              SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
              ptsTo rb0.sp .full stackArgsBytes ∗
              ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
              PublicKeyAt srkPtr dqSrk srk ∗
              ptsTo ctPtr dqCt ct ∗
              IdentityKeyAt localIkPtr dqLik localIk ∗
              IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
              ptsTo pqMsgPtr dqPq pqMsg ∗
              addrOwn ∗
              m.Heap physAfter slotsAfter) := by
      intro rb558 hsp558 hx29_558 hsimd558
      have hrb558_eq : rb558 = { rb558 with x29 := fb + 0x120#64, sp := fb } := by
        cases rb558; dsimp only at hsp558 hx29_558; rw [hsp558, hx29_558]
      rw [hrb558_eq] at hsimd558 ⊢
      -- Helper to reclaim the entire `0x180`-byte stack frame once all local reads finish!
      have hreclaim_frame :
          (StackBelow fb (reqStack - 0x180) ∗
           ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
           ptsToU64 (fb + 0x8#64) .full srkPtr ∗
           ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
           ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
           ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
           ptsToUninit (fb + 0x38#64) 4 ∗
           ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
           ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
           ptsToU64 (fb + 0x48#64) .full ctPtr ∗
           ptsToU64 (fb + 0x50#64) .full pqCapW ∗
           ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
           ptsToUninit (fb + 0x60#64) 0xc0 ∗
           ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
           ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
           ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
           ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
           ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
          |==> StackBelow rb0.sp reqStack := by
        have hjoin_uninit :
            (ptsToUninit fb 8 ∗ ptsToUninit (fb + 0x8#64) 8 ∗ ptsToUninit (fb + 0x10#64) 8 ∗
             ptsToUninit (fb + 0x18#64) 16 ∗ ptsToUninit (fb + 0x28#64) 16 ∗
             ptsToUninit (fb + 0x38#64) 4 ∗ ptsToUninit (fb + 0x3c#64) 4 ∗
             ptsToUninit (fb + 0x40#64) 8 ∗ ptsToUninit (fb + 0x48#64) 8 ∗
             ptsToUninit (fb + 0x50#64) 8 ∗ ptsToUninit (fb + 0x58#64) 8 ∗
             ptsToUninit (fb + 0x60#64) 0xc0 ∗
             ptsToUninit (fb + 0x120#64) 16 ∗ ptsToUninit (fb + 0x130#64) 16 ∗
             ptsToUninit (fb + 0x140#64) 16 ∗ ptsToUninit (fb + 0x150#64) 16 ∗
             ptsToUninit (fb + 0x160#64) 16 ∗ ptsToUninit (fb + 0x170#64) 16) =
            ptsToUninit fb 0x180 := by
          have hb_lt := rb0.sp.isLt
          have hadd : ∀ a b : Nat, a + b ≤ 0x180 →
              (ptsToUninit (fb + BitVec.ofNat 64 a) b) = ptsToUninit (fb + BitVec.ofNat 64 a) b :=
            fun _ _ _ => rfl
          rw [show (0x180 : Nat) = 8 + (8 + (8 + (16 + (16 + (4 + (4 + (8 + (8 + (8 + (8 +
                (0xc0 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))))))) by decide]
          repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
          rfl
        have hb1 := ptsTo_uninit_of_full fb (leBytes32 counter ++ leBytes32 prevCounter)
        have hb2 := ptsTo_uninit_of_full (fb + 0x8#64) (leBytes64 srkPtr)
        have hb3 := ptsTo_uninit_of_full (fb + 0x10#64) (leBytes64 localIkPtr)
        have hb4 := ptsTo_uninit_of_full (fb + 0x18#64) (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr)
        have hb5 := ptsTo_uninit_of_full (fb + 0x28#64) (leBytes64 pqTmpBuf ++ leBytes64 pkBuf)
        have hb6 := ptsTo_uninit_of_full (fb + 0x3c#64) (leBytes32 (BitVec.truncate 32 (ver.zeroExtend 64)))
        have hb7 := ptsTo_uninit_of_full (fb + 0x40#64) (leBytes64 pqMsgPtr)
        have hb8 := ptsTo_uninit_of_full (fb + 0x48#64) (leBytes64 ctPtr)
        have hb9 := ptsTo_uninit_of_full (fb + 0x50#64) (leBytes64 pqCapW)
        have hb10 := ptsTo_uninit_of_full (fb + 0x58#64) (leBytes64 ctTmpBuf)
        have hb11 := ptsTo_uninit_of_full (fb + 0x120#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
        have hb12 := ptsTo_uninit_of_full (fb + 0x130#64) (leBytes64 rb0.x28 ++ leBytes64 rb0.x27)
        have hb13 := ptsTo_uninit_of_full (fb + 0x140#64) (leBytes64 rb0.x26 ++ leBytes64 rb0.x25)
        have hb14 := ptsTo_uninit_of_full (fb + 0x150#64) (leBytes64 rb0.x24 ++ leBytes64 rb0.x23)
        have hb15 := ptsTo_uninit_of_full (fb + 0x160#64) (leBytes64 rb0.x22 ++ leBytes64 rb0.x21)
        have hb16 := ptsTo_uninit_of_full (fb + 0x170#64) (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
        simp only [List.length_append, AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16
        refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hb1 (sepConj_mono hb2
          (sepConj_mono hb3 (sepConj_mono hb4 (sepConj_mono hb5 (sepConj_mono (AtomSep.bupd_intro _)
          (sepConj_mono hb6 (sepConj_mono hb7 (sepConj_mono hb8 (sepConj_mono hb9
          (sepConj_mono hb10 (sepConj_mono (AtomSep.bupd_intro _) (sepConj_mono hb11
          (sepConj_mono hb12 (sepConj_mono hb13 (sepConj_mono hb14 (sepConj_mono hb15 hb16)))))))))))))))))) ?_
        -- Collapse the nested `|==>` modalities cleanly.
        have hcol :
            ((|==> ptsToUninit fb 8) ∗ (|==> ptsToUninit (fb + 0x8#64) 8) ∗
             (|==> ptsToUninit (fb + 0x10#64) 8) ∗ (|==> ptsToUninit (fb + 0x18#64) 16) ∗
             (|==> ptsToUninit (fb + 0x28#64) 16) ∗ (|==> ptsToUninit (fb + 0x38#64) 4) ∗
             (|==> ptsToUninit (fb + 0x3c#64) 4) ∗ (|==> ptsToUninit (fb + 0x40#64) 8) ∗
             (|==> ptsToUninit (fb + 0x48#64) 8) ∗ (|==> ptsToUninit (fb + 0x50#64) 8) ∗
             (|==> ptsToUninit (fb + 0x58#64) 8) ∗ (|==> ptsToUninit (fb + 0x60#64) 0xc0) ∗
             (|==> ptsToUninit (fb + 0x120#64) 16) ∗ (|==> ptsToUninit (fb + 0x130#64) 16) ∗
             (|==> ptsToUninit (fb + 0x140#64) 16) ∗ (|==> ptsToUninit (fb + 0x150#64) 16) ∗
             (|==> ptsToUninit (fb + 0x160#64) 16) ∗ (|==> ptsToUninit (fb + 0x170#64) 16)) ⊢
            |==> ptsToUninit fb 0x180 := by
          rw [← hjoin_uninit]
          iterate 17 (refine Entails.trans ?_ (AtomSep.bupd_sepConj _ _); refine sepConj_mono Entails.rfl ?_)
          exact Entails.rfl
        refine Entails.trans (sepConj_mono_right _ hcol) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
        have hsb := AtomSep.stackBelow_free_uninit (sp := rb0.sp) (rem := reqStack - 0x180)
          (frame := 0x180) (by omega)
        rw [show (reqStack - 0x180) + 0x180 = reqStack by omega] at hsb
        rw [← hsb]; exact Entails.rfl
      sym_steps
      sym_branch hpq_end
      · -- `pqCapW = -1#64` (i.e. `pqMsg.length = 0`): jump to `0x58c`, restore regs, `ret`!
        have hpq0 : pqMsg.length = 0 := by
          by_contra hne
          dsimp only [pqCapW] at hpq_end
          simp only [hne, ↓reduceIte] at hpq_end
          simp only [beq_iff_eq] at hpq_end
          have h1 : BitVec.ofNat 64 pqMsg.length + 1#64 = 0#64 := by bv_omega
          have ht := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pqMsg.length < 2 ^ 64)] at ht
          omega
        sym_steps
        -- Reclaim the 0x180-byte frame before `ret`.
        refine Reaches.bupd_left
          (Entails.trans (by sep_perm : _ ⊢ (StackBelow fb (reqStack - 0x180) ∗ _) ∗ _)
            (Entails.trans (sepConj_mono_left _ hreclaim_frame) (bupd_frame_r _ _))) ?_
        have hsimd_end := simdCsEq_v8_15 hsimd558
        rcases hsimd_end with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
        have hfb_add : fb + 0x180#64 = rb0.sp := by dsimp [fb]; bv_omega
        rw [hfb_add]
        sym_ret
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ paFinal)
        refine Entails.trans ?_ (sepExists_intro _ saFinal)
        refine pure_sepConj_intro_left ⟨hpa_ge, hsa_ge⟩ ?_
        unfold OptTmpBuf; simp only [hpq0, ↓reduceIte, emp_sepConj]; sep_perm
      · -- `pqCapW ≠ -1#64` (i.e. `pqMsg.length ≠ 0`): restore regs, tail-call `b __rust_dealloc`!
        have hpq_ne : pqMsg.length ≠ 0 := by
          intro h0; dsimp only [pqCapW] at hpq_end; simp [h0, vecNoneNicheWord] at hpq_end
        -- Step `0x564 .. 0x584` (up to `b __rust_dealloc` at `0x588`).
        sym_steps to 0x588
        -- Reclaim the 0x180-byte frame, then take the single tail-jump `0x588`!
        refine Reaches.bupd_left
          (Entails.trans (by sep_perm : _ ⊢ (StackBelow fb (reqStack - 0x180) ∗ _) ∗ _)
            (Entails.trans (sepConj_mono_left _ hreclaim_frame) (bupd_frame_r _ _))) ?_
        sym_step
        sym_bind_regs rbTail
        have hsimd_end := simdCsEq_v8_15 hsimd558
        rcases hsimd_end with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
        have hcsTail : CalleeSavedPreserved rb0 rbTail := by
          refine { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                   x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                   x27_eq := rfl, x28_eq := rfl, x29_eq := rfl,
                   sp_eq := by simp only [rbTail, fb]; bv_omega,
                   d8_eq := dv8, d9_eq := dv9, d10_eq := dv10, d11_eq := dv11,
                   d12_eq := dv12, d13_eq := dv13, d14_eq := dv14, d15_eq := dv15 }
        -- Unfold `OptTmpBuf` on `pqTmpBuf`, turn `ptsTo pqTmpBuf .full pqMsg` into `ptsToUninit`!
        have hpq_uninit : OptTmpBuf m.Block pqTmpBuf pqMsg ⊢
            |==> (ptsToUninit pqTmpBuf pqMsg.length ∗ m.Block pqTmpBuf pqMsg.length) := by
          unfold OptTmpBuf; simp only [hpq_ne, ↓reduceIte]
          exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full pqTmpBuf pqMsg))
            (bupd_frame_r _ _)
        refine Reaches.bupd_left
          (Entails.trans (by sep_perm : _ ⊢ OptTmpBuf m.Block pqTmpBuf pqMsg ∗ _)
            (Entails.trans (sepConj_mono_left _ hpq_uninit) (bupd_frame_r _ _))) ?_
        have hdealloc_pq := dealloc_no_refund_in_runtime_ctx m pqTmpBuf pqMsg.length paFinal saFinal
          env.hpl env.hrt env.hm
        let PostFrame :=
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
          ptsTo rb0.sp .full stackArgsBytes ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          addrOwn
        have hcall := (hdealloc_pq.frame PostFrame) rbTail reqStack
          (hcsTail.sp_eq ▸ hsp0.1) (by dsimp only [AbiSpec.frame, freeBlockNoRefundSpec]; omega)
        dsimp only [AbiSpec.frame, freeBlockNoRefundSpec] at hcall
        have hpq_pure : rbTail.x0 = pqTmpBuf ∧ pqTmpBuf ≠ 0#64 :=
          ⟨rfl, hpqTmpNe hpq_ne⟩
        have hx30_tail : rbTail.x30 = rb0.x30 := rfl
        rw [hcsTail.sp_eq, hx30_tail, pure_eq_emp hpq_pure, emp_sepConj] at hcall
        refine Reaches.mono_pre (by dsimp only [PostFrame]; sep_perm) (Reaches.mono_post ?_ hcall)
        intro pc'
        refine sepConj_mono_right _ (sepExists_mono fun rb2 =>
          pure_sepConj_elim_left fun hcs2 =>
            pure_sepConj_intro_left (CalleeSavedPreserved.trans hcsTail hcs2) ?_)
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ paFinal)
        refine Entails.trans ?_ (sepExists_intro _ saFinal)
        refine pure_sepConj_intro_left ⟨hpa_ge, hsa_ge⟩ ?_
        dsimp only [PostFrame]; sep_perm
    -- Back at `0x548`: branch on `cbz x20, 0x558`.
    have hpack_sm := pack_signalMessageOwn m.Block sretPtr pqOutBuf ctOutBuf serBuf macBuf
      ver macKey srk counter prevCounter ct pqMsg serBs pad7
      hsret120 hpad7 hct63 hpq63 hser63 hserPos hpqNe hpqBnd hctNe hctBnd hserNe hserBnd
      hmacNe hmacBnd sm hsm_ver hsm_srk hsm_ctr hsm_prev hsm_ct hsm_pq hsm_ser hsm_addr
    have hpack_srk :
        (ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
         ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16)) ⊢
        PublicKeyAt srkPtr dqSrk srk := by
      unfold PublicKeyAt; rw [← ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
      exact pure_sepConj_intro_left hsrkBnd Entails.rfl
    sym_branch hct_z
    · -- `ct.length = 0`: jump directly to `0x558`!
      have hct0 : ct.length = 0 := eq_zero_of_bv64_beq_zero (by omega) hct_z
      sym_bind_regs rbH
      refine Reaches.mono_pre ?_ (hcont_558 rbH rfl rfl hsimd_pk)
      rw [trunc8_zext64]
      sep_rw [hpack_sm]; sep_rw [hpack_srk]
      unfold OptTmpBuf; simp only [hct0, ↓reduceIte, emp_sepConj]; sep_perm
    · -- `ct.length ≠ 0`: call `__rust_dealloc(ctTmpBuf, ct.length, 1)` at `0x554`, then `0x558`!
      have hct_ne : ct.length ≠ 0 := by intro h0; simp [h0] at hct_z
      sym_steps
      have hct_uninit : OptTmpBuf m.Block ctTmpBuf ct ⊢
          |==> (ptsToUninit ctTmpBuf ct.length ∗ m.Block ctTmpBuf ct.length) := by
        unfold OptTmpBuf; simp only [hct_ne, ↓reduceIte]
        exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ctTmpBuf ct))
          (bupd_frame_r _ _)
      refine Reaches.bupd_left
        (Entails.trans (by sep_perm : _ ⊢ OptTmpBuf m.Block ctTmpBuf ct ∗ _)
          (Entails.trans (sepConj_mono_left _ hct_uninit) (bupd_frame_r _ _))) ?_
      have hdealloc_ct := dealloc_no_refund_in_runtime_ctx m ctTmpBuf ct.length paFinal saFinal
        env.hpl env.hrt env.hm
      have hctTNe : ctTmpBuf ≠ 0#64 := hctTmpNe hct_ne
      sym_call hdealloc_ct
      have hsimd_ct : SimdCsEq rb0 _ := simdCsEq_step hsimd_pk hcs
      sym_bind_regs rbH
      refine Reaches.mono_pre ?_ (hcont_558 rbH rfl rfl hsimd_ct)
      rw [trunc8_zext64]
      sep_rw [hpack_sm]; sep_rw [hpack_srk]; sep_perm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
/-- Stage 3 (`0x3b4 .. 0x4fc`): calls `compute_mac`, stores the 8-byte MAC into `serBuf`,
skips `realloc` (`cap = len`), copies `ct` and `pqMsg` for the output `SignalMessage`, and
hands off to `stage4_write_sret_and_return`. -/
private theorem stage3_mac_and_copies {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (env : SmNewEnv (ctx := ctx) F m)
    (rb0 rb3 : MachineRegs) (reqStack : Nat)
    (macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (pkBuf ctTmpBuf pqTmpBuf serBuf macBuf : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg body : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (paEnc saEnc physAvail slotsAvail : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smNewStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp3 : rb3.sp = rb0.sp - 0x180#64) (hx29 : rb3.x29 = (rb0.sp - 0x180#64) + 0x120#64)
    (hx19 : rb3.x19 = 32#64) (hx20 : rb3.x20 = BitVec.ofNat 64 ct.length)
    (hx22 : rb3.x22 = sretPtr) (hx23 : rb3.x23 = macBuf)
    (hx24 : rb3.x24 = BitVec.ofNat 64 body.length) (hx25 : rb3.x25 = serBuf)
    (hx27 : rb3.x27 = BitVec.ofNat 64 pqMsg.length) (hx28 : rb3.x28 = 33#64)
    (hsimd3 : SimdCsEq rb0 rb3)
    (hmacKeyBnd : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hctPtrBnd : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqPtrBnd : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hctMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hbodyLen_le : body.length + 8 ≤ ct.length + pqMsg.length + 256)
    (hmacNe : macBuf ≠ 0#64) (hmacBnd : macBuf.toNat + 32 ≤ 2 ^ 64)
    (hpkNe : pkBuf ≠ 0#64) (hctTmpNe : ct.length ≠ 0 → ctTmpBuf ≠ 0#64)
    (hpqTmpNe : pqMsg.length ≠ 0 → pqTmpBuf ≠ 0#64)
    (hbody_eq : body = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg
      (some (keyToBytes32 macKey)))
    (hpa_mac : 2 * mallocPhysCost 33 ≤ paEnc) (hsa_mac : 2 * mallocSlotsCost 33 ≤ saEnc)
    (hpa_ct : mallocPhysCost ct.length ≤ computeMacPhysAfter paEnc)
    (hsa_ct : mallocSlotsCost ct.length ≤ computeMacSlotsAfter saEnc)
    (hpa_pq : mallocPhysCost pqMsg.length ≤
      if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length)
    (hsa_pq : mallocSlotsCost pqMsg.length ≤
      if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length)
    (hpa_fin : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤
      (let p1 := if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length
       if pqMsg.length = 0 then p1 else p1 - mallocPhysCost pqMsg.length))
    (hsa_fin : slotsAvail - smNewSlotsNeed ≤
      (let s1 := if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length
       if pqMsg.length = 0 then s1 else s1 - mallocSlotsCost pqMsg.length)) :
    let fb := rb0.sp - 0x180#64
    let cap := body.length + 8
    let pqCapW : BitVec 64 := if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length
    let sm := bug01SignalMessageNew F ver macKey none srk counter prevCounter ct localIk remoteIk pqMsg
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow fb (reqStack - 0x180) ∗
       ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
       ptsToU64 (fb + 0x8#64) .full srkPtr ∗
       ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
       ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
       ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
       ptsToUninit (fb + 0x38#64) 4 ∗
       ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
       ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
       ptsToU64 (fb + 0x48#64) .full ctPtr ∗
       ptsToU64 (fb + 0x50#64) .full pqCapW ∗
       ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
       ptsToUninit (fb + 0x60#64) 0x70 ∗
       VecU8CapOwn (fb + 0xd0#64) serBuf cap body ∗
       ptsToUninit (fb + 0xe8#64) 48 ∗
       ptsToUninit (fb + 0x118#64) 8 ∗
       ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗
       ptsTo rb0.sp .full stackArgsBytes ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       PublicKeyAt srkPtr dqSrk srk ∗
       ptsTo ctPtr dqCt ct ∗
       IdentityKeyAt localIkPtr dqLik localIk ∗
       IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo pqMsgPtr dqPq pqMsg ∗
       addrOwn ∗
       ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
       OptTmpBuf m.Block ctTmpBuf ct ∗
       OptTmpBuf m.Block pqTmpBuf pqMsg ∗
       m.Block serBuf cap ∗
       ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
       m.Heap paEnc saEnc)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
            slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
          ptsTo rb0.sp .full stackArgsBytes ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          addrOwn ∗
          m.Heap physAfter slotsAfter) := by
  intro fb cap pqCapW sm stackArgsBytes
  have hcode := env.hcode
  have v3cc := env.hno_veneer 0x3cc
  have v420 := env.hno_veneer 0x420
  have v42c := env.hno_veneer 0x42c
  have v440 := env.hno_veneer 0x440
  have v448 := env.hno_veneer 0x448
  have v454 := env.hno_veneer 0x454
  have v468 := env.hno_veneer 0x468
  have hmax_lt : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hct63 : ct.length < 2 ^ 63 := by omega
  have hpq63 : pqMsg.length < 2 ^ 63 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hbody58 : body.length < 2 ^ 58 := by omega
  -- Unpack `VecU8CapOwn (fb + 0xd0) serBuf cap body`.
  unfold VecU8CapOwn
  sym_open_inv as ⟨hvec24, _, _, _, hserNe, hserBnd⟩
  have h6144 := smNewStackNeed_ge_6144 m
  have hsp_sub : fb.toNat = rb0.sp.toNat - 0x180 := by
    dsimp only [fb]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 384 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod16 : fb.toNat % 16 = 0 := by have := hsp0.1; omega
  have hreq_ge : 5760 ≤ reqStack - 0x180 := by omega
  have hmalloc_stk : m.mallocStackNeed ≤ reqStack - 0x180 :=
    Nat.le_trans (smNewStackNeed_malloc m) (Nat.sub_le_sub_right hsp0.2.1 384)
  have hfree_stk : m.freeStackNeed ≤ reqStack - 0x180 :=
    Nat.le_trans (smNewStackNeed_free m) (Nat.sub_le_sub_right hsp0.2.1 384)
  have hsret48 : (fb + 0xe8#64).toNat + 48 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt; bv_omega
  have hser_body_bnd : serBuf.toNat + body.length ≤ 2 ^ 64 := by omega
  -- Step `0x3b4 .. 0x3cc`: prepare args & call `compute_mac`!
  rw [ptsToU64_pair_split (fb + 0x18#64) remoteIkPtr macKeyPtr]
  have hrb3_eq : rb3 = { rb3 with
      x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x22 := sretPtr, x23 := macBuf,
      x24 := BitVec.ofNat 64 body.length, x25 := serBuf, x27 := BitVec.ofNat 64 pqMsg.length,
      x28 := 33#64, x29 := fb + 0x120#64, sp := fb } := by
    cases rb3; dsimp only at hx19 hx20 hx22 hx23 hx24 hx25 hx27 hx28 hx29 hsp3
    rw [hx19, hx20, hx22, hx23, hx24, hx25, hx27, hx28, hx29, hsp3]
  rw [hrb3_eq] at hsimd3 ⊢
  sym_steps
  have hcmac : AbiCallOk onExit (pl.atomAddr mutComputeMacAtomId) ctx
      (computeMacSpec F m (fb + 0xe8#64) localIkPtr remoteIkPtr macKeyPtr serBuf
        dqLik dqRik dqMac .full localIk remoteIk macKey body paEnc saEnc) := by
    rw [env.hmac]
    exact compute_mac_atom_of_code_ok F m (fb + 0xe8#64) localIkPtr remoteIkPtr macKeyPtr serBuf
      dqLik dqRik dqMac .full localIk remoteIk macKey body paEnc saEnc
      env.hpl env.rt env.hcore env.hcrypto env.hcomputeMac env.hrt env.hm
      env.hsha256 env.hmemcpy env.hmemset
  have hmac_stk : (computeMacSpec F m (fb + 0xe8#64) localIkPtr remoteIkPtr macKeyPtr serBuf
      dqLik dqRik dqMac .full localIk remoteIk macKey body paEnc saEnc).stackNeed ≤
      reqStack - 0x180 := by
    dsimp only [computeMacSpec]
    exact Nat.le_trans (smNewStackNeed_computeMac m) (Nat.sub_le_sub_right hsp0.2.1 384)
  have hx0_mac : (fb + 0x120#64) - 0x38#64 = fb + 0xe8#64 := by bv_omega
  try rw [hx0_mac]
  sym_call hcmac
  have hsimd_mac : SimdCsEq rb0 _ := simdCsEq_step hsimd3 hcs
  -- `0x3d0 .. 0x41c`: load `(resultOkNeg2Word, mac8)`, check `cmn x8, #2`, write `mac8` to `serBuf + body.length`, skip `realloc`!
  set macBs := computeMac F localIk remoteIk macKey body
  have hmacLen : macBs.length = 8 := computeMac_length F localIk remoteIk macKey body
  have hmac_u64 : ptsTo (fb + 0xf0#64) .full macBs =
      ptsToU64 (fb + 0xf0#64) .full (word64OfBytesLE macBs 0) :=
    ptsToU64_of_len8 (fb + 0xf0#64) macBs hmacLen
  have hpair_mac :
      (ptsToU64 (fb + 0xe8#64) .full resultOkNeg2Word ∗
       ptsToU64 (fb + 0xf0#64) .full (word64OfBytesLE macBs 0)) ⊢
      ptsTo (fb + 0xe8#64) .full (leBytes64 resultOkNeg2Word ++ leBytes64 (word64OfBytesLE macBs 0)) := by
    rw [ptsToU64_pair_split, BitVec.add_assoc]; exact Entails.rfl
  rw [hmac_u64]
  sep_rw [hpair_mac]
  have hcap_sub : cap - body.length = 8 := by omega
  rw [hcap_sub]
  sym_steps
  rw [ptsToU64_pair_split (fb + 0xe8#64) resultOkNeg2Word (word64OfBytesLE macBs 0), BitVec.add_assoc]
  · sym_branch hmac_cap
    · exfalso
      have hdiff : BitVec.ofNat 64 cap - BitVec.ofNat 64 body.length = 8#64 := by
        dsimp only [cap]; bv_omega
      rw [hdiff] at hmac_cap; revert hmac_cap; decide
    · sym_steps
      sym_branch hno_realloc
      · -- `b.ls 0x41c` TAKEN (since `cap = body.length + 8 = x24`)!
        -- Recombine `serBuf` bytes = `body ++ macBs` = `sm.serialized`!
        let serBs := body ++ macBs
        have hser_eq : sm.serialized = serBs := by
          dsimp only [sm, serBs, macBs]
          rw [bug01Sm_ser, ← hbody_eq]
        have hserLen : serBs.length = cap := by simp [serBs, hmacLen, cap]
        have hser_join :
            (ptsTo serBuf .full body ∗
             ptsTo (serBuf + BitVec.ofNat 64 body.length) .full (leBytes64 (word64OfBytesLE macBs 0))) ⊢
            ptsTo serBuf .full serBs := by
          change (ptsTo serBuf .full body ∗
            ptsToU64 (serBuf + BitVec.ofNat 64 body.length) .full (word64OfBytesLE macBs 0)) ⊢ _
          rw [← ptsToU64_of_len8 _ macBs hmacLen,
              ← ptsTo_append (addr := serBuf) (dq := .full) (bs1 := body) (bs2 := macBs) (by simp [hmacLen]; omega)]
          exact Entails.rfl
        sep_rw [hser_join]
        have hcap_add : BitVec.ofNat 64 body.length + 8#64 = BitVec.ofNat 64 cap := by
          dsimp only [cap]; bv_omega
        rw [hcap_add]
        -- Reclaim `[0xd0..0x118]` (`serVec` + `macSret`) into `ptsToUninit (fb + 0x60#64) 0xc0`!
        have hreclaim_60 :
            (ptsToUninit (fb + 0x60#64) 0x70 ∗
             ptsToU64 (fb + 0xd0#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 (fb + 0xd0#64 + 8#64) .full serBuf ∗
             ptsToU64 (fb + 0xd0#64 + 16#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 (fb + 0xe8#64) .full resultOkNeg2Word ∗
             ptsToU64 (fb + (0xe8#64 + 8#64)) .full (word64OfBytesLE macBs 0) ∗
             ptsToUninit (fb + 0xf8#64) 32 ∗
             ptsToUninit (fb + 0x118#64) 8) ⊢
            |==> ptsToUninit (fb + 0x60#64) 0xc0 := by
          have h1 := ptsTo_uninit_of_full (fb + 0xd0#64) (leBytes64 (BitVec.ofNat 64 cap))
          have h2 := ptsTo_uninit_of_full (fb + 0xd0#64 + 8#64) (leBytes64 serBuf)
          have h3 := ptsTo_uninit_of_full (fb + 0xd0#64 + 16#64) (leBytes64 (BitVec.ofNat 64 cap))
          have h4 := ptsTo_uninit_of_full (fb + 0xe8#64) (leBytes64 resultOkNeg2Word)
          have h5 := ptsTo_uninit_of_full (fb + (0xe8#64 + 8#64)) (leBytes64 (word64OfBytesLE macBs 0))
          simp only [AtomSep.Pure.leBytes64_length] at h1 h2 h3 h4 h5
          refine Entails.trans (sepConj_mono (AtomSep.bupd_intro _) (sepConj_mono h1
            (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4 (sepConj_mono h5
            (sepConj_mono (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)))))))) ?_
          have hj :
              (ptsToUninit (fb + 0x60#64) 0x70 ∗ ptsToUninit (fb + 0xd0#64) 8 ∗
               ptsToUninit (fb + 0xd0#64 + 8#64) 8 ∗ ptsToUninit (fb + 0xd0#64 + 16#64) 8 ∗
               ptsToUninit (fb + 0xe8#64) 8 ∗ ptsToUninit (fb + (0xe8#64 + 8#64)) 8 ∗
               ptsToUninit (fb + 0xf8#64) 32 ∗ ptsToUninit (fb + 0x118#64) 8) =
              ptsToUninit (fb + 0x60#64) 0xc0 := by
            rw [show (0xc0 : Nat) = 0x70 + (8 + (8 + (8 + (8 + (8 + (32 + 8)))))) by decide]
            repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
            rfl
          rw [← hj]
          iterate 7 (refine Entails.trans ?_ (AtomSep.bupd_sepConj _ _); refine sepConj_mono Entails.rfl ?_)
          exact Entails.rfl
        refine Reaches.bupd_left
          (Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (fb + 0x60#64) 0x70 ∗ _) ∗ _)
            (Entails.trans (sepConj_mono_left _ hreclaim_60) (bupd_frame_r _ _))) ?_
        -- Recombine `[fb + 0x18]` pair back into `leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr`.
        have hpair_ik :
            (ptsToU64 (fb + 0x18#64) .full remoteIkPtr ∗
             ptsToU64 (fb + 0x18#64 + 8#64) .full macKeyPtr) ⊢
            ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) := by
          rw [ptsToU64_pair_split]; exact Entails.rfl
        sep_rw [hpair_ik]
        -- Helper for `pqMsg` output copy starting at `0x444` (shared between `ct = []` & `ct ≠ []`)!
        let paAfterCt := if ct.length = 0 then computeMacPhysAfter paEnc
          else computeMacPhysAfter paEnc - mallocPhysCost ct.length
        let saAfterCt := if ct.length = 0 then computeMacSlotsAfter saEnc
          else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length
        have hcopy_pq_444 : ∀ (rbP : MachineRegs) (ctOutBuf : BitVec 64),
            rbP.sp = fb → rbP.x29 = fb + 0x120#64 →
            rbP.x19 = 32#64 → rbP.x20 = BitVec.ofNat 64 ct.length →
            rbP.x22 = sretPtr → rbP.x23 = macBuf →
            rbP.x24 = BitVec.ofNat 64 cap → rbP.x25 = serBuf →
            rbP.x26 = ctOutBuf → rbP.x27 = BitVec.ofNat 64 pqMsg.length →
            rbP.x28 = 33#64 → SimdCsEq rb0 rbP →
            ctOutBuf ≠ 0#64 → ctOutBuf.toNat + ct.length ≤ 2 ^ 64 →
            Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x444#64)
              (ctx ∗ regsOwn rbP ∗ StackBelow fb (reqStack - 0x180) ∗
               ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
               ptsToU64 (fb + 0x8#64) .full srkPtr ∗
               ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
               ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
               ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
               ptsToUninit (fb + 0x38#64) 4 ∗
               ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
               ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
               ptsToU64 (fb + 0x48#64) .full ctPtr ∗
               ptsToU64 (fb + 0x50#64) .full pqCapW ∗
               ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
               ptsToUninit (fb + 0x60#64) 0xc0 ∗
               ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
               ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
               ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
               ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
               ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
               ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
               ptsToUninit sretPtr 120 ∗
               ptsTo rb0.sp .full stackArgsBytes ∗
               ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
               PublicKeyAt srkPtr dqSrk srk ∗
               ptsTo ctPtr dqCt ct ∗
               IdentityKeyAt localIkPtr dqLik localIk ∗
               IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
               ptsTo pqMsgPtr dqPq pqMsg ∗
               addrOwn ∗
               ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
               OptTmpBuf m.Block ctTmpBuf ct ∗
               OptTmpBuf m.Block pqTmpBuf pqMsg ∗
               OptTmpBuf m.Block ctOutBuf ct ∗
               ptsTo serBuf .full serBs ∗ m.Block serBuf cap ∗
               ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
               m.Heap paAfterCt saAfterCt)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
                ∃ₛ physAfter slotsAfter : Nat,
                  ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
                    slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
                  SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
                  ptsTo rb0.sp .full stackArgsBytes ∗
                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                  PublicKeyAt srkPtr dqSrk srk ∗
                  ptsTo ctPtr dqCt ct ∗
                  IdentityKeyAt localIkPtr dqLik localIk ∗
                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                  ptsTo pqMsgPtr dqPq pqMsg ∗
                  addrOwn ∗
                  m.Heap physAfter slotsAfter) := by
          intro rbP ctOutBuf hspP hx29P hx19P hx20P hx22P hx23P hx24P hx25P hx26P hx27P hx28P
            hsimdP hctNe hctBnd
          have hrbP_eq : rbP = { rbP with
              x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x22 := sretPtr, x23 := macBuf,
              x24 := BitVec.ofNat 64 cap, x25 := serBuf, x26 := ctOutBuf,
              x27 := BitVec.ofNat 64 pqMsg.length, x28 := 33#64,
              x29 := fb + 0x120#64, sp := fb } := by
            cases rbP; dsimp only at hx19P hx20P hx22P hx23P hx24P hx25P hx26P hx27P hx28P hx29P hspP
            rw [hx19P, hx20P, hx22P, hx23P, hx24P, hx25P, hx26P, hx27P, hx28P, hx29P, hspP]
          rw [hrbP_eq] at hsimdP ⊢
          sym_branch hpq_z
          · -- `pqMsg.length = 0`: jumped to `0x4f8`, sets `w21 = 1`, falls into `0x4fc`!
            have hpq0 : pqMsg.length = 0 := eq_zero_of_bv64_beq_zero (by omega) hpq_z
            sym_steps to 0x4fc
            sym_bind_regs rbH
            refine Reaches.mono_pre ?_ (stage4_write_sret_and_return F m env rb0 rbH reqStack
              macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
              pkBuf ctTmpBuf pqTmpBuf 1#64 ctOutBuf serBuf macBuf
              dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
              ct pqMsg serBs localIk remoteIk paAfterCt saAfterCt physAvail slotsAvail
              hsp0 rfl rfl rfl rfl rfl rfl rfl (by rw [hserLen])
              rfl rfl rfl rfl hsimdP
              hsret120 hct63 hpq63 (by rw [hserLen]; exact hcap63) (by rw [hserLen]; omega)
              (by decide) (by simp [hpq0]) hctNe hctBnd hserNe (by rw [hserLen]; exact hserBnd)
              hmacNe hmacBnd hpkNe hctTmpNe hpqTmpNe
              (by dsimp only [paAfterCt]; simpa [hpq0] using hpa_fin)
              (by dsimp only [saAfterCt]; simpa [hpq0] using hsa_fin)
              sm (bug01Sm_ver ..) (bug01Sm_srk ..) (bug01Sm_ctr ..) (bug01Sm_prev ..) (bug01Sm_ct ..) (bug01Sm_pq ..) hser_eq (bug01Sm_addr ..))
            rw [hserLen]
            have hopt0 : OptTmpBuf m.Block 1#64 pqMsg = emp := by unfold OptTmpBuf; simp [hpq0]
            rw [hopt0]; simp only [emp_sepConj]; sep_perm
          · -- `pqMsg.length ≠ 0`: alloc + memcpy `pqOutBuf`, jump `b 0x4fc`!
            have hpq_ne : pqMsg.length ≠ 0 := by intro h0; simp [h0] at hpq_z
            have hshim := env.rt.rust_no_alloc_shim_ok (onExit := onExit) env.hrt
            have halloc := env.rt.rust_alloc_ok m paAfterCt saAfterCt env.hrt env.hm
            have hmc := env.hmemcpy dqPq pqMsg
            sym_call hshim
            have hsimdP := simdCsEq_step hsimdP hcs
            sym_steps
            have hpq_alloc : 1 ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
                (BitVec.ofNat 64 pqMsg.length).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
                mallocPhysCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ paAfterCt ∧
                mallocSlotsCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ saAfterCt := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact ⟨by omega, by omega, by decide, by simp; omega, hpa_pq, hsa_pq⟩
            sym_call halloc
            have hsimdP := simdCsEq_step hsimdP hcs
            sym_open_inv as ⟨hpqOutNe, _, _, hpqOutBnd⟩
            sym_branch hoom
            · exfalso; simp [hpqOutNe] at hoom
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpqOutBnd ⊢
              set pqOutBuf := rb_ret.x0
              sym_steps
              sym_call hmc
              have hsimdP := simdCsEq_step hsimdP hcs
              sym_steps to 0x4fc
              sym_bind_regs rbH
              refine Reaches.mono_pre ?_ (stage4_write_sret_and_return F m env rb0 rbH reqStack
                macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
                pkBuf ctTmpBuf pqTmpBuf pqOutBuf ctOutBuf serBuf macBuf
                dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
                ct pqMsg serBs localIk remoteIk
                (paAfterCt - mallocPhysCost pqMsg.length) (saAfterCt - mallocSlotsCost pqMsg.length)
                physAvail slotsAvail
                hsp0 rfl rfl rfl rfl rfl rfl rfl (by rw [hserLen])
                rfl rfl rfl rfl hsimdP
                hsret120 hct63 hpq63 (by rw [hserLen]; exact hcap63) (by rw [hserLen]; omega)
                hpqOutNe hpqOutBnd hctNe hctBnd hserNe (by rw [hserLen]; exact hserBnd)
                hmacNe hmacBnd hpkNe hctTmpNe hpqTmpNe
                (by dsimp only [paAfterCt]; simpa [hpq_ne] using hpa_fin)
                (by dsimp only [saAfterCt]; simpa [hpq_ne] using hsa_fin)
                sm (bug01Sm_ver ..) (bug01Sm_srk ..) (bug01Sm_ctr ..) (bug01Sm_prev ..) (bug01Sm_ct ..) (bug01Sm_pq ..) hser_eq (bug01Sm_addr ..))
              rw [hserLen]
              have hopt_pq : OptTmpBuf m.Block pqOutBuf pqMsg = (ptsTo pqOutBuf .full pqMsg ∗ m.Block pqOutBuf pqMsg.length) := by
                unfold OptTmpBuf; simp [hpq_ne]
              rw [hopt_pq]; sep_perm
        -- Now at `0x41c`: `cbz x20, 0x4f0` (`ct` output copy)!
        sym_branch hct_z
        · -- `ct.length = 0`: jump to `0x4f0` (`mov w26, #1; cbnz x27, 0x448; mov w21, #1; 0x4fc`)!
          have hct0 : ct.length = 0 := eq_zero_of_bv64_beq_zero (by omega) hct_z
          sym_steps
          sym_branch hpq_nz
          · -- `pqMsg.length ≠ 0`: jumped back to `0x448`!
            have hpq_ne : pqMsg.length ≠ 0 := by intro h0; simp [h0] at hpq_nz
            have hshim := env.rt.rust_no_alloc_shim_ok (onExit := onExit) env.hrt
            have halloc := env.rt.rust_alloc_ok m (computeMacPhysAfter paEnc) (computeMacSlotsAfter saEnc) env.hrt env.hm
            have hmc := env.hmemcpy dqPq pqMsg
            sym_call hshim
            have hsimd_mac := simdCsEq_step hsimd_mac hcs
            sym_steps
            have hpq_alloc : 1 ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
                (BitVec.ofNat 64 pqMsg.length).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
                mallocPhysCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ computeMacPhysAfter paEnc ∧
                mallocSlotsCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ computeMacSlotsAfter saEnc := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact ⟨by omega, by omega, by decide, by simp; omega, by simpa [hct0] using hpa_pq, by simpa [hct0] using hsa_pq⟩
            sym_call halloc
            have hsimd_mac := simdCsEq_step hsimd_mac hcs
            sym_open_inv as ⟨hpqOutNe, _, _, hpqOutBnd⟩
            sym_branch hoom
            · exfalso; simp [hpqOutNe] at hoom
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpqOutBnd ⊢
              set pqOutBuf := rb_ret.x0
              sym_steps
              sym_call hmc
              have hsimd_mac := simdCsEq_step hsimd_mac hcs
              sym_steps to 0x4fc
              sym_bind_regs rbH
              refine Reaches.mono_pre ?_ (stage4_write_sret_and_return F m env rb0 rbH reqStack
                macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
                pkBuf ctTmpBuf pqTmpBuf pqOutBuf 1#64 serBuf macBuf
                dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
                ct pqMsg serBs localIk remoteIk
                (computeMacPhysAfter paEnc - mallocPhysCost pqMsg.length)
                (computeMacSlotsAfter saEnc - mallocSlotsCost pqMsg.length)
                physAvail slotsAvail
                hsp0 rfl rfl rfl rfl rfl rfl rfl (by rw [hserLen])
                rfl rfl rfl rfl hsimd_mac
                hsret120 hct63 hpq63 (by rw [hserLen]; exact hcap63) (by rw [hserLen]; omega)
                hpqOutNe hpqOutBnd (by decide) (by simp [hct0]) hserNe (by rw [hserLen]; exact hserBnd)
                hmacNe hmacBnd hpkNe hctTmpNe hpqTmpNe
                (by simpa [hct0, hpq_ne] using hpa_fin)
                (by simpa [hct0, hpq_ne] using hsa_fin)
                sm (bug01Sm_ver ..) (bug01Sm_srk ..) (bug01Sm_ctr ..) (bug01Sm_prev ..) (bug01Sm_ct ..) (bug01Sm_pq ..) hser_eq (bug01Sm_addr ..))
              rw [hserLen]
              have hopt_ct : OptTmpBuf m.Block 1#64 ct = emp := by unfold OptTmpBuf; simp [hct0]
              have hopt_pq : OptTmpBuf m.Block pqOutBuf pqMsg = (ptsTo pqOutBuf .full pqMsg ∗ m.Block pqOutBuf pqMsg.length) := by
                unfold OptTmpBuf; simp [hpq_ne]
              rw [hopt_ct, hopt_pq]; simp only [emp_sepConj]; sep_perm
          · -- `pqMsg.length = 0`: falls through to `0x4f8: mov w21, #1; 0x4fc`!
            have hpq0 : pqMsg.length = 0 := eq_zero_of_bv64_bne_false (by omega) hpq_nz
            sym_steps to 0x4fc
            sym_bind_regs rbH
            refine Reaches.mono_pre ?_ (stage4_write_sret_and_return F m env rb0 rbH reqStack
              macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
              pkBuf ctTmpBuf pqTmpBuf 1#64 1#64 serBuf macBuf
              dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
              ct pqMsg serBs localIk remoteIk
              (computeMacPhysAfter paEnc) (computeMacSlotsAfter saEnc) physAvail slotsAvail
              hsp0 rfl rfl rfl rfl rfl rfl rfl (by rw [hserLen])
              rfl rfl rfl rfl hsimd_mac
              hsret120 hct63 hpq63 (by rw [hserLen]; exact hcap63) (by rw [hserLen]; omega)
              (by decide) (by simp [hpq0]) (by decide) (by simp [hct0])
              hserNe (by rw [hserLen]; exact hserBnd) hmacNe hmacBnd hpkNe hctTmpNe hpqTmpNe
              (by simpa [hct0, hpq0] using hpa_fin)
              (by simpa [hct0, hpq0] using hsa_fin)
              sm (bug01Sm_ver ..) (bug01Sm_srk ..) (bug01Sm_ctr ..) (bug01Sm_prev ..) (bug01Sm_ct ..) (bug01Sm_pq ..) hser_eq (bug01Sm_addr ..))
            rw [hserLen]
            have hopt_ct : OptTmpBuf m.Block 1#64 ct = emp := by unfold OptTmpBuf; simp [hct0]
            have hopt_pq : OptTmpBuf m.Block 1#64 pqMsg = emp := by unfold OptTmpBuf; simp [hpq0]
            rw [hopt_ct, hopt_pq]; simp only [emp_sepConj]; sep_perm
        · -- `ct.length ≠ 0`: alloc + memcpy `ctOutBuf` at `0x420..0x440`, then `hcopy_pq_444`!
          have hct_ne : ct.length ≠ 0 := by intro h0; simp [h0] at hct_z
          have hshim := env.rt.rust_no_alloc_shim_ok (onExit := onExit) env.hrt
          have halloc := env.rt.rust_alloc_ok m (computeMacPhysAfter paEnc) (computeMacSlotsAfter saEnc) env.hrt env.hm
          have hmc := env.hmemcpy dqCt ct
          sym_call hshim
          have hsimd_mac := simdCsEq_step hsimd_mac hcs
          sym_steps
          have hct_alloc : 1 ≤ (BitVec.ofNat 64 ct.length).toNat ∧
              (BitVec.ofNat 64 ct.length).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 ct.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 ct.length).toNat ≤ computeMacPhysAfter paEnc ∧
              mallocSlotsCost (BitVec.ofNat 64 ct.length).toNat ≤ computeMacSlotsAfter saEnc := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact ⟨by omega, by omega, by decide, by simp; omega, hpa_ct, hsa_ct⟩
          sym_call halloc
          have hsimd_mac := simdCsEq_step hsimd_mac hcs
          sym_open_inv as ⟨hctOutNe, _, _, hctOutBnd⟩
          sym_branch hoom
          · exfalso; simp [hctOutNe] at hoom
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hctOutBnd ⊢
            set ctOutBuf := rb_ret.x0
            sym_steps
            sym_call hmc
            have hsimd_mac := simdCsEq_step hsimd_mac hcs
            sym_bind_regs rbH
            refine Reaches.mono_pre ?_ (hcopy_pq_444 rbH ctOutBuf rfl rfl
              rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_mac
              hctOutNe hctOutBnd)
            have hopt_ct : OptTmpBuf m.Block ctOutBuf ct = (ptsTo ctOutBuf .full ct ∗ m.Block ctOutBuf ct.length) := by
              unfold OptTmpBuf; simp [hct_ne]
            have hpa_eq : computeMacPhysAfter paEnc - mallocPhysCost ct.length = paAfterCt := by
              dsimp only [paAfterCt]; simp [hct_ne]
            have hsa_eq : computeMacSlotsAfter saEnc - mallocSlotsCost ct.length = saAfterCt := by
              dsimp only [saAfterCt]; simp [hct_ne]
            rw [hopt_ct, hpa_eq, hsa_eq]; sep_perm
      · -- `b.ls 0x41c` NOT taken: impossible since `x1 = cap = body.length + 8 = x24`!
        exfalso
        try simp only [decide_eq_false_iff_not] at hno_realloc
        have hsum : BitVec.ofNat 64 body.length + 8#64 = BitVec.ofNat 64 cap := by
          dsimp only [cap]; bv_omega
        rw [hsum] at hno_realloc
        exact hno_realloc (BitVec.le_refl _)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
/-- Stage 2 (`0x118 .. 0x3b4`): packs `ProtoWireSignalMessageAt (fb + 0x60)`, calls
`encoded_len` × 2, allocates `serBuf` of size `encodedLen + 9`, encodes version byte +
fields 1..6 into `VecU8CapOwn (fb + 0xd0)`, reclaims `[0x60..0xd0]`, and hands off to
`stage3_mac_and_copies`. -/
private theorem stage2_encode_to_3b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (env : SmNewEnv (ctx := ctx) F m)
    (rb0 rb2 : MachineRegs) (reqStack : Nat)
    (macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (pkBuf ctTmpBuf pqTmpBuf macBuf : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smNewStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp2 : rb2.sp = rb0.sp - 0x180#64) (hx29 : rb2.x29 = (rb0.sp - 0x180#64) + 0x120#64)
    (hx19 : rb2.x19 = 32#64) (hx20 : rb2.x20 = BitVec.ofNat 64 ct.length)
    (hx21 : rb2.x21 = prevCounter.zeroExtend 64) (hx22 : rb2.x22 = sretPtr)
    (hx23 : rb2.x23 = macBuf) (hx24 : rb2.x24 = pkBuf)
    (hx25 : rb2.x25 = counter.zeroExtend 64) (hx26 : rb2.x26 = pqTmpBuf)
    (hx27 : rb2.x27 = BitVec.ofNat 64 pqMsg.length) (hx28 : rb2.x28 = 33#64)
    (hx9 : rb2.x9 = if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)
    (hsimd2 : SimdCsEq rb0 rb2)
    (hmacKeyBnd : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hctPtrBnd : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqPtrBnd : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hctMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (hpkNe : pkBuf ≠ 0#64) (hpkBnd : pkBuf.toNat + 33 ≤ 2 ^ 64)
    (hctTmpNe : ct.length ≠ 0 → ctTmpBuf ≠ 0#64)
    (hctTmpBnd : ct.length ≠ 0 → ctTmpBuf.toNat + ct.length ≤ 2 ^ 64)
    (hpqTmpNe : pqMsg.length ≠ 0 → pqTmpBuf ≠ 0#64)
    (hpqTmpBnd : pqMsg.length ≠ 0 → pqTmpBuf.toNat + pqMsg.length ≤ 2 ^ 64)
    (hmacNe : macBuf ≠ 0#64) (hmacBnd : macBuf.toNat + 32 ≤ 2 ^ 64) :
    let fb := rb0.sp - 0x180#64
    let sm := bug01SignalMessageNew F ver macKey none srk counter prevCounter ct localIk remoteIk pqMsg
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x118#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow fb (reqStack - 0x180) ∗
       ptsToUninit fb 8 ∗
       ptsToU64 (fb + 0x8#64) .full srkPtr ∗
       ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
       ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
       ptsToUninit (fb + 0x28#64) 16 ∗
       ptsToUninit (fb + 0x38#64) 4 ∗
       ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
       ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
       ptsToU64 (fb + 0x48#64) .full ctPtr ∗
       ptsToUninit (fb + 0x50#64) 8 ∗
       ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
       ptsToUninit (fb + 0x60#64) 0x70 ∗
       ptsToUninit (fb + 0xd0#64) 16 ∗
       ptsToUninit (fb + 0xe0#64) 8 ∗
       ptsToUninit (fb + 0xe8#64) 48 ∗
       ptsToUninit (fb + 0x118#64) 8 ∗
       ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗
       ptsTo rb0.sp .full stackArgsBytes ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       PublicKeyAt srkPtr dqSrk srk ∗
       ptsTo ctPtr dqCt ct ∗
       IdentityKeyAt localIkPtr dqLik localIk ∗
       IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo pqMsgPtr dqPq pqMsg ∗
       addrOwn ∗
       ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
       OptTmpBuf m.Block ctTmpBuf ct ∗
       OptTmpBuf m.Block pqTmpBuf pqMsg ∗
       ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
       m.Heap (pa3 ct.length pqMsg.length physAvail) (sa3 ct.length pqMsg.length slotsAvail))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
            slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
          ptsTo rb0.sp .full stackArgsBytes ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          addrOwn ∗
          m.Heap physAfter slotsAfter) := by
  intro fb sm stackArgsBytes
  have hcode := env.hcode
  have v14c := env.hno_veneer 0x14c
  have v17c := env.hno_veneer 0x17c
  have v18c := env.hno_veneer 0x18c
  have v1b8 := env.hno_veneer 0x1b8
  have v1ec := env.hno_veneer 0x1ec
  have v218 := env.hno_veneer 0x218
  have v24c := env.hno_veneer 0x24c
  have v280 := env.hno_veneer 0x280
  have v2b0 := env.hno_veneer 0x2b0
  have v2dc := env.hno_veneer 0x2dc
  have v318 := env.hno_veneer 0x318
  have v344 := env.hno_veneer 0x344
  have v374 := env.hno_veneer 0x374
  have v3a0 := env.hno_veneer 0x3a0
  have hmax_lt : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hct63 : ct.length < 2 ^ 63 := by omega
  have hpq63 : pqMsg.length < 2 ^ 63 := by omega
  have hpk33 : srk.serialize.length = 33 := by simp [PublicKey.serialize, srk.bytes.toList_length]
  have hmk32 : (keyToBytes32 macKey).length = 32 := by simp [keyToBytes32]
  have h6144 := smNewStackNeed_ge_6144 m
  have hsp_sub : fb.toNat = rb0.sp.toNat - 0x180 := by
    dsimp only [fb]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 384 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod16 : fb.toNat % 16 = 0 := by have := hsp0.1; omega
  have hreq_ge : 5760 ≤ reqStack - 0x180 := by omega
  have hmalloc_stk : m.mallocStackNeed ≤ reqStack - 0x180 :=
    Nat.le_trans (smNewStackNeed_malloc m) (Nat.sub_le_sub_right hsp0.2.1 384)
  have hfree_stk : m.freeStackNeed ≤ reqStack - 0x180 :=
    Nat.le_trans (smNewStackNeed_free m) (Nat.sub_le_sub_right hsp0.2.1 384)
  have hhdr_bnd : (fb + 0x60#64).toNat + 0x70 ≤ 2 ^ 64 := by have := rb0.sp.isLt; bv_omega
  have hvec_bnd : (fb + 0xd0#64).toNat + 24 ≤ 2 ^ 64 := by have := rb0.sp.isLt; bv_omega
  -- Split `ptsToUninit (fb + 0x60) 0x70` into `[16, 16, 16, 16, 16, 16, 8, 8]` for `0x120..0x148`.
  have h70_split : ptsToUninit (fb + 0x60#64) 0x70 =
      (ptsToUninit (fb + 0x60#64) 16 ∗ ptsToUninit (fb + 0x70#64) 16 ∗
       ptsToUninit (fb + 0x80#64) 16 ∗ ptsToUninit (fb + 0x90#64) 16 ∗
       ptsToUninit (fb + 0xa0#64) 16 ∗ ptsToUninit (fb + 0xb0#64) 16 ∗
       ptsToUninit (fb + 0xc0#64) 8 ∗ ptsToUninit (fb + 0xc8#64) 8) := by
    rw [show (0x70 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (8 + 8)))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  rw [h70_split]
  have hrb2_eq : rb2 = { rb2 with
      x9 := if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length,
      x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x21 := prevCounter.zeroExtend 64,
      x22 := sretPtr, x23 := macBuf, x24 := pkBuf, x25 := counter.zeroExtend 64,
      x26 := pqTmpBuf, x27 := BitVec.ofNat 64 pqMsg.length, x28 := 33#64,
      x29 := fb + 0x120#64, sp := fb } := by
    cases rb2; dsimp only at hx9 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp2
    rw [hx9, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp2]
  rw [hrb2_eq] at hsimd2 ⊢
  have hx29_50 : (fb + 0x120#64) - 0x50#64 = fb + 0xd0#64 := by bv_omega
  -- Step `0x118 .. 0x14c`: pack `ProtoWireSignalMessageAt (fb + 0x60)` and call `encoded_len`!
  sym_steps
  let hdr := bug01WireHdr pkBuf ctTmpBuf pqTmpBuf macBuf ct.length pqMsg.length counter prevCounter
  let encLen := protoWireSignalMessageEncodedLen hdr
  let cap := encLen + 9
  have henc_le : encLen ≤ ct.length + pqMsg.length + 135 :=
    bug01_encodedLen_le pkBuf ctTmpBuf pqTmpBuf macBuf ct.length pqMsg.length counter prevCounter
  have hcap_le : cap ≤ ct.length + pqMsg.length + 256 := by omega
  have hcap_max : cap ≤ MAX_MALLOC_REQ := by omega
  have hbud := bug01_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail hcap_le hphys hslots
  have hpack_wire := pack_protoWireSm (fb + 0x60#64) pkBuf ctTmpBuf pqTmpBuf macBuf
    ct.length pqMsg.length counter prevCounter hhdr_bnd hct63 hpq63
  have ha60 : ∀ k : BitVec 64, (fb + 0x60#64) + k = fb + (0x60#64 + k) := fun _ => BitVec.add_assoc _ _ _
  simp only [ha60] at hpack_wire
  sep_rw [hpack_wire]
  have henclen : AbiCallOk onExit (pl.atomAddr mutEncLenWireSmAtomId) ctx
      (wireSignalMessageEncodedLenSpec (fb + 0x60#64) .full hdr) := by
    rw [env.henc]; exact wire_signal_message_encoded_len_ctx_ok (fb + 0x60#64) .full hdr env.hcodecs
  sym_call henclen
  have hsimd2 := simdCsEq_step hsimd2 hcs
  sym_open_inv as ⟨henc_x0⟩
  rw [henc_x0]
  -- `0x150 .. 0x190`: `adds x8, x0, #1`, `add x24, x0, #9`, `cmp`, `tbz`, `rust_no_alloc_shim`, `rust_alloc(cap, 1)`.
  sym_steps
  sym_branch hadd_ovf
  · exfalso
    have : protoWireSignalMessageEncodedLen hdr + 1 < 2 ^ 64 := by omega
    simp only [decide_eq_true_eq] at hadd_ovf
    bv_omega
  · sym_steps
    sym_branch hcap_ovf
    · exfalso
      have : protoWireSignalMessageEncodedLen hdr + 9 < 2 ^ 64 := by omega
      simp only [decide_eq_true_eq] at hcap_ovf
      bv_omega
    · sym_branch htbz
      · -- `tbz x24, #63, 0x178` TAKEN!
        have hshim := env.rt.rust_no_alloc_shim_ok (onExit := onExit) env.hrt
        have halloc := env.rt.rust_alloc_ok m
          (pa3 ct.length pqMsg.length physAvail) (sa3 ct.length pqMsg.length slotsAvail) env.hrt env.hm
        sym_steps
        sym_call hshim
        have hsimd2 := simdCsEq_step hsimd2 hcs
        sym_steps
        have hcap_bv : BitVec.ofNat 64 (protoWireSignalMessageEncodedLen hdr) + 9#64 = BitVec.ofNat 64 cap := by
          dsimp only [cap, encLen]; bv_omega
        rw [hcap_bv]
        have hcap_alloc : 1 ≤ (BitVec.ofNat 64 cap).toNat ∧
            (BitVec.ofNat 64 cap).toNat ≤ MAX_MALLOC_REQ ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 cap).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 cap).toNat ≤ pa3 ct.length pqMsg.length physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 cap).toNat ≤ sa3 ct.length pqMsg.length slotsAvail := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by omega, hcap_max, by decide, by simp; omega, hbud.2.2.2.2.2.2.2.2.1, hbud.2.2.2.2.2.2.2.2.2.1⟩
        sym_call halloc
        have hsimd2 := simdCsEq_step hsimd2 hcs
        sym_open_inv as ⟨hserNe, _, _, hserBnd⟩
        sym_branch hoom
        · exfalso; simp [hserNe] at hoom
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hserBnd ⊢
          set serBuf := rb_ret.x0
          -- Split `ptsToUninit serBuf cap` into `1` + `(cap - 1)` for `strb w8, [x0]` at `0x1b0`.
          have hser_split : ptsToUninit serBuf cap ⊢
              ptsToUninit serBuf 1 ∗ ptsToUninit (serBuf + 1#64) (cap - 1) := by
            conv_lhs => rw [show cap = 1 + (cap - 1) by omega]; rw [ptsToUninit_add (by omega)]
            exact Entails.rfl
          sep_rw [hser_split]
          sym_steps
          -- Second call to `encoded_len` at `0x1b8`!
          sym_call henclen
          have hsimd2 := simdCsEq_step hsimd2 hcs
          sym_open_inv as ⟨henc_x0_2⟩
          rw [henc_x0_2]
          -- Reclaim `ProtoWireSignalMessageAt (fb + 0x60)` now (never read again!).
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ ProtoWireSignalMessageAt (fb + 0x60#64) .full hdr ∗ _)
              (Entails.trans (sepConj_mono_left _ (uninit_of_protoWireSm (fb + 0x60#64) hdr))
                (bupd_frame_r _ _))) ?_
          -- Pack `VecU8CapOwn (fb + 0xd0) serBuf cap [versionByte ver]`!
          let b0 : List (BitVec 8) := [versionByte ver]
          have hvec0 :
              (ptsTo (fb + 0xd0#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 serBuf) ∗
               ptsTo (fb + 0xe0#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
               ptsTo serBuf .full
                 [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                   (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
                    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ver <<< 4))))] ∗
               ptsToUninit (serBuf + 1#64) (cap - 1)) ⊢
              VecU8CapOwn (fb + 0xd0#64) serBuf cap b0 := by
            unfold VecU8CapOwn
            rw [ptsToU64_pair_split, versionByte_u64_trunc8]
            simp only [BitVec.add_assoc]
            change _ ⊢ _ ∗ ptsToU64 (fb + 0xd0#64) .full _ ∗ _
            exact pure_sepConj_intro_left ⟨hvec_bnd, by simp [b0, cap], by omega, by omega, hserNe, hserBnd⟩
              (by dsimp only [b0]; sep_perm)
          -- Compute exact lengths of all 6 protobuf fields!
          let v1 := encodeVarint 33#64
          let v2 := encodeVarint (counter.zeroExtend 64)
          let v3 := encodeVarint (prevCounter.zeroExtend 64)
          let v4 := encodeVarint (BitVec.ofNat 64 ct.length)
          let v5 := encodeVarint (BitVec.ofNat 64 pqMsg.length)
          let v6 := encodeVarint 32#64
          have hv1 : v1.length = varintLen 33#64 := spqrProto_encodeVarint_length _
          have hv2 : v2.length = varintLen (counter.zeroExtend 64) := spqrProto_encodeVarint_length _
          have hv3 : v3.length = varintLen (prevCounter.zeroExtend 64) := spqrProto_encodeVarint_length _
          have hv4 : v4.length = varintLen (BitVec.ofNat 64 ct.length) := spqrProto_encodeVarint_length _
          have hv5 : v5.length = varintLen (BitVec.ofNat 64 pqMsg.length) := spqrProto_encodeVarint_length _
          have hv6 : v6.length = varintLen 32#64 := spqrProto_encodeVarint_length _
          have henc_sum : encLen =
              (1 + v1.length + 33) + (1 + v2.length) + (1 + v3.length) +
              (1 + v4.length + ct.length) +
              (if pqMsg.length = 0 then 0 else 1 + v5.length + pqMsg.length) +
              (1 + v6.length + 32) := by
            dsimp only [encLen, hdr, bug01WireHdr, protoWireSignalMessageEncodedLen,
              optBytesFieldLen, optU32FieldLen]
            rw [hv1, hv2, hv3, hv4, hv6]
            by_cases hp : pqMsg.length = 0
            · simp [hp]
            · simp only [hp, ↓reduceIte, Option.map, hv5]
          have hvarint : ∀ val bs,
              AbiCallOk onExit (pl.atomAddr mutEncodeVarintAtomId) ctx
                (prostEncodeVarintCapSpec val (fb + 0xd0#64) serBuf cap bs) := fun val bs => by
            rw [env.hvar]
            exact prost_encode_varint_cap_atom_ok val (fb + 0xd0#64) serBuf cap bs env.hcodecs
          -- Step `0x1bc .. 0x1c8`: `cmp x0, 0x7ffffffffffffffe; b.hi 0x808` (not taken), `cmp x24, 1; b.eq 0x5ac` (not taken).
          sym_steps
          sym_branch hlen_hi
          · exfalso
            have : protoWireSignalMessageEncodedLen hdr ≤ 0x7ffffffffffffffe := by omega
            try simp only [decide_eq_true_eq] at hlen_hi
            bv_omega
          · sym_steps
            sym_branch hcap_eq1
            · exfalso
              simp only [beq_iff_eq] at hcap_eq1
              have := congrArg BitVec.toNat hcap_eq1
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at this
              omega
            · -- Field 1 (`0x1d0..0x224`): tag `0x0a`, varint `33`, memcpy `pkBuf` (`33` bytes).
              sep_rw [hvec0]
              sep_rw [vecU8CapOwn_open_push1 (fb + 0xd0#64) serBuf cap b0 (by simp [b0, cap])]
              sym_open_inv as ⟨_, _, _, _⟩
              have hb0_len : BitVec.ofNat 64 b0.length = BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) := rfl
              rw [hb0_len]
              sym_steps
              have h10_trunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 := rfl
              rw [← hb0_len, h10_trunc, bv64_add_ofNat b0.length 1]
              sep_rw [vecU8CapOwn_close_push1 (fb + 0xd0#64) serBuf cap b0 0x0a#8 hvec_bnd
                (by simp [b0, cap]) (by omega) hserNe hserBnd]
              try rw [hx29_50]
              have hv1_fit : b0.length + 1 + (encodeVarint 33#64).length ≤ cap := by
                change b0.length + 1 + v1.length ≤ cap; simp [b0, cap, henc_sum]; omega
              sym_call (hvarint 33#64 (b0 ++ [0x0a#8]))
              have hsimd2 := simdCsEq_step hsimd2 hcs
              let b1a := (b0 ++ [0x0a#8]) ++ v1
              sep_rw [vecU8CapOwn_open_copy (fb + 0xd0#64) serBuf cap 33 b1a (by simp [b1a, b0, cap, henc_sum]; omega)]
              sym_open_inv as ⟨_, _, _, _⟩
              sym_steps
              sym_branch h1_cap
              · exfalso
                try simp only [decide_eq_true_eq] at h1_cap
                exact cap_sub_len_not_lt (used := b1a.length) (n := 33) (cap := cap)
                  (by simp [b1a, b0, cap, henc_sum]; omega) (by omega) (by simpa [b1a] using h1_cap)
              · have hsplit_28 :
                    ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ⊢
                    ptsToU64 (fb + 0x28#64) .full pqTmpBuf ∗ ptsToU64 (fb + 0x30#64) .full pkBuf := by
                  rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc]; exact Entails.rfl
                have hjoin_28 :
                    (ptsToU64 (fb + 0x28#64) .full pqTmpBuf ∗ ptsToU64 (fb + 0x30#64) .full pkBuf) ⊢
                    ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) := by
                  rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc]; exact Entails.rfl
                sep_rw [hsplit_28]
                sym_steps
                have hdst1_bnd : (serBuf + BitVec.ofNat 64 b1a.length).toNat + 33 ≤ 2 ^ 64 :=
                  bv64_add_bound hserBnd (by omega) (by simp [b1a, b0, cap, henc_sum]; omega)
                sym_call (env.hmemcpy .full srk.serialize)
                sym_open_inv as ⟨_⟩
                have hsimd2 := simdCsEq_step hsimd2 hcs
                sym_steps to 0x224
                sep_rw [hjoin_28]
                rw [show BitVec.ofNat 64 b1a.length + 33#64 = BitVec.ofNat 64 (b1a.length + srk.serialize.length) by
                  rw [hpk33]; exact bv64_add_ofNat b1a.length 33]
                sep_rw [show ptsToUninit (serBuf + BitVec.ofNat 64 (b1a.length + 33)) (cap - (b1a.length + 33)) ⊢
                    ptsToUninit (serBuf + BitVec.ofNat 64 (b1a.length + srk.serialize.length))
                      (cap - (b1a.length + srk.serialize.length)) by rw [hpk33]; exact Entails.rfl]
                sep_rw [vecU8CapOwn_close_copy (fb + 0xd0#64) serBuf cap b1a srk.serialize
                  hvec_bnd (by simp [b1a, b0, hpk33, cap, henc_sum]; omega) (by omega) (by omega) hserNe hserBnd]
                let b1 := b1a ++ srk.serialize
                rw [show b1a.length + srk.serialize.length = b1.length by simp [b1]]
                -- Field 2 (`0x224..0x250`): tag `0x10`, varint `counter`.
                have hsplit_00 :
                    ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ⊢
                    ptsToU32 fb .full counter ∗ ptsToU32 (fb + 4#64) .full prevCounter := by
                  rw [ptsToU32_pair_split]; exact Entails.rfl
                have hjoin_00 :
                    (ptsToU32 fb .full counter ∗ ptsToU32 (fb + 4#64) .full prevCounter) ⊢
                    ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) := by
                  rw [ptsToU32_pair_split]; exact Entails.rfl
                sep_rw [hsplit_00]
                sep_rw [vecU8CapOwn_open_push1 (fb + 0xd0#64) serBuf cap b1
                  (by simp [b1, b1a, b0, hpk33, cap, henc_sum]; omega)]
                sym_open_inv as ⟨_, _, _, _⟩
                sym_steps
                sym_branch h2_eq
                · exfalso
                  have := cap_ne_len_of_lt (len := b1.length) (cap := cap)
                    (by simp [b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega)
                  simp [h2_eq] at this
                · sym_steps
                  try rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)) = 0x10#8 from rfl]
                  try rw [bv64_add_ofNat b1.length 1]
                  try rw [zeroExtend64_trunc32_zeroExtend64]
                  sep_rw [vecU8CapOwn_close_push1 (fb + 0xd0#64) serBuf cap b1 0x10#8 hvec_bnd
                    (by simp [b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega) hserNe hserBnd]
                  try rw [hx29_50]
                  have hv2_fit : b1.length + 1 + (encodeVarint (counter.zeroExtend 64)).length ≤ cap := by
                    change b1.length + 1 + v2.length ≤ cap; simp [b1, b1a, b0, hpk33, cap, henc_sum]; omega
                  sym_call (hvarint (counter.zeroExtend 64) (b1 ++ [0x10#8]))
                  have hsimd2 := simdCsEq_step hsimd2 hcs
                  let b2 := (b1 ++ [0x10#8]) ++ v2
                  -- Field 3 (`0x250..0x284`): tag `0x18`, varint `prevCounter`.
                  sep_rw [vecU8CapOwn_open_push1 (fb + 0xd0#64) serBuf cap b2
                    (by simp [b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega)]
                  sym_open_inv as ⟨_, _, _, _⟩
                  sym_steps
                  sym_branch h3_eq
                  · exfalso
                    have := cap_ne_len_of_lt (len := b2.length) (cap := cap)
                      (by simp [b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega)
                    simp [h3_eq] at this
                  · sym_steps
                    try rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) = 0x18#8 from rfl]
                    try rw [bv64_add_ofNat b2.length 1]
                    try rw [zeroExtend64_trunc32_zeroExtend64]
                    sep_rw [vecU8CapOwn_close_push1 (fb + 0xd0#64) serBuf cap b2 0x18#8 hvec_bnd
                      (by simp [b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega) hserNe hserBnd]
                    try rw [hx29_50]
                    have hv3_fit : b2.length + 1 + (encodeVarint (prevCounter.zeroExtend 64)).length ≤ cap := by
                      change b2.length + 1 + v3.length ≤ cap; simp [b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega
                    sym_call (hvarint (prevCounter.zeroExtend 64) (b2 ++ [0x18#8]))
                    have hsimd2 := simdCsEq_step hsimd2 hcs
                    sep_rw [hjoin_00]
                    let b3 := (b2 ++ [0x18#8]) ++ v3
                    -- Field 4 (`0x284..0x2e8`): tag `0x22`, varint `ct.length`, optional memcpy `ctTmpBuf`.
                    sep_rw [vecU8CapOwn_open_push1 (fb + 0xd0#64) serBuf cap b3
                      (by simp [b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega)]
                    sym_open_inv as ⟨_, _, _, _⟩
                    sym_steps
                    sym_branch h4_eq
                    · exfalso
                      have := cap_ne_len_of_lt (len := b3.length) (cap := cap)
                        (by simp [b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega)
                      simp [h4_eq] at this
                    · sym_steps
                      try rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 34#64)) = 0x22#8 from rfl]
                      try rw [bv64_add_ofNat b3.length 1]
                      sep_rw [vecU8CapOwn_close_push1 (fb + 0xd0#64) serBuf cap b3 0x22#8 hvec_bnd
                        (by simp [b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega) hserNe hserBnd]
                      try rw [hx29_50]
                      have hv4_fit : b3.length + 1 + (encodeVarint (BitVec.ofNat 64 ct.length)).length ≤ cap := by
                        change b3.length + 1 + v4.length ≤ cap; simp [b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega
                      sym_call (hvarint (BitVec.ofNat 64 ct.length) (b3 ++ [0x22#8]))
                      have hsimd2 := simdCsEq_step hsimd2 hcs
                      let b4a := (b3 ++ [0x22#8]) ++ v4
                      let b4 := b4a ++ ct
                      -- Continuation from `0x2e8` (Fields 5 + 6 → Stage 3)!
                      have hcont_2e8 : ∀ (rb2e8 : MachineRegs),
                          rb2e8.sp = fb → rb2e8.x29 = fb + 0x120#64 →
                          rb2e8.x19 = 32#64 → rb2e8.x20 = BitVec.ofNat 64 ct.length →
                          rb2e8.x22 = sretPtr → rb2e8.x23 = macBuf →
                          rb2e8.x24 = BitVec.ofNat 64 cap →
                          rb2e8.x25 = BitVec.ofNat 64 b4.length →
                          rb2e8.x27 = BitVec.ofNat 64 pqMsg.length →
                          rb2e8.x28 = 33#64 → SimdCsEq rb0 rb2e8 →
                          Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x2e8#64)
                            (ctx ∗ regsOwn rb2e8 ∗ StackBelow fb (reqStack - 0x180) ∗
                             ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
                             ptsToU64 (fb + 0x8#64) .full srkPtr ∗
                             ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
                             ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
                             ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
                             ptsToUninit (fb + 0x38#64) 4 ∗
                             ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
                             ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
                             ptsToU64 (fb + 0x48#64) .full ctPtr ∗
                             ptsToU64 (fb + 0x50#64) .full
                               (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
                             ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
                             ptsToUninit (fb + 0x60#64) 0x70 ∗
                             VecU8CapOwn (fb + 0xd0#64) serBuf cap b4 ∗
                             ptsToUninit (fb + 0xe8#64) 48 ∗
                             ptsToUninit (fb + 0x118#64) 8 ∗
                             ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                             ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
                             ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
                             ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
                             ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                             ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                             ptsToUninit sretPtr 120 ∗
                             ptsTo rb0.sp .full stackArgsBytes ∗
                             ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                             PublicKeyAt srkPtr dqSrk srk ∗
                             ptsTo ctPtr dqCt ct ∗
                             IdentityKeyAt localIkPtr dqLik localIk ∗
                             IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                             ptsTo pqMsgPtr dqPq pqMsg ∗
                             addrOwn ∗
                             ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
                             OptTmpBuf m.Block ctTmpBuf ct ∗
                             OptTmpBuf m.Block pqTmpBuf pqMsg ∗
                             m.Block serBuf cap ∗
                             ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
                             m.Heap (pa3 ct.length pqMsg.length physAvail - mallocPhysCost cap)
                               (sa3 ct.length pqMsg.length slotsAvail - mallocSlotsCost cap))
                            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
                              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
                              ∃ₛ physAfter slotsAfter : Nat,
                                ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
                                  slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
                                SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
                                ptsTo rb0.sp .full stackArgsBytes ∗
                                ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                                PublicKeyAt srkPtr dqSrk srk ∗
                                ptsTo ctPtr dqCt ct ∗
                                IdentityKeyAt localIkPtr dqLik localIk ∗
                                IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                                ptsTo pqMsgPtr dqPq pqMsg ∗
                                addrOwn ∗
                                m.Heap physAfter slotsAfter) := by
                        intro rb2e8 hspE hx29E hx19E hx20E hx22E hx23E hx24E hx25E hx27E hx28E hsimdE
                        have hrbE_eq : rb2e8 = { rb2e8 with
                            x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x22 := sretPtr,
                            x23 := macBuf, x24 := BitVec.ofNat 64 cap,
                            x25 := BitVec.ofNat 64 b4.length, x27 := BitVec.ofNat 64 pqMsg.length,
                            x28 := 33#64, x29 := fb + 0x120#64, sp := fb } := by
                          cases rb2e8; dsimp only at hx19E hx20E hx22E hx23E hx24E hx25E hx27E hx28E hx29E hspE
                          rw [hx19E, hx20E, hx22E, hx23E, hx24E, hx25E, hx27E, hx28E, hx29E, hspE]
                        rw [hrbE_eq] at hsimdE ⊢
                        let b5 := b4 ++ (if pqMsg.length = 0 then [] else [0x2a#8] ++ v5 ++ pqMsg)
                        -- Continuation from `0x350` (Field 6 → Stage 3)!
                        have hcont_350 : ∀ (rb350 : MachineRegs),
                            rb350.sp = fb → rb350.x29 = fb + 0x120#64 →
                            rb350.x19 = 32#64 → rb350.x20 = BitVec.ofNat 64 ct.length →
                            rb350.x22 = sretPtr → rb350.x23 = macBuf →
                            rb350.x24 = BitVec.ofNat 64 cap →
                            rb350.x25 = BitVec.ofNat 64 b5.length →
                            rb350.x27 = BitVec.ofNat 64 pqMsg.length →
                            rb350.x28 = 33#64 → SimdCsEq rb0 rb350 →
                            Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0x350#64)
                              (ctx ∗ regsOwn rb350 ∗ StackBelow fb (reqStack - 0x180) ∗
                               ptsTo fb .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
                               ptsToU64 (fb + 0x8#64) .full srkPtr ∗
                               ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
                               ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
                               ptsTo (fb + 0x28#64) .full (leBytes64 pqTmpBuf ++ leBytes64 pkBuf) ∗
                               ptsToUninit (fb + 0x38#64) 4 ∗
                               ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
                               ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
                               ptsToU64 (fb + 0x48#64) .full ctPtr ∗
                               ptsToU64 (fb + 0x50#64) .full
                                 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
                               ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
                               ptsToUninit (fb + 0x60#64) 0x70 ∗
                               VecU8CapOwn (fb + 0xd0#64) serBuf cap b5 ∗
                               ptsToUninit (fb + 0xe8#64) 48 ∗
                               ptsToUninit (fb + 0x118#64) 8 ∗
                               ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                               ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
                               ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
                               ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
                               ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                               ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                               ptsToUninit sretPtr 120 ∗
                               ptsTo rb0.sp .full stackArgsBytes ∗
                               ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                               PublicKeyAt srkPtr dqSrk srk ∗
                               ptsTo ctPtr dqCt ct ∗
                               IdentityKeyAt localIkPtr dqLik localIk ∗
                               IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                               ptsTo pqMsgPtr dqPq pqMsg ∗
                               addrOwn ∗
                               ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
                               OptTmpBuf m.Block ctTmpBuf ct ∗
                               OptTmpBuf m.Block pqTmpBuf pqMsg ∗
                               m.Block serBuf cap ∗
                               ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
                               m.Heap (pa3 ct.length pqMsg.length physAvail - mallocPhysCost cap)
                                 (sa3 ct.length pqMsg.length slotsAvail - mallocSlotsCost cap))
                              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
                                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
                                ∃ₛ physAfter slotsAfter : Nat,
                                  ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
                                    slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
                                  SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
                                  ptsTo rb0.sp .full stackArgsBytes ∗
                                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                                  PublicKeyAt srkPtr dqSrk srk ∗
                                  ptsTo ctPtr dqCt ct ∗
                                  IdentityKeyAt localIkPtr dqLik localIk ∗
                                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                                  ptsTo pqMsgPtr dqPq pqMsg ∗
                                  addrOwn ∗
                                  m.Heap physAfter slotsAfter) := by
                          intro rb350 hsp5 hx29_5 hx19_5 hx20_5 hx22_5 hx23_5 hx24_5 hx25_5 hx27_5 hx28_5 hsimd5
                          have hrb5_eq : rb350 = { rb350 with
                              x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x22 := sretPtr,
                              x23 := macBuf, x24 := BitVec.ofNat 64 cap,
                              x25 := BitVec.ofNat 64 b5.length, x27 := BitVec.ofNat 64 pqMsg.length,
                              x28 := 33#64, x29 := fb + 0x120#64, sp := fb } := by
                            cases rb350; dsimp only at hx19_5 hx20_5 hx22_5 hx23_5 hx24_5 hx25_5 hx27_5 hx28_5 hx29_5 hsp5
                            rw [hx19_5, hx20_5, hx22_5, hx23_5, hx24_5, hx25_5, hx27_5, hx28_5, hx29_5, hsp5]
                          rw [hrb5_eq] at hsimd5 ⊢
                          have hb5_len : b5.length + (1 + v6.length + 32) = encLen + 1 := by
                            dsimp only [b5, b4, b4a, b3, b2, b1, b1a, b0]
                            by_cases hp : pqMsg.length = 0 <;> simp [hp, hpk33, henc_sum] <;> omega
                          sep_rw [vecU8CapOwn_open_push1 (fb + 0xd0#64) serBuf cap b5 (by omega)]
                          sym_open_inv as ⟨_, _, _, _⟩
                          sym_steps
                          sym_branch h6_eq
                          · exfalso
                            have := cap_ne_len_of_lt (len := b5.length) (cap := cap) (by omega) (by omega)
                            simp [h6_eq] at this
                          · sym_steps
                            try rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 50#64)) = 0x32#8 from rfl]
                            try rw [bv64_add_ofNat b5.length 1]
                            sep_rw [vecU8CapOwn_close_push1 (fb + 0xd0#64) serBuf cap b5 0x32#8
                              hvec_bnd (by omega) (by omega) hserNe hserBnd]
                            try rw [hx29_50]
                            have hv6_fit : b5.length + 1 + (encodeVarint 32#64).length ≤ cap := by
                              change b5.length + 1 + v6.length ≤ cap; omega
                            sym_call (hvarint 32#64 (b5 ++ [0x32#8]))
                            have hsimd5 := simdCsEq_step hsimd5 hcs
                            let b6a := (b5 ++ [0x32#8]) ++ v6
                            sep_rw [vecU8CapOwn_open_copy (fb + 0xd0#64) serBuf cap 32 b6a
                              (by simp [b6a]; omega)]
                            sym_open_inv as ⟨_, _, _, _⟩
                            sym_steps
                            sym_branch h6_cap
                            · exfalso
                              try simp only [decide_eq_true_eq] at h6_cap
                              exact cap_sub_len_not_lt (used := b6a.length) (n := 32) (cap := cap)
                                (by simp [b6a]; omega) (by omega) (by simpa [b6a] using h6_cap)
                            · sym_steps
                              have hdst6_bnd : (serBuf + BitVec.ofNat 64 b6a.length).toNat + 32 ≤ 2 ^ 64 :=
                                bv64_add_bound hserBnd (by omega) (by simp [b6a]; omega)
                              sym_call (env.hmemcpy .full (keyToBytes32 macKey))
                              sym_open_inv as ⟨_⟩
                              have hsimd5 := simdCsEq_step hsimd5 hcs
                              sym_steps to 0x3b4
                              rw [show BitVec.ofNat 64 b6a.length + 32#64 =
                                  BitVec.ofNat 64 (b6a.length + (keyToBytes32 macKey).length) by
                                rw [hmk32]; exact bv64_add_ofNat b6a.length 32]
                              sep_rw [show ptsToUninit (serBuf + BitVec.ofNat 64 (b6a.length + 32)) (cap - (b6a.length + 32)) ⊢
                                  ptsToUninit (serBuf + BitVec.ofNat 64 (b6a.length + (keyToBytes32 macKey).length))
                                    (cap - (b6a.length + (keyToBytes32 macKey).length)) by rw [hmk32]; exact Entails.rfl]
                              sep_rw [vecU8CapOwn_close_copy (fb + 0xd0#64) serBuf cap b6a
                                (keyToBytes32 macKey) hvec_bnd (by simp [b6a, hmk32]; omega)
                                (by omega) (by omega) hserNe hserBnd]
                              let body := b6a ++ keyToBytes32 macKey
                              have hbody_len : body.length = encLen + 1 := by
                                simp [body, b6a, hmk32]; omega
                              have hbody_eq : body = serializeContent protoSignalCodec ver srk
                                  counter prevCounter ct pqMsg (some (keyToBytes32 macKey)) := by
                                rw [← bug01_serializeContent_eq]
                                dsimp only [body, b6a, b5, b4, b4a, b3, b2, b1, b1a, b0,
                                  v1, v2, v3, v4, v5, v6]
                                by_cases hp : pqMsg.length = 0 <;> simp [hp, List.append_assoc]
                              have hcap_eq : body.length + 8 = cap := by omega
                              sym_bind_regs rbH
                              refine Reaches.mono_pre ?_ (stage3_mac_and_copies F m env rb0 rbH reqStack
                                macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
                                pkBuf ctTmpBuf pqTmpBuf serBuf macBuf
                                dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk
                                counter prevCounter ct pqMsg body localIk remoteIk
                                (pa3 ct.length pqMsg.length physAvail - mallocPhysCost cap)
                                (sa3 ct.length pqMsg.length slotsAvail - mallocSlotsCost cap)
                                physAvail slotsAvail
                                hsp0 rfl rfl rfl rfl rfl rfl
                                (by simp [rbH, body]) rfl rfl rfl
                                hsimd5
                                hmacKeyBnd hctPtrBnd hpqPtrBnd hsret120 hctMax
                                (by omega) hmacNe hmacBnd hpkNe hctTmpNe hpqTmpNe hbody_eq
                                hbud.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.2.2.2.2.2.2.2.2.1
                                hbud.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                hbud.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                hbud.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
                              rw [hcap_eq]; sep_perm
                        -- Now at `0x2e8`: Field 5 (`pq_ratchet` optional)!
                        by_cases hpq0 : pqMsg.length = 0
                        · -- `pqCapW = -1#64` (`pqMsg.length = 0`): jump straight to `0x350`!
                          have hslot50_open :
                              ptsToU64 (fb + 0x50#64) .full
                                (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ⊢
                              ptsToU64 (fb + 0x50#64) .full vecNoneNicheWord := by
                            simp only [hpq0, ↓reduceIte]; exact Entails.rfl
                          have hslot50_close :
                              ptsToU64 (fb + 0x50#64) .full vecNoneNicheWord ⊢
                              ptsToU64 (fb + 0x50#64) .full
                                (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) := by
                            simp only [hpq0, ↓reduceIte]; exact Entails.rfl
                          sep_rw [hslot50_open]
                          sym_steps to 0x350
                          sep_rw [hslot50_close]
                          have hb5_eq : b5 = b4 := by simp [b5, hpq0]
                          sym_bind_regs rbH
                          refine Reaches.mono_pre ?_ (hcont_350 rbH rfl rfl
                            rfl rfl rfl rfl rfl (by rw [hb5_eq]) rfl rfl hsimdE)
                          rw [hb5_eq]; sep_perm
                        · -- `pqMsg.length ≠ 0`: tag `0x2a`, varint `pqMsg.length`, memcpy `pqTmpBuf`!
                          have hpq_ne : pqMsg.length ≠ 0 := hpq0
                          have hslot50_open :
                              ptsToU64 (fb + 0x50#64) .full
                                (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ⊢
                              ptsToU64 (fb + 0x50#64) .full (BitVec.ofNat 64 pqMsg.length) := by
                            simp only [hpq_ne, ↓reduceIte]; exact Entails.rfl
                          have hslot50_close :
                              ptsToU64 (fb + 0x50#64) .full (BitVec.ofNat 64 pqMsg.length) ⊢
                              ptsToU64 (fb + 0x50#64) .full
                                (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) := by
                            simp only [hpq_ne, ↓reduceIte]; exact Entails.rfl
                          sep_rw [hslot50_open]
                          sym_steps
                          sym_branch hpq_skip
                          · exfalso
                            try simp only [beq_iff_eq] at hpq_skip
                            have ht := congrArg BitVec.toNat hpq_skip
                            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega : pqMsg.length < 2 ^ 64)] at ht
                            omega
                          · sep_rw [hslot50_close]
                            have hb4_le : b4.length + (1 + v5.length + pqMsg.length) < cap := by
                              dsimp only [b4, b4a, b3, b2, b1, b1a, b0, cap]
                              simp [hpq_ne, hpk33, henc_sum]; omega
                            sep_rw [vecU8CapOwn_open_push1 (fb + 0xd0#64) serBuf cap b4 (by omega)]
                            sym_open_inv as ⟨_, _, _, _⟩
                            sym_steps
                            sym_branch h5_eq
                            · exfalso
                              have := cap_ne_len_of_lt (len := b4.length) (cap := cap) (by omega) (by omega)
                              simp [h5_eq] at this
                            · sym_steps
                              try rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 42#64)) = 0x2a#8 from rfl]
                              try rw [bv64_add_ofNat b4.length 1]
                              sep_rw [vecU8CapOwn_close_push1 (fb + 0xd0#64) serBuf cap b4 0x2a#8
                                hvec_bnd (by omega) (by omega) hserNe hserBnd]
                              try rw [hx29_50]
                              have hv5_fit : b4.length + 1 + (encodeVarint (BitVec.ofNat 64 pqMsg.length)).length ≤ cap := by
                                change b4.length + 1 + v5.length ≤ cap; omega
                              sym_call (hvarint (BitVec.ofNat 64 pqMsg.length) (b4 ++ [0x2a#8]))
                              have hsimdE := simdCsEq_step hsimdE hcs
                              let b5a := (b4 ++ [0x2a#8]) ++ v5
                              sep_rw [vecU8CapOwn_open_copy (fb + 0xd0#64) serBuf cap pqMsg.length b5a
                                (by simp [b5a]; omega)]
                              sym_open_inv as ⟨_, _, _, _⟩
                              sym_steps
                              sym_branch h5_cap
                              · exfalso
                                try simp only [decide_eq_true_eq] at h5_cap
                                exact cap_sub_len_not_lt (used := b5a.length) (n := pqMsg.length) (cap := cap)
                                  (by simp [b5a]; omega) (by omega) (by simpa [b5a] using h5_cap)
                              · sym_branch h5_z
                                · exfalso
                                  exact hpq_ne (eq_zero_of_bv64_beq_zero (by omega) h5_z)
                                · have hopt_pq : OptTmpBuf m.Block pqTmpBuf pqMsg =
                                      (ptsTo pqTmpBuf .full pqMsg ∗ m.Block pqTmpBuf pqMsg.length) := by
                                    unfold OptTmpBuf; simp [hpq_ne]
                                  rw [hopt_pq]
                                  sep_rw [hsplit_28]
                                  sym_steps
                                  have hdst5_bnd : (serBuf + BitVec.ofNat 64 b5a.length).toNat + (BitVec.ofNat 64 pqMsg.length).toNat ≤ 2 ^ 64 := by
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    exact bv64_add_bound hserBnd (by omega) (by simp [b5a]; omega)
                                  have hpqB := hpqTmpBnd hpq_ne
                                  sym_call (env.hmemcpy .full pqMsg)
                                  sym_open_inv as ⟨_⟩
                                  have hsimdE := simdCsEq_step hsimdE hcs
                                  sym_steps to 0x350
                                  sep_rw [hjoin_28]
                                  try rw [bv64_add_ofNat b5a.length pqMsg.length]
                                  sep_rw [vecU8CapOwn_close_copy (fb + 0xd0#64) serBuf cap b5a pqMsg
                                    hvec_bnd (by simp [b5a]; omega) (by omega) (by omega) hserNe hserBnd]
                                  have hb5_eq : b5a ++ pqMsg = b5 := by
                                    dsimp only [b5, b5a]; simp [hpq_ne, List.append_assoc]
                                  rw [hb5_eq]
                                  sym_bind_regs rbH
                                  refine Reaches.mono_pre (by rw [hopt_pq]; sep_perm)
                                    (hcont_350 rbH rfl rfl rfl rfl rfl rfl rfl
                                      (by rw [← hb5_eq]; simp [rbH])
                                      rfl rfl hsimdE)
                      -- Back at `0x2b4`: finish Field 4 (`ct` copy or skip if `ct = []`)!
                      sep_rw [vecU8CapOwn_open_copy (fb + 0xd0#64) serBuf cap ct.length b4a
                        (by simp [b4a, b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega)]
                      sym_open_inv as ⟨_, _, _, _⟩
                      sym_steps
                      sym_branch h4_cap
                      · exfalso
                        try simp only [decide_eq_true_eq] at h4_cap
                        exact cap_sub_len_not_lt (used := b4a.length) (n := ct.length) (cap := cap)
                          (by simp [b4a, b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega) (by omega)
                          (by simpa [b4a] using h4_cap)
                      · sym_branch h4_z
                        · -- `ct.length = 0`: skip `memcpy`, jump straight to `0x2e8`!
                          have hct0 : ct.length = 0 := eq_zero_of_bv64_beq_zero (by omega) h4_z
                          have hct_nil : ct = [] := List.eq_nil_of_length_eq_zero hct0
                          have hb4_eq : b4 = b4a := by simp [b4, hct_nil]
                          have hclose0 :
                              (ptsToU64 (fb + 0xd0#64) .full (BitVec.ofNat 64 cap) ∗
                               ptsToU64 (fb + 0xd8#64) .full serBuf ∗
                               ptsToU64 (fb + 0xe0#64) .full (BitVec.ofNat 64 b4a.length) ∗
                               ptsTo serBuf .full b4a ∗
                               ptsToUninit (serBuf + BitVec.ofNat 64 b4a.length) ct.length ∗
                               ptsToUninit (serBuf + BitVec.ofNat 64 (b4a.length + ct.length)) (cap - (b4a.length + ct.length))) ⊢
                              VecU8CapOwn (fb + 0xd0#64) serBuf cap b4 := by
                            rw [hct0, hb4_eq]; unfold VecU8CapOwn
                            simp only [ptsToUninit_zero, emp_sepConj, Nat.add_zero]
                            exact pure_sepConj_intro_left
                              ⟨hvec_bnd, by simp [b4a, b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega,
                               by omega, by omega, hserNe, hserBnd⟩ (by sep_perm)
                          sep_rw [hclose0]
                          sym_bind_regs rbH
                          refine Reaches.mono_pre (by sep_perm)
                            (hcont_2e8 rbH rfl rfl rfl rfl rfl rfl rfl
                              (by rw [hb4_eq]) rfl rfl hsimd2)
                        · -- `ct.length ≠ 0`: memcpy `ctTmpBuf`, update len, fall into `0x2e8`!
                          have hct_ne : ct.length ≠ 0 := by intro h0; simp [h0] at h4_z
                          have hopt_ct : OptTmpBuf m.Block ctTmpBuf ct =
                              (ptsTo ctTmpBuf .full ct ∗ m.Block ctTmpBuf ct.length) := by
                            unfold OptTmpBuf; simp [hct_ne]
                          rw [hopt_ct]
                          sym_steps
                          have hdst4_bnd : (serBuf + BitVec.ofNat 64 b4a.length).toNat + (BitVec.ofNat 64 ct.length).toNat ≤ 2 ^ 64 := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            exact bv64_add_bound hserBnd (by omega) (by simp [b4a, b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega)
                          have hctB := hctTmpBnd hct_ne
                          sym_call (env.hmemcpy .full ct)
                          sym_open_inv as ⟨_⟩
                          have hsimd2 := simdCsEq_step hsimd2 hcs
                          sym_steps to 0x2e8
                          try rw [bv64_add_ofNat b4a.length ct.length]
                          sep_rw [vecU8CapOwn_close_copy (fb + 0xd0#64) serBuf cap b4a ct
                            hvec_bnd (by simp [b4a, b3, b2, b1, b1a, b0, hpk33, cap, henc_sum]; omega)
                            (by omega) (by omega) hserNe hserBnd]
                          sym_bind_regs rbH
                          refine Reaches.mono_pre (by rw [hopt_ct]; sep_perm)
                            (hcont_2e8 rbH rfl rfl rfl rfl rfl rfl rfl
                              (by simp [rbH, b4]) rfl rfl hsimd2)
      · -- `tbz x24, #63` NOT taken: impossible since `cap < 2^63`!
        exfalso
        have h9 : (BitVec.ofNat 64 (protoWireSignalMessageEncodedLen hdr) + 9#64).toNat < 2 ^ 63 := by
          have : protoWireSignalMessageEncodedLen hdr + 9 < 2 ^ 63 := by omega
          bv_omega
        rw [bit63_false_of_lt h9] at htbz
        exact Bool.noConfusion htbz

/-! ## 3. Top-Level `Bug01` `SignalMessage::new` Contract (`0-sorry`) -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
/-- Layout-generic `0-sorry` `AbiCallOk` contract for the mutated `SignalMessage::new` atom
under `Bug01` (`synthetic-addr-key-leak`), satisfying `SpqrSendExtDeps.signalMessageNewCallSpec`
with `smBuild := bug01SignalMessageNew F`. -/
theorem bug01_signal_message_new_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hcomputeMac : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug01SmNewAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsym : pl.symAddr signalMessageNewSym = pl.atomAddr bug01SmNewAtom.id)
    (hno_veneer : ∀ off, pl.veneerAt bug01SmNewAtom.id off = none)
    (henc : pl.atomAddr mutEncLenWireSmAtomId = pl.atomAddr encLenWireSignalMessageAtom.id)
    (hvar : pl.atomAddr mutEncodeVarintAtomId = pl.atomAddr prostEncodeVarintVecAtom.id)
    (hmac : pl.atomAddr mutComputeMacAtomId = pl.atomAddr computeMacAtom.id)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block
        macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
        sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed
        (smNewStackNeed m)
        (smBuild := bug01SignalMessageNew F)) := by
  rw [hsym]
  let env : SmNewEnv (ctx := ctx) F m :=
    { hpl, rt, hcore, hcrypto, hcodecs, hcomputeMac, hcode, hrt, hm,
      hno_veneer, henc, hvar, hmac, hsha256, hmemcpy, hmemset }
  have v5c := hno_veneer 0x5c
  have v68 := hno_veneer 0x68
  have v7c := hno_veneer 0x7c
  have v84 := hno_veneer 0x84
  have v94 := hno_veneer 0x94
  have va0 := hno_veneer 0xa0
  have vb4 := hno_veneer 0xb4
  have vc0 := hno_veneer 0xc0
  have vcc := hno_veneer 0xcc
  have ve0 := hno_veneer 0xe0
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [signalMessageNewCallSpec]
  rw [bug01Sm_ignore_addrs (a1 := serializedAddrs) (a2 := none)]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8,
    hsp30, hmacKeyBnd, hctPtrBnd, hpqPtrBnd, hsret8, hsret120, hctMax, hphys, hslots⟩
  have hmax_lt : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hmk32 : (keyToBytes32 macKey).length = 32 := by simp [keyToBytes32]
  have hbud := bug01_budgets_ok ct.length pqMsg.length 9 physAvail slotsAvail (by omega) hphys hslots
  have h6144 := smNewStackNeed_ge_6144 m
  have h384 : 384 ≤ smNewStackNeed m := by omega
  have hreq_ge : 5760 ≤ smNewStackNeed m - 384 := by omega
  have hmalloc_stk : m.mallocStackNeed ≤ smNewStackNeed m - 384 := smNewStackNeed_malloc m
  have hfree_stk : m.freeStackNeed ≤ smNewStackNeed m - 384 := smNewStackNeed_free m
  have hpkser_stk : 32 + m.mallocStackNeed ≤ smNewStackNeed m - 384 := smNewStackNeed_pkser m
  have hsb_extract : StackBelow rb0.sp (smNewStackNeed m) ⊢
      ⌜smNewStackNeed m ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp (smNewStackNeed m) := by
    unfold StackBelow; refine pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  sep_rw [hsb_extract]
  sym_open_inv as ⟨hsp_le⟩
  sym_stack_alloc 0x180
  let fb := rb0.sp - 0x180#64
  have hfb_sub : fb.toNat = rb0.sp.toNat - 0x180 := by
    dsimp only [fb]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 384 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod16 : fb.toNat % 16 = 0 := by omega
  have hrb0_eq : rb0 = { rb0 with
      x0 := ver.zeroExtend 64, x1 := macKeyPtr, x2 := 32#64,
      x3 := localAddrOptPtr, x4 := remoteAddrPtr, x5 := srkPtr, x8 := sretPtr } := by
    cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hx8
    rw [hx0, hx1, hx2, hx3, hx4, hx5, hx8]
  have hregs0 : regsOwn rb0 = regsOwn { rb0 with
      x0 := ver.zeroExtend 64, x1 := macKeyPtr, x2 := 32#64,
      x3 := localAddrOptPtr, x4 := remoteAddrPtr, x5 := srkPtr, x8 := sretPtr } :=
    congrArg regsOwn hrb0_eq
  rw [hregs0]
  -- Split the `0x180` stack frame into the exact slots accessed by Stages 1–4.
  stack_frame split fb [8, 8, 8, 16, 16, 4, 4, 8, 8, 8, 8, 112, 16, 8, 48, 8, 16, 16, 16, 16, 16, 16]
  have hstack_split :
      ptsTo rb0.sp .full
        (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
         leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
         leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)) ⊢
      (ptsTo rb0.sp .full (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length)) ∗
       ptsTo (rb0.sp + 0x10#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
       ptsTo (rb0.sp + 0x20#64) .full (leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length))) := by
    rw [stackArgs_split]; exact Entails.rfl
  have hstack_join :
      (ptsTo rb0.sp .full (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length)) ∗
       ptsTo (rb0.sp + 0x10#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
       ptsTo (rb0.sp + 0x20#64) .full (leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length))) ⊢
      ptsTo rb0.sp .full
        (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
         leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
         leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)) := by
    rw [stackArgs_split]; exact Entails.rfl
  sep_rw [hstack_split]
  -- Step `0x000 .. 0x05c`: save callee-saved regs, spill args, resolve `cbz x2` (`32 ≠ 0`) → `rust_no_alloc_shim`.
  sym_steps
  simp only [word64_readSlice16_0, word64_readSlice16_8, mov_w_trunc32 _ counter hx6, mov_w_trunc32 _ prevCounter hx7]
  rw [← trunc32_zext64_u8 ver]
  · -- `0x05c .. 0x07c`: allocate `macBuf` (32 B) and `memcpy(macBuf, macKeyPtr, 32)`.
    have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
    have halloc32 := rt.rust_alloc_ok m physAvail slotsAvail hrt hm
    have hsimd := simdCsEq_refl rb0
    sym_call hshim
    have hsimd := simdCsEq_step hsimd hcs
    sym_steps
    have h32_phys : mallocPhysCost 32 ≤ physAvail := hbud.1
    have h32_slots : mallocSlotsCost 32 ≤ slotsAvail := hbud.2.1
    have h32_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
        mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧
        mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
      ⟨by decide, by decide, by decide, by decide, hbud.1, hbud.2.1⟩
    sym_call halloc32
    have hsimd := simdCsEq_step hsimd hcs
    sym_open_inv as ⟨hmacNe, _, _, hmacBnd⟩
    sym_branch hoom32
    · exfalso; simp [hmacNe] at hoom32
    · set macBuf := rb_ret.x0
      have hmacBnd32 : macBuf.toNat + 32 ≤ 2 ^ 64 := by omega
      sym_steps
      sym_call (hmemcpy dqMac (keyToBytes32 macKey))
      sym_open_inv as ⟨_⟩
      have hsimd := simdCsEq_step hsimd hcs
      -- `0x080 .. 0x08c`: call `PublicKey::serialize(srkPtr)` → `(pkBuf, 33)`.
      sym_steps
      have h33_phys : mallocPhysCost 33 ≤ physAvail - mallocPhysCost 32 := hbud.2.2.1
      have h33_slots : mallocSlotsCost 33 ≤ slotsAvail - mallocSlotsCost 32 := hbud.2.2.2.1
      have hpkser := public_key_serialize_sym_ok m srkPtr dqSrk srk
        (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) hpl rt hcore hrt hm
      sym_call hpkser
      have hsimd := simdCsEq_step hsimd hcs
      unfold BoxSliceRegsOwn
      have hpk33 : srk.serialize.length = 33 := by simp [PublicKey.serialize, srk.bytes.toList_length]
      simp only [hpk33, show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
      sym_open_inv as ⟨_, hpkNe, hpkBnd, hpkLen_eq⟩
      rw [hpkLen_eq]
      set pkBuf := rb_ret.x0
      sym_steps
      -- Recombine caller stackArgsBytes (never read again after `0x44`!).
      sep_rw [hstack_join]
      -- Shared helper for `0x0bc .. 0x118` (`pqMsg` copy → `stage2_encode_to_3b4`)!
      have hcopy_pq_bc : ∀ (rbP : MachineRegs) (ctTmpBuf : BitVec 64),
          rbP.sp = fb → rbP.x29 = fb + 0x120#64 →
          rbP.x19 = 32#64 → rbP.x20 = BitVec.ofNat 64 ct.length →
          rbP.x21 = prevCounter.zeroExtend 64 → rbP.x22 = sretPtr →
          rbP.x23 = macBuf → rbP.x24 = pkBuf →
          rbP.x25 = counter.zeroExtend 64 → rbP.x26 = srkPtr →
          rbP.x27 = BitVec.ofNat 64 pqMsg.length → rbP.x28 = 33#64 →
          SimdCsEq rb0 rbP →
          (ct.length ≠ 0 → ctTmpBuf ≠ 0#64) →
          (ct.length ≠ 0 → ctTmpBuf.toNat + ct.length ≤ 2 ^ 64) →
          Reaches onExit (pl.atomAddr bug01SmNewAtom.id + 0xbc#64)
            (ctx ∗ regsOwn rbP ∗ StackBelow fb (smNewStackNeed m - 0x180) ∗
             ptsToUninit fb 8 ∗
             ptsToU64 (fb + 0x8#64) .full srkPtr ∗
             ptsToU64 (fb + 0x10#64) .full localIkPtr ∗
             ptsTo (fb + 0x18#64) .full (leBytes64 remoteIkPtr ++ leBytes64 macKeyPtr) ∗
             ptsToUninit (fb + 0x28#64) 16 ∗
             ptsToUninit (fb + 0x38#64) 4 ∗
             ptsToU32 (fb + 0x3c#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
             ptsToU64 (fb + 0x40#64) .full pqMsgPtr ∗
             ptsToU64 (fb + 0x48#64) .full ctPtr ∗
             ptsToUninit (fb + 0x50#64) 8 ∗
             ptsToU64 (fb + 0x58#64) .full ctTmpBuf ∗
             ptsToUninit (fb + 0x60#64) 0x70 ∗
             ptsToUninit (fb + 0xd0#64) 16 ∗
             ptsToUninit (fb + 0xe0#64) 8 ∗
             ptsToUninit (fb + 0xe8#64) 48 ∗
             ptsToUninit (fb + 0x118#64) 8 ∗
             ptsTo (fb + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
             ptsTo (fb + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
             ptsTo (fb + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
             ptsTo (fb + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
             ptsTo (fb + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
             ptsTo (fb + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
             ptsToUninit sretPtr 120 ∗
             ptsTo rb0.sp .full
               (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
                leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
                leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)) ∗
             ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
             PublicKeyAt srkPtr dqSrk srk ∗
             ptsTo ctPtr dqCt ct ∗
             IdentityKeyAt localIkPtr dqLik localIk ∗
             IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
             ptsTo pqMsgPtr dqPq pqMsg ∗
             addrOwn ∗
             ptsTo pkBuf .full srk.serialize ∗ m.Block pkBuf 33 ∗
             OptTmpBuf m.Block ctTmpBuf ct ∗
             ptsTo macBuf .full (keyToBytes32 macKey) ∗ m.Block macBuf 32 ∗
             m.Heap (pa2 ct.length physAvail) (sa2 ct.length slotsAvail))
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (smNewStackNeed m) ∗
              ∃ₛ physAfter slotsAfter : Nat,
                ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
                  slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
                SignalMessageResultOwn m.Block sretPtr .full
                  (.ok (bug01SignalMessageNew F ver macKey none srk counter prevCounter
                          ct localIk remoteIk pqMsg,
                        (bug01SignalMessageNew F ver macKey none srk counter prevCounter
                          ct localIk remoteIk pqMsg).addresses)) ∗
                ptsTo rb0.sp .full
                  (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
                   leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
                   leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)) ∗
                ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                PublicKeyAt srkPtr dqSrk srk ∗
                ptsTo ctPtr dqCt ct ∗
                IdentityKeyAt localIkPtr dqLik localIk ∗
                IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                ptsTo pqMsgPtr dqPq pqMsg ∗
                addrOwn ∗
                m.Heap physAfter slotsAfter) := by
        intro rbP ctTmpBuf hspP hx29P hx19P hx20P hx21P hx22P hx23P hx24P hx25P hx26P hx27P hx28P
          hsimdP hctTmpNe hctTmpBnd
        have hrbP_eq : rbP = { rbP with
            x19 := 32#64, x20 := BitVec.ofNat 64 ct.length, x21 := prevCounter.zeroExtend 64,
            x22 := sretPtr, x23 := macBuf, x24 := pkBuf, x25 := counter.zeroExtend 64,
            x26 := srkPtr, x27 := BitVec.ofNat 64 pqMsg.length, x28 := 33#64,
            x29 := fb + 0x120#64, sp := fb } := by
          cases rbP; dsimp only at hx19P hx20P hx21P hx22P hx23P hx24P hx25P hx26P hx27P hx28P hx29P hspP
          rw [hx19P, hx20P, hx21P, hx22P, hx23P, hx24P, hx25P, hx26P, hx27P, hx28P, hx29P, hspP]
        rw [hrbP_eq] at hsimdP ⊢
        sym_branch hpq_z
        · -- `pqMsg.length = 0`: jumped to `0x114` (`mov x9, #-1; 0x118`)!
          have hpq0 : pqMsg.length = 0 := eq_zero_of_bv64_beq_zero (by omega) hpq_z
          sym_steps to 0x118
          sym_bind_regs rbH
          refine Reaches.mono_pre ?_ (stage2_encode_to_3b4 F m env rb0 rbH (smNewStackNeed m)
            macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
            pkBuf ctTmpBuf srkPtr macBuf
            dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
            ct pqMsg localIk remoteIk physAvail slotsAvail
            ⟨hsp, Nat.le_refl _, hsp_le⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp [rbH, hpq0, vecNoneNicheWord])
            hsimdP hmacKeyBnd hctPtrBnd hpqPtrBnd hsret120 hctMax hphys hslots
            hpkNe hpkBnd hctTmpNe hctTmpBnd (fun h => absurd hpq0 h) (fun h => absurd hpq0 h) hmacNe hmacBnd32)
          have hopt0 : OptTmpBuf m.Block srkPtr pqMsg = emp := by unfold OptTmpBuf; simp [hpq0]
          have hpa_eq : pa2 ct.length physAvail = pa3 ct.length pqMsg.length physAvail := by
            dsimp only [pa3]; simp [hpq0]
          have hsa_eq : sa2 ct.length slotsAvail = sa3 ct.length pqMsg.length slotsAvail := by
            dsimp only [sa3]; simp [hpq0]
          rw [hopt0, hpa_eq, hsa_eq, emp_sepConj]; sep_perm
        · -- `pqMsg.length ≠ 0`: alloc + memcpy `pqTmpBuf`, `b 0x118`!
          have hpq_ne : pqMsg.length ≠ 0 := by intro h0; simp [h0] at hpq_z
          have halloc_pq := rt.rust_alloc_ok m (pa2 ct.length physAvail) (sa2 ct.length slotsAvail) hrt hm
          sym_call hshim
          have hsimdP := simdCsEq_step hsimdP hcs
          sym_steps
          have hpq_alloc : 1 ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
              (BitVec.ofNat 64 pqMsg.length).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ pa2 ct.length physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ sa2 ct.length slotsAvail := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact ⟨by omega, by omega, by decide, by simp; omega, hbud.2.2.2.2.2.2.1, hbud.2.2.2.2.2.2.2.1⟩
          sym_call halloc_pq
          have hsimdP := simdCsEq_step hsimdP hcs
          sym_open_inv as ⟨hpqTmpNe, _, _, hpqTmpBnd⟩
          sym_branch hoom_pq
          · exfalso; simp [hpqTmpNe] at hoom_pq
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpqTmpBnd ⊢
            set pqTmpBuf := rb_ret.x0
            sym_steps
            sym_call (hmemcpy dqPq pqMsg)
            sym_open_inv as ⟨_⟩
            have hsimdP := simdCsEq_step hsimdP hcs
            sym_steps to 0x118
            sym_bind_regs rbH
            refine Reaches.mono_pre ?_ (stage2_encode_to_3b4 F m env rb0 rbH (smNewStackNeed m)
              macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
              pkBuf ctTmpBuf pqTmpBuf macBuf
              dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
              ct pqMsg localIk remoteIk physAvail slotsAvail
              ⟨hsp, Nat.le_refl _, hsp_le⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by simp [rbH, hpq_ne]) hsimdP
              hmacKeyBnd hctPtrBnd hpqPtrBnd hsret120 hctMax hphys hslots
              hpkNe hpkBnd hctTmpNe hctTmpBnd (fun _ => hpqTmpNe) (fun _ => hpqTmpBnd) hmacNe hmacBnd32)
            have hopt_pq : OptTmpBuf m.Block pqTmpBuf pqMsg = (ptsTo pqTmpBuf .full pqMsg ∗ m.Block pqTmpBuf pqMsg.length) := by
              unfold OptTmpBuf; simp [hpq_ne]
            have hpa_eq : pa2 ct.length physAvail - mallocPhysCost pqMsg.length =
                pa3 ct.length pqMsg.length physAvail := by dsimp only [pa3]; simp [hpq_ne]
            have hsa_eq : sa2 ct.length slotsAvail - mallocSlotsCost pqMsg.length =
                sa3 ct.length pqMsg.length slotsAvail := by dsimp only [sa3]; simp [hpq_ne]
            rw [hopt_pq, hpa_eq, hsa_eq]; sep_perm
      -- Now at `0x090`: `cbz x20, 0x104` (`ct` temporary copy)!
      sym_branch hct_z
      · -- `ct.length = 0`: jumped to `0x104` (`mov w8, #1; str x8, [sp, #0x58]; str x26, [sp, #0x8]; cbnz x27, 0xc0`)!
        have hct0 : ct.length = 0 := eq_zero_of_bv64_beq_zero (by omega) hct_z
        sym_steps
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : BitVec 64)) = 1#64 from rfl]
        sym_branch hpq_nz
        · -- `pqMsg.length ≠ 0`: jumped back to `0xc0`!
          have hpq_ne : pqMsg.length ≠ 0 := by intro h0; simp [h0] at hpq_nz
          have halloc_pq := rt.rust_alloc_ok m (pa1 physAvail) (sa1 slotsAvail) hrt hm
          sym_call hshim
          have hsimd := simdCsEq_step hsimd hcs
          sym_steps
          have hpq_alloc : 1 ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
              (BitVec.ofNat 64 pqMsg.length).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ pa1 physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 pqMsg.length).toNat ≤ sa1 slotsAvail := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact ⟨by omega, by omega, by decide, by simp; omega,
              by simpa [pa2, hct0] using hbud.2.2.2.2.2.2.1,
              by simpa [sa2, hct0] using hbud.2.2.2.2.2.2.2.1⟩
          sym_call halloc_pq
          have hsimd := simdCsEq_step hsimd hcs
          sym_open_inv as ⟨hpqTmpNe, _, _, hpqTmpBnd⟩
          sym_branch hoom_pq
          · exfalso; simp [hpqTmpNe] at hoom_pq
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpqTmpBnd ⊢
            set pqTmpBuf := rb_ret.x0
            sym_steps
            sym_call (hmemcpy dqPq pqMsg)
            sym_open_inv as ⟨_⟩
            have hsimd := simdCsEq_step hsimd hcs
            sym_steps to 0x118
            sym_bind_regs rbH
            refine Reaches.mono_pre ?_ (stage2_encode_to_3b4 F m env rb0 rbH (smNewStackNeed m)
              macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
              pkBuf 1#64 pqTmpBuf macBuf
              dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
              ct pqMsg localIk remoteIk physAvail slotsAvail
              ⟨hsp, Nat.le_refl _, hsp_le⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by simp [rbH, hpq_ne]) hsimd
              hmacKeyBnd hctPtrBnd hpqPtrBnd hsret120 hctMax hphys hslots
              hpkNe hpkBnd (fun h => absurd hct0 h) (fun h => absurd hct0 h) (fun _ => hpqTmpNe) (fun _ => hpqTmpBnd) hmacNe hmacBnd32)
            have hopt_ct : OptTmpBuf m.Block 1#64 ct = emp := by unfold OptTmpBuf; simp [hct0]
            have hopt_pq : OptTmpBuf m.Block pqTmpBuf pqMsg = (ptsTo pqTmpBuf .full pqMsg ∗ m.Block pqTmpBuf pqMsg.length) := by
              unfold OptTmpBuf; simp [hpq_ne]
            have hpa_eq : pa1 physAvail - mallocPhysCost pqMsg.length =
                pa3 ct.length pqMsg.length physAvail := by dsimp only [pa3, pa2]; simp [hct0, hpq_ne]
            have hsa_eq : sa1 slotsAvail - mallocSlotsCost pqMsg.length =
                sa3 ct.length pqMsg.length slotsAvail := by dsimp only [sa3, sa2]; simp [hct0, hpq_ne]
            rw [hopt_ct, hopt_pq, hpa_eq, hsa_eq]; simp only [emp_sepConj]; sep_perm
        · -- `pqMsg.length = 0`: falls through to `0x114` (`mov x9, #-1; 0x118`)!
          have hpq0 : pqMsg.length = 0 := eq_zero_of_bv64_bne_false (by omega) hpq_nz
          sym_steps to 0x118
          sym_bind_regs rbH
          refine Reaches.mono_pre ?_ (stage2_encode_to_3b4 F m env rb0 rbH (smNewStackNeed m)
            macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
            pkBuf 1#64 srkPtr macBuf
            dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter
            ct pqMsg localIk remoteIk physAvail slotsAvail
            ⟨hsp, Nat.le_refl _, hsp_le⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp [rbH, hpq0, vecNoneNicheWord]) hsimd
            hmacKeyBnd hctPtrBnd hpqPtrBnd hsret120 hctMax hphys hslots
            hpkNe hpkBnd (fun h => absurd hct0 h) (fun h => absurd hct0 h) (fun h => absurd hpq0 h) (fun h => absurd hpq0 h) hmacNe hmacBnd32)
          have hopt_ct : OptTmpBuf m.Block 1#64 ct = emp := by unfold OptTmpBuf; simp [hct0]
          have hopt_pq : OptTmpBuf m.Block srkPtr pqMsg = emp := by unfold OptTmpBuf; simp [hpq0]
          have hpa_eq : physAvail - mallocPhysCost 32 - mallocPhysCost 33 =
              pa3 ct.length pqMsg.length physAvail := by
            dsimp only [pa3, pa2, pa1]; simp [hct0, hpq0]
          have hsa_eq : slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 33 =
              sa3 ct.length pqMsg.length slotsAvail := by
            dsimp only [sa3, sa2, sa1]; simp [hct0, hpq0]
          rw [hopt_ct, hopt_pq, hpa_eq, hsa_eq]; simp only [emp_sepConj]; sep_perm
      · -- `ct.length ≠ 0`: alloc + memcpy `ctTmpBuf`, store `srkPtr`, fall into `hcopy_pq_bc`!
        have hct_ne : ct.length ≠ 0 := by intro h0; simp [h0] at hct_z
        have halloc_ct := rt.rust_alloc_ok m (pa1 physAvail) (sa1 slotsAvail) hrt hm
        sym_call hshim
        have hsimd := simdCsEq_step hsimd hcs
        sym_steps
        have hct_alloc : 1 ≤ (BitVec.ofNat 64 ct.length).toNat ∧
            (BitVec.ofNat 64 ct.length).toNat ≤ MAX_MALLOC_REQ ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 ct.length).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 ct.length).toNat ≤ pa1 physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 ct.length).toNat ≤ sa1 slotsAvail := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by omega, by omega, by decide, by simp; omega, hbud.2.2.2.2.1, hbud.2.2.2.2.2.1⟩
        sym_call halloc_ct
        have hsimd := simdCsEq_step hsimd hcs
        sym_open_inv as ⟨hctTmpNe, _, _, hctTmpBnd⟩
        sym_branch hoom_ct
        · exfalso; simp [hctTmpNe] at hoom_ct
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hctTmpBnd ⊢
          set ctTmpBuf := rb_ret.x0
          sym_steps
          sym_call (hmemcpy dqCt ct)
          sym_open_inv as ⟨_⟩
          have hsimd := simdCsEq_step hsimd hcs
          sym_steps to 0xbc
          sym_bind_regs rbH
          refine Reaches.mono_pre ?_ (hcopy_pq_bc rbH ctTmpBuf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd
            (fun _ => hctTmpNe) (fun _ => hctTmpBnd))
          have hopt_ct : OptTmpBuf m.Block ctTmpBuf ct = (ptsTo ctTmpBuf .full ct ∗ m.Block ctTmpBuf ct.length) := by
            unfold OptTmpBuf; simp [hct_ne]
          have hpa_eq : pa1 physAvail - mallocPhysCost ct.length = pa2 ct.length physAvail := by
            dsimp only [pa2]; simp [hct_ne]
          have hsa_eq : sa1 slotsAvail - mallocSlotsCost ct.length = sa2 ct.length slotsAvail := by
            dsimp only [sa2]; simp [hct_ne]
          rw [hopt_ct, hpa_eq, hsa_eq]; sep_perm

end BugInjection.Proofs.Computational.Bug01.SignalMessageNew
