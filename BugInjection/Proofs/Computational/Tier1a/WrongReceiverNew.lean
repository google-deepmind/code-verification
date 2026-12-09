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
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.SessionDecode
public import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `Historical/WrongReceiverUks` `SignalMessage::new` Proof (`WrongReceiverNew`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`SignalMessage::new` (`wrongReceiverNewAtom`) under `Historical/WrongReceiverUks`
when `ct.length ≠ 0 ∧ pqMsg.length ≠ 0`.

The bug omits `SignalMessage::serialize_addresses` (wire field 6) completely,
producing `(SignalMessage.new F protoSignalCodec ver macKey none ..., none)`
regardless of the `localAddrOptPtr` / `remoteAddrPtr` arguments. Zero
`Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsToUninit_add ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right sepExists
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey ShaCompress SignalMessage computeMac
  serializeContent versionByte
)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (computeMac_length)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeKey encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptBoxSliceOwn PublicKeyAt RustBoxSliceOwn RustVecU8Own
  SignalMessageOwn SignalMessageResultOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptU32WordAt OptWireVecSlotAt ProtoWireSignalMessageAt
  ProtoWireSignalMessageHdr WireVecSlot optBytesFieldLen optU32FieldLen
  protoWireSignalMessageEncodedLen varintLen varintLen_bounds
  wireSignalMessageEncodedLenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  bytesMergeStepPhys_mono encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
  protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed
  spqrProto_encodeVarint_length vecU8CapOwn_close_copy vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp (
  wrongReceiverNewAtom wrongReceiverNewHints wrongReceiverNewIR
  wrongReceiverNewMachCFG wrongReceiverNew_all64 wrongReceiverNew_decompiled
  wrongReceiverNew_ir_0 wrongReceiverNew_ir_1 wrongReceiverNew_ir_2
  wrongReceiverNew_ir_3 wrongReceiverNew_ir_4 wrongReceiverNew_ir_7
  wrongReceiverNew_ir_8 wrongReceiverNew_ir_9 wrongReceiverNew_ir_12
  wrongReceiverNew_ir_13 wrongReceiverNew_ir_14 wrongReceiverNew_ir_15
  wrongReceiverNew_ir_16 wrongReceiverNew_ir_17 wrongReceiverNew_ir_18
  wrongReceiverNew_ir_19 wrongReceiverNew_ir_20 wrongReceiverNew_ir_21
  wrongReceiverNew_ir_22 wrongReceiverNew_ir_23 wrongReceiverNew_ir_24
  wrongReceiverNew_ir_25 wrongReceiverNew_ir_26 wrongReceiverNew_ir_27
  wrongReceiverNew_ir_28 wrongReceiverNew_ir_29 wrongReceiverNew_ir_30
  wrongReceiverNew_ir_31 wrongReceiverNew_ir_32 wrongReceiverNew_ir_34
  wrongReceiverNew_ir_35 wrongReceiverNew_ir_36 wrongReceiverNew_ir_37
  wrongReceiverNew_ir_38 wrongReceiverNew_ir_46 wrongReceiverNew_ir_49
  wrongReceiverNew_ir_50 wrongReceiverNew_ir_51 wrongReceiverNew_ir_52
  wrongReceiverNew_ir_53
)
open VDec.IR (CalleeEnv IRCallSpec IRReaches Val)
open VDec.Lift (
  abiCallSpec allBlockIn64_withMaxCalleeStack allocaBaseOf
  calleeAbiEnvTail_ofList calleeEntryOkTail_data calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEnvOfList checkFnDecompiled_withMaxCalleeStack
  checkFnMachAtom_mono_got checkFnMachAtom_noGot fnAbiBridgeStack_of_fixed
  gotSlotsOk_of_noGot liftFnAtom_reaches_core_stack_sp stackArgsOwn
)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- Mutated `SignalMessage::new` model under `Historical/WrongReceiverUks`:
always drops addresses (`none`). -/
def wrongReceiverSmNew (F : ShaCompress)
    (ver : BitVec 8) (macKey : BitVec 256)
    (_serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  (SignalMessage.new F protoSignalCodec ver macKey none srk counter prevCounter
    ct localIk remoteIk pqMsg, none)

/-! ## 1. Pure Arithmetic, Memory, & Budget Helpers -/

private theorem wr_budgets_ok (ctLen pqLen cap physAvail slotsAvail : Nat)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    let pa1 := physAvail - mallocPhysCost 33
    let sa1 := slotsAvail - mallocSlotsCost 33
    let pa2 := pa1 - mallocPhysCost ctLen
    let sa2 := sa1 - mallocSlotsCost ctLen
    let pa3 := pa2 - mallocPhysCost pqLen
    let sa3 := sa2 - mallocSlotsCost pqLen
    let pa4 := pa3 - mallocPhysCost cap
    let sa4 := sa3 - mallocSlotsCost cap
    mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail ∧
    mallocPhysCost ctLen ≤ pa1 ∧ mallocSlotsCost ctLen ≤ sa1 ∧
    mallocPhysCost pqLen ≤ pa2 ∧ mallocSlotsCost pqLen ≤ sa2 ∧
    mallocPhysCost cap ≤ pa3 ∧ mallocSlotsCost cap ≤ sa3 ∧
    2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤ pa4 ∧
    2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤
      sa4 ∧
    physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
      computeMacPhysAfter pa4 - mallocPhysCost ctLen - mallocPhysCost pqLen ∧
    slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter sa4 - mallocSlotsCost ctLen -
        mallocSlotsCost pqLen := by
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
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
  generalize (1081344 : Nat) = K at hphys hp33 ⊢
  generalize mallocPhysCost 33 = m33 at hp33 ⊢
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
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem wr_wireLen_le (hdr : ProtoWireSignalMessageHdr)
    (ctLen pqLen : Nat) (rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (hrk : hdr.ratchetKey = some ⟨33, rkPtr, 33⟩)
    (hct : hdr.ciphertext = some ⟨ctLen, ctTmpPtr, ctLen⟩)
    (hpq : hdr.pqRatchet = some ⟨pqLen, pqTmpPtr, pqLen⟩)
    (haddr : hdr.addresses = none)
    (_hcnt : hdr.counter.isSome = true)
    (_hpcnt : hdr.previousCounter.isSome = true) :
    protoWireSignalMessageEncodedLen hdr ≤ ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen
  rw [hrk, hct, hpq, haddr]
  have h1 : optBytesFieldLen (some 33) ≤ 44 := by
    dsimp only [optBytesFieldLen]; have := (varintLen_bounds 33#64).2; omega
  have h2 : optU32FieldLen hdr.counter ≤ 11 := by
    cases hdr.counter with
    | none => simp [optU32FieldLen]
    | some v =>
      dsimp only [optU32FieldLen]
      have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h3 : optU32FieldLen hdr.previousCounter ≤ 11 := by
    cases hdr.previousCounter with
    | none => simp [optU32FieldLen]
    | some v =>
      dsimp only [optU32FieldLen]
      have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h4 : optBytesFieldLen (some ctLen) ≤ 11 + ctLen := by
    dsimp only [optBytesFieldLen]
    have := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2; omega
  have h5 : optBytesFieldLen (some pqLen) ≤ 11 + pqLen := by
    dsimp only [optBytesFieldLen]
    have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; omega
  have h6 : optBytesFieldLen none = 0 := rfl
  dsimp only [Option.map] at h1 h4 h5 ⊢
  omega

private theorem wr_content_len_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (hpqNz : pqMsg.length ≠ 0) (rkPtr ctTmpPtr pqTmpPtr : BitVec 64) :
    let hdr : ProtoWireSignalMessageHdr :=
      { ratchetKey := some ⟨33, rkPtr, 33⟩
        ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
        pqRatchet := some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
        addresses := none
        counter := some counter
        previousCounter := some prevCounter }
    (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg
      none).length = 1 + protoWireSignalMessageEncodedLen hdr := by
  intro hdr
  have hpqEmpty : pqMsg.isEmpty = false := by
    cases pqMsg with
    | nil => exact absurd rfl hpqNz
    | cons _ _ => rfl
  have hp := protoWireSignalMessageEncodedLen_eq hdr
    { ratchetKey := some srk.serialize, counter := some counter,
      previousCounter := some prevCounter, ciphertext := some ct,
      pqRatchet := if pqMsg.isEmpty then none else some pqMsg,
      addresses := none }
    (by simp [hdr, PublicKey.serialize]) rfl rfl rfl
    (by simp [hdr, hpqEmpty]) rfl
  unfold serializeContent; simp [hp]; omega

private theorem wr_stackArgs6_eq (sp : BitVec 64)
    (v0 v1 v2 v3 v4 v5 : BitVec 64) :
    stackArgsOwn sp .full [v0, v1, v2, v3, v4, v5] =
      ptsTo sp .full
        (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++ leBytes64 v3 ++
          leBytes64 v4 ++ leBytes64 v5) := by
  have hl : ∀ v : BitVec 64, (leBytes64 v).length = 8 :=
    AtomSep.Pure.leBytes64_length
  dsimp only [stackArgsOwn, VDec.Lift.stackArgsOwnAux]
  unfold ptsToU64
  simp only [List.append_assoc, AtomSep.sepConj_emp, BitVec.add_zero]
  rw [ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem wr_u32_pair_of_pack (p : BitVec 64) (a b : BitVec 32) :
    ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  unfold ptsToU64 ptsToU32
  have hbytes : leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      leBytes32 a ++ leBytes32 b := by
    apply List.ext_getElem
    · simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
    · intro i hi1 _
      have hi8 : i < 8 := by simpa [AtomSep.Pure.leBytes64_length] using hi1
      interval_cases i <;> simp [leBytes64, leBytes32] <;>
        (ext j hj; interval_cases j <;> simp)
  rw [hbytes, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
    AtomSep.Pure.leBytes32_length]

private theorem wr_versionByte_eq (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| ((ver.zeroExtend 32) <<< 4)) =
      versionByte ver := by
  revert ver; decide

private theorem wr_ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    rw [List.take_of_length_le (by simp [h32])]
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h32]), List.length_take_of_le (by omega), h1, h2]

private theorem wr_ptsToU64_of_len8 (p : BitVec 64) (bs : List (BitVec 8))
    (h8 : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem wr_bv64_sub_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, h1, h2, h3,
    show (2 ^ 64 - b + a) % 2 ^ 64 = (2 ^ 64 + (a - b)) % 2 ^ 64 by
      congr 1; omega,
    Nat.add_mod_left, h3]

private theorem wr_append_bytes_check (cap len n : Nat) (hcap : cap < 2 ^ 63)
    (hle : len + n ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)).c &&
      !(BitVec.ofNat 64 n ==
        BitVec.ofNat 64 cap - BitVec.ofNat 64 len)) = false := by
  rw [wr_bv64_sub_ofNat cap len hcap (by omega), VDec.IR.subPState_c_eq_decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases heq : n = cap - len
  · simp [heq]
  · simp [show ¬(cap - len ≤ n) by omega]

private theorem wr_sub_ne_zero (cap len : Nat) (hcap : cap < 2 ^ 63)
    (hlt : len < cap) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem wr_sub_ge8_check (cap len : Nat) (hcap : cap < 2 ^ 63)
    (hle : len + 8 ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 cap - BitVec.ofNat 64 len) 7#64).c &&
      !(BitVec.ofNat 64 cap - BitVec.ofNat 64 len == 7#64)) = true := by
  rw [wr_bv64_sub_ofNat cap len hcap (by omega), VDec.IR.subPState_c_eq_decide,
    show (7#64 : BitVec 64).toNat = 7 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hne : (BitVec.ofNat 64 (cap - len) == 7#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (7#64 : BitVec 64).toNat = 7 from rfl] at ht
    omega
  simp [hne, show 7 ≤ cap - len by omega]

private theorem wr_add_one_z_false (n : Nat) (h : n < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z = false := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true,
    ↓reduceIte, beq_eq_false_iff_ne]
  intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 65)] at ht
  omega

private theorem wr_ofNat_ne_zero (n : Nat) (h : n < 2 ^ 63) (hnz : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

/-! ## 2. Callee Environment -/

private def wrCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl wrongReceiverNewMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    fun _ => False,
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dq pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    fun _ => False,
    fun s => ∃ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      s = abiCallSpec 7 1
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa),
    fun s => ∃ ptr dq hdr,
      s = abiCallSpec 1 1 (wireSignalMessageEncodedLenSpec ptr dq hdr)
  ]

private theorem wrCallees_hasCall_shim {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (F : ShaCompress) (m : MallocngIface onExit pl) :
    (wrCallees F m).hasCall 3 (abiCallSpec 0 0 rustNoAllocShimSpec) := rfl

private theorem wr_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hnoVen : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hpkSer : ∀ pkPtr dq pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dq pk pa sa))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hencVar : ∀ val vecPtr bufPtr cap bs,
      AbiCallOk onExit
        (pl.atomAddr
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hmacOk : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId)
        ctx
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    VDec.Lift.CalleeAbiEnvTail onExit wrongReceiverNewAtom pl ctx
      (smNewStackNeed m - 384) (384 + (smNewStackNeed m - 384))
      wrongReceiverNewMachCFG.symSigs (wrCallees F m)
      wrongReceiverNewMachCFG.sretSyms := by
  have hleTail : smNewStackNeed m - 384 ≤ 384 + (smNewStackNeed m - 384) := by
    omega
  have halloc_stk : m.mallocStackNeed ≤ smNewStackNeed m - 384 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hfree_stk : m.freeStackNeed ≤ smNewStackNeed m - 384 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hmac_stk :
      496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤
      smNewStackNeed m - 384 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hpk_stk : 64 + m.mallocStackNeed ≤ smNewStackNeed m - 384 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have h64_stk : 64 ≤ smNewStackNeed m - 384 := by unfold smNewStackNeed; omega
  refine calleeAbiEnvTail_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, halloc_stk, halloc pa sa⟩).toTail
            hleTail
  | 1 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, size, pa, sa, hs⟩ =>
        ⟨freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, hfree_stk,
          hdealloc ptr size pa sa⟩).toTail hleTail
  | 2 => cases h; exact calleeEntryOkTail_data
  | 3 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; omega, hshim⟩).toTail hleTail
  | 4 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pkPtr, dq, pk, pa, sa, hs⟩ =>
        ⟨publicKeySerializeSpec m pkPtr dq pk pa sa, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [publicKeySerializeSpec]; omega,
          hpkSer pkPtr dq pk pa sa⟩).toTail hleTail
  | 5 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨dq, srcBs, hs⟩ =>
        ⟨memcpyUninitSpec dq srcBs, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [memcpyUninitSpec]; omega, hmemcpy dq srcBs⟩).toTail hleTail
  | 6 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
        ⟨prostEncodeVarintCapSpec val vecPtr bufPtr cap bs, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [prostEncodeVarintCapSpec]; omega,
          hencVar val vecPtr bufPtr cap bs⟩).toTail hleTail
  | 7 => cases h; exact calleeEntryOkTail_data
  | 8 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨sretPtr, sIkPtr, rIkPtr, mkPtr, msgPtr, dqS, dqR, dqK, dqM,
          sIk, rIk, mk, msg, pa, sa, hs⟩ =>
        ⟨computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, hmac_stk,
          hmacOk sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
            msg pa sa⟩).toTail hleTail
  | 9 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, dq, hdr, hs⟩ =>
        ⟨wireSignalMessageEncodedLenSpec ptr dq hdr, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [wireSignalMessageEncodedLenSpec]; omega,
          hencLen ptr dq hdr⟩).toTail hleTail

private theorem wr_dealloc_pre (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (size pa sa freeStk : Nat) :
    (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr size pa sa
      freeStk)).pre [.i64 ptr, .i64 (BitVec.ofNat 64 size), .i64 1#64] =
      (⌜ptr = ptr ∧ ptr ≠ 0#64⌝ ∗
        ptsToUninit ptr size ∗ block ptr size ∗ heap pa sa) := rfl

private theorem wr_dealloc_post (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (size pa sa freeStk : Nat) :
    (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr size pa sa
      freeStk)).post [.i64 ptr, .i64 (BitVec.ofNat 64 size), .i64 1#64] [] =
      heap pa sa := rfl

/-! ## 3. Main `WrongReceiverUks` `SignalMessage::new` Theorem (`0-sorry`) -/

private theorem wr_encVar33_len : (encodeVarint 33#64).length = 1 := by decide

private theorem wr_pkSer_len (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

private lemma wr_optSlot_uninit (p : BitVec 64) (s : Option WireVecSlot) :
    OptWireVecSlotAt p .full s ⊢ |==> ptsToUninit p 24 := by
  cases s with
  | none =>
    dsimp only [OptWireVecSlotAt]
    refine AtomSep.sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
    have h2 := ptsTo_uninit_of_full (p + 8#64) t
    rw [AtomSep.Pure.leBytes64_length] at h1
    rw [ht] at h2
    have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢
        ptsToUninit p 24 :=
      Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16)
        (by decide)).symm
    exact Entails.trans (AtomSep.sepConj_mono h1 h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))
  | some v =>
    dsimp only [OptWireVecSlotAt]
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 (BitVec.ofNat 64 v.cap))
    have h2 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v.bufPtr)
    have h3 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 (BitVec.ofNat 64 v.len))
    rw [AtomSep.Pure.leBytes64_length] at h1 h2 h3
    have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢
        ptsToUninit (p + 8#64) 16 := by
      have := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8)
        (by decide)).symm
      rw [BitVec.add_assoc] at this
      exact Entails.of_eq this
    have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢
        ptsToUninit p 24 :=
      Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16)
        (by decide)).symm
    have h23 : (ptsToU64 (p + 8#64) .full v.bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.len)) ⊢
        |==> ptsToUninit (p + 8#64) 16 :=
      Entails.trans (AtomSep.sepConj_mono h2 h3)
        (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm1))
    exact Entails.trans (AtomSep.sepConj_mono h1 h23)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm2))

private lemma wr_optU32_uninit (p : BitVec 64) (v : BitVec 32) :
    OptU32WordAt p .full (some v) ⊢ |==> ptsToUninit p 8 := by
  dsimp only [OptU32WordAt]
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := ptsTo_uninit_of_full p (leBytes32 1#32)
  have h2 := ptsTo_uninit_of_full (p + 4#64) (leBytes32 v)
  rw [AtomSep.Pure.leBytes32_length] at h1 h2
  have hm : (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) ⊢ ptsToUninit p 8 :=
    Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm
  exact Entails.trans (AtomSep.sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))

private lemma wr_protoWire_uninit (p : BitVec 64)
    (hdr : ProtoWireSignalMessageHdr) (c pc : BitVec 32)
    (hc : hdr.counter = some c) (hpc : hdr.previousCounter = some pc) :
    ProtoWireSignalMessageAt p .full hdr ⊢ |==> ptsToUninit p 112 := by
  unfold ProtoWireSignalMessageAt
  rw [hc, hpc]
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := wr_optSlot_uninit p hdr.ratchetKey
  have h2 := wr_optSlot_uninit (p + 0x18#64) hdr.ciphertext
  have h3 := wr_optSlot_uninit (p + 0x30#64) hdr.pqRatchet
  have h4 := wr_optSlot_uninit (p + 0x48#64) hdr.addresses
  have h5 := wr_optU32_uninit (p + 0x60#64) c
  have h6 := wr_optU32_uninit (p + 0x68#64) pc
  have hm : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToUninit (p + 0x30#64) 24 ∗ ptsToUninit (p + 0x48#64) 24 ∗
      ptsToUninit (p + 0x60#64) 8 ∗ ptsToUninit (p + 0x68#64) 8) ⊢
      ptsToUninit p 112 := by
    have ha1 := (ptsToUninit_add (addr := p + 0x60#64) (m := 8) (n := 8)
      (by decide)).symm
    have ha2 := (ptsToUninit_add (addr := p + 0x48#64) (m := 24) (n := 16)
      (by decide)).symm
    have ha3 := (ptsToUninit_add (addr := p + 0x30#64) (m := 24) (n := 40)
      (by decide)).symm
    have ha4 := (ptsToUninit_add (addr := p + 0x18#64) (m := 24) (n := 64)
      (by decide)).symm
    have ha5 := (ptsToUninit_add (addr := p) (m := 24) (n := 88)
      (by decide)).symm
    rw [show p + 0x60#64 + BitVec.ofNat 64 8 = p + 0x68#64 by bv_omega] at ha1
    rw [show p + 0x48#64 + BitVec.ofNat 64 24 = p + 0x60#64 by bv_omega] at ha2
    rw [show p + 0x30#64 + BitVec.ofNat 64 24 = p + 0x48#64 by bv_omega] at ha3
    rw [show p + 0x18#64 + BitVec.ofNat 64 24 = p + 0x30#64 by bv_omega] at ha4
    rw [show p + BitVec.ofNat 64 24 = p + 0x18#64 by bv_omega] at ha5
    rw [ha1, ha2, ha3, ha4, ha5]
    exact Entails.rfl
  have bupd_pair : ∀ {A B C D : SepProp}, (A ⊢ |==> C) → (B ⊢ |==> D) →
      (A ∗ B ⊢ |==> (C ∗ D)) := fun hA hB =>
    Entails.trans (AtomSep.sepConj_mono hA hB) (AtomSep.bupd_sepConj _ _)
  exact Entails.trans (bupd_pair h1 (bupd_pair h2 (bupd_pair h3
    (bupd_pair h4 (bupd_pair h5 h6))))) (AtomSep.bupd_mono hm)

attribute [local irreducible]
  wrongReceiverSmNew serializeContent protoSignalCodec signalMessageNewPhysNeed
  PublicKey.serialize versionByte encodeVarint
  computeMac keyToBytes32 encodeBytesField encodeUint32Field

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem wrong_receiver_signal_message_new_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcode : ctx ⊢ CodeAtomLoaded wrongReceiverNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hpkSer : ∀ pkPtr dq pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dq pk pa sa))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hencVar : ∀ val vecPtr bufPtr cap bs,
      AbiCallOk onExit
        (pl.atomAddr
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hmacOk : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId)
        ctx
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    AbiCallOk onExit (pl.atomAddr wrongReceiverNewAtom.id) ctx
      (signalMessageNewCallSpecOf (wrongReceiverSmNew F) m.Heap m.Block
        macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
        localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  let mcs := smNewStackNeed m - 384
  let abiSpec := signalMessageNewCallSpecOf (wrongReceiverSmNew F) m.Heap
    m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
    ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
    localIk remoteIk physAvail slotsAvail
    (signalMessageNewPhysNeed ct.length pqMsg.length)
    smNewSlotsNeed (smNewStackNeed m)
  let stackVals : List (BitVec 64) :=
    [ctPtr, BitVec.ofNat 64 ct.length, localIkPtr, remoteIkPtr, pqMsgPtr,
      BitVec.ofNat 64 pqMsg.length]
  let smPair := wrongReceiverSmNew F ver macKey serializedAddrs srk counter
    prevCounter ct localIk remoteIk pqMsg
  let hintsMcs := { wrongReceiverNewHints with layout := {
    wrongReceiverNewHints.layout with maxCalleeStack := mcs } }
  let irSpec : IRCallSpec :=
    { pre := fun args =>
        ∃ₛ w6 w7 : BitVec 64,
          ⌜args = [.i64 sretPtr, .i64 (ver.zeroExtend 64), .i64 macKeyPtr,
                   .i64 32#64, .i64 localAddrOptPtr, .i64 remoteAddrPtr,
                   .i64 srkPtr, .i64 w6, .i64 w7, .i64 ctPtr,
                   .i64 (BitVec.ofNat 64 ct.length), .i64 localIkPtr,
                   .i64 remoteIkPtr, .i64 pqMsgPtr,
                   .i64 (BitVec.ofNat 64 pqMsg.length)] ∧
            w6.truncate 32 = counter ∧ w7.truncate 32 = prevCounter ∧
            macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧ ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
            pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
            ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
            signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail ∧
            smNewSlotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          addrOwn ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          m.Heap physAvail slotsAvail
      post := fun _ rv =>
        ⌜rv = []⌝ ∗
        ∃ₛ pa' sa' : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
            slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          addrOwn ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          m.Heap pa' sa' }
  have hentryBin : hintsMcs.blockIns[wrongReceiverNewMachCFG.entry]? =
      some (wrongReceiverNewHints.blockIns[0]'(by decide)) := rfl
  have hbridge : VDec.Lift.FnAbiBridgeStack hintsMcs
      (wrongReceiverNewHints.blockIns[0]'(by decide)) irSpec abiSpec := by
    refine fnAbiBridgeStack_of_fixed (retCount := 0) .full stackVals rfl
      (by simp only [stackVals, List.length_cons, List.length_nil]; decide) rfl
      (by dsimp only [abiSpec, signalMessageNewCallSpecOf, mcs, hintsMcs,
            wrongReceiverNewHints]; unfold smNewStackNeed; omega)
      (fun rb0 => ?_) (fun rb0 rb' _ => ?_)
    · dsimp only [abiSpec, signalMessageNewCallSpecOf, irSpec, stackVals,
        VDec.Lift.readEntryLocValsStack, wrongReceiverNewHints]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6,
          hx7, hx8, _hsp48, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax,
          hphys, hslots⟩ => ?_
      refine Entails.trans (by rw [wr_stackArgs6_eq]; sep_perm)
        (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x6)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x7)
      refine pure_sepConj_intro_left ⟨?_, hx6, hx7, hmacNw, hctNw, hpqNw,
        hsretAl, hsret120, hlenMax, hphys, hslots⟩ (by sep_perm)
      change ([Val.i64 rb0.x8, Val.i64 rb0.x0, Val.i64 rb0.x1, Val.i64 rb0.x2,
        Val.i64 rb0.x3, Val.i64 rb0.x4, Val.i64 rb0.x5, Val.i64 rb0.x6,
        Val.i64 rb0.x7, Val.i64 ctPtr, Val.i64 (BitVec.ofNat 64 ct.length),
        Val.i64 localIkPtr, Val.i64 remoteIkPtr, Val.i64 pqMsgPtr,
        Val.i64 (BitVec.ofNat 64 pqMsg.length)] : List Val) = _
      simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx8]
    · dsimp only [abiSpec, signalMessageNewCallSpecOf, irSpec, stackVals,
        VDec.Lift.readCallRetVals]
      rw [← wr_stackArgs6_eq]
      refine Entails.trans (sepConj_mono_right _
        (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
      rw [AtomSep.sepExists_sepConj_right]
      refine AtomSep.sepExists_mono fun pa' => ?_
      rw [AtomSep.sepExists_sepConj_right]
      refine AtomSep.sepExists_mono fun sa' => ?_
      sep_cancel
  have hdec' := checkFnDecompiled_withMaxCalleeStack mcs
    wrongReceiverNew_decompiled
  have ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec'
  have hdecGot : VDec.Lift.checkFnDecompiledGotAt wrongReceiverNewAtom
      { wrongReceiverNewMachCFG with entryOff := 0 } hintsMcs
      wrongReceiverNewIR .sysv = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩
  have hnoGot : ({ wrongReceiverNewMachCFG with entryOff := 0 } :
      VDec.Lift.FnMachCFG).hasGotRelocs = false :=
    checkFnMachAtom_noGot hmach
  let abInv : (VDec.IR.AllocaId → BitVec 64) → Prop :=
    fun ab => (ab 0).toNat % 8 = 4 ∧ (ab 0).toNat + 252 ≤ Arm64.USER_VA_LIMIT
  have hinv : ∀ (rb0 : MachineRegs),
      hintsMcs.layout.checkValid = true →
      hintsMcs.layout.frameSize + hintsMcs.layout.maxCalleeStack ≤
        rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hintsMcs.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hintsMcs.layout rb0.sp i).toNat + sz ≤
          Arm64.USER_VA_LIMIT) →
      abInv (allocaBaseOf hintsMcs.layout rb0.sp) := by
    intro rb0 _ hcap hsp16 hva
    have hbd := hva 0 252 rfl
    have hbase : allocaBaseOf hintsMcs.layout rb0.sp 0 =
        (rb0.sp - 384#64) + 36#64 := rfl
    have hcap' : 384 ≤ rb0.sp.toNat := by
      dsimp only [hintsMcs, wrongReceiverNewHints] at hcap; omega
    refine ⟨?_, hbd⟩
    rw [hbase]
    have h1 : (rb0.sp - 384#64).toNat = rb0.sp.toNat - 384 := by bv_omega
    have h2 : ((rb0.sp - 384#64) + 36#64).toNat = rb0.sp.toNat - 384 + 36 := by
      have : (rb0.sp - 384#64).toNat + 36 < 2 ^ 64 := by
        have := rb0.sp.isLt; omega
      bv_omega
    omega
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp_align
  rw [hbridge.stackEq]
  rw [show pl.atomAddr wrongReceiverNewAtom.id =
    pl.atomAddr wrongReceiverNewAtom.id +
      BitVec.ofNat 64 ({ wrongReceiverNewMachCFG with entryOff := 0 }).entryOff
    by simp]
  refine liftFnAtom_reaches_core_stack_sp abInv (fun _ _ _ _ _ => False)
    wrongReceiverNewAtom { wrongReceiverNewMachCFG with entryOff := 0 } hintsMcs
    wrongReceiverNewIR (wrCallees F m) (fun _ => irSpec) abiSpec
    (wrongReceiverNewHints.blockIns[0]'(by decide)) rb0
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
        AtomSep.regsOwn rb' ∗
        AtomSep.StackBelow rb0.sp (hintsMcs.layout.frameSize + hintsMcs.layout.maxCalleeStack) ∗
        abiSpec.post rb0 rb')
    hcode (gotSlotsOk_of_noGot hnoGot) hdecGot
    (allBlockIn64_withMaxCalleeStack mcs wrongReceiverNew_all64)
    hentryBin hsp_align
    ((wr_callees_ok F m hnoVen halloc hdealloc hshim hpkSer hmemcpy hencVar
      hmacOk hencLen).toSp
      (rb0.sp - BitVec.ofNat 64 hintsMcs.layout.frameSize) rb0.sp)
    hbridge.toSp (hinv rb0) ?_ (AtomSep.bupd_intro _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
  refine VDec.IR.IRFnOkWith.toExit ?_
  intro ab args hab
  dsimp only [irSpec, abInv] at hab ⊢
  obtain ⟨habMod4, habVa⟩ := hab
  have hab0_bd : (ab 0).toNat + 252 ≤ 2 ^ 64 := by
    dsimp [Arm64.USER_VA_LIMIT] at habVa; omega
  rw [show VDec.IR.allocasUninit ab wrongReceiverNewIR.allocas 0 =
    ptsToUninit (ab 0) 252 ∗ emp from rfl]
  ir_exists w6; ir_exists w7
  ir_pure_left ⟨hargs, hw6, hw7, hmacNw, hctNw, hpqNw, hsretAl, hsret120,
    hlenMax, hphys, hslots⟩
  subst hargs
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hctMax : ct.length ≤ MAX_MALLOC_REQ := by omega
  have hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ := by omega
  let tailGoal : List Val → SepProp := fun rv =>
    ⌜rv = []⌝ ∗ ∃ₛ pa' sa' : Nat,
      ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
        slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
      SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa' sa'
  -- B0: save args on stack, serialize senderRatchetKey, branch on ct.length == 0
  ir_alloca_split (ab 0), [4, 8, 8, 8, 8, 16, 8, 112, 24, 48, 8]
  ir_blk wrongReceiverNew_ir_0
  have hbud0 := wr_budgets_ok ct.length pqMsg.length (ct.length + pqMsg.length +
    144) physAvail slotsAvail (by omega) hphys hslots
  ir_call (publicKeySerializeSpec m srkPtr dqSrk srk physAvail slotsAvail)
    with rkPtr rkLen
  swap; · exact ⟨rfl, hbud0.1, hbud0.2.1⟩
  ir_sep_rw [show BoxSliceRegsOwn m.Block rkPtr rkLen srk.serialize =
    (⌜srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
      rkPtr.toNat + srk.serialize.length ≤ 2 ^ 64 ∧
      rkLen = BitVec.ofNat 64 srk.serialize.length⌝ ∗
    (if srk.serialize.length = 0 then emp else
      ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr srk.serialize.length))
    from rfl]
  ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
  have h33 : srk.serialize.length = 33 := wr_pkSer_len srk
  rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  ir_steps
  -- B0 → B1: ct.length ≠ 0
  ir_branch hct0
  · exfalso; rw [wr_ofNat_ne_zero ct.length (by omega) hctNz] at hct0
    cases hct0
  · -- B1: alloc ctTmpPtr
    have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_blk wrongReceiverNew_ir_1
    ir_call (wrCallees_hasCall_shim F m)
    ir_steps
    ir_call (rdlAllocSpec m.Heap m.Block (physAvail - mallocPhysCost 33)
      (slotsAvail - mallocSlotsCost 33) m.mallocStackNeed) with ctTmpPtr
    swap
    · exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
        by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
        by rw [hct_toNat]; exact hbud0.2.2.1,
        by rw [hct_toNat]; exact hbud0.2.2.2.1⟩
    simp only [hct_toNat]
    ir_pure_left ⟨hctTmpNe, _, _, hctTmpBd⟩
    ir_steps
    ir_branch hctNull
    · exfalso; exact hctTmpNe (by simpa using hctNull)
    · -- B2: memcpy ctTmpPtr ← ctPtr, branch on pqMsg.length == 0
      ir_blk wrongReceiverNew_ir_2
      ir_sep_rw [show ptsToUninit ctTmpPtr ct.length =
          ptsToUninit ctTmpPtr (BitVec.ofNat 64 ct.length).toNat by
        rw [hct_toNat]]
      ir_call (memcpyUninitSpec dqCt ct) with _mcCt
      ir_pure_left _
      ir_steps
      ir_branch hpq0
      · exfalso; rw [wr_ofNat_ne_zero pqMsg.length (by omega) hpqNz] at hpq0
        cases hpq0
      · -- B3: alloc pqTmpPtr
        ir_blk wrongReceiverNew_ir_3
        ir_call (wrCallees_hasCall_shim F m)
        ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block
          (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length)
          (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length)
          m.mallocStackNeed) with pqTmpPtr
        swap
        · exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact hpqMax,
            by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
            by rw [hpq_toNat]; exact hbud0.2.2.2.2.1,
            by rw [hpq_toNat]; exact hbud0.2.2.2.2.2.1⟩
        simp only [hpq_toNat]
        ir_pure_left ⟨hpqTmpNe, _, _, hpqTmpBd⟩
        ir_steps
        ir_branch hpqNull
        · exfalso; exact hpqTmpNe (by simpa using hpqNull)
        · -- B4: memcpy pqTmpPtr ← pqMsgPtr, jump to B7
          ir_blk wrongReceiverNew_ir_4
          ir_sep_rw [show ptsToUninit pqTmpPtr pqMsg.length =
              ptsToUninit pqTmpPtr (BitVec.ofNat 64 pqMsg.length).toNat by
            rw [hpq_toNat]]
          ir_call (memcpyUninitSpec dqPq pqMsg) with _mcPq
          ir_pure_left _
          ir_steps
          -- B7: build ProtoWireSignalMessageAt at ab 0 + 60, call encoded_len
          let hdr : ProtoWireSignalMessageHdr :=
            { ratchetKey := some ⟨33, rkPtr, 33⟩
              ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
              pqRatchet := some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
              addresses := none
              counter := some counter
              previousCounter := some prevCounter }
          have hwire_le : protoWireSignalMessageEncodedLen hdr ≤
              ct.length + pqMsg.length + 135 :=
            wr_wireLen_le hdr ct.length pqMsg.length rkPtr ctTmpPtr pqTmpPtr
              rfl rfl rfl rfl rfl rfl
          set wireLen := protoWireSignalMessageEncodedLen hdr
          set cap := wireLen + 9
          have hcap_le : cap ≤ ct.length + pqMsg.length + 144 := by omega
          have hcap63 : cap < 2 ^ 63 := by omega
          have hbud := wr_budgets_ok ct.length pqMsg.length cap physAvail
            slotsAvail (by omega) hphys hslots
          have hcontent_len :
              (serializeContent protoSignalCodec ver srk counter prevCounter ct
                pqMsg none).length = 1 + wireLen :=
            wr_content_len_eq ver srk counter prevCounter ct pqMsg hpqNz rkPtr
              ctTmpPtr pqTmpPtr
          have hvc_split :
              ptsToU64 (ab 0 + 52#64) .full
                ((((ver.zeroExtend 64).truncate 32).zeroExtend 64) |||
                  ((w6.truncate 32).zeroExtend 64 <<< 32)) =
              (ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
                ptsToU32 (ab 0 + 56#64) .full counter) := by
            rw [wr_u32_pair_of_pack, hw6, show (ab 0 + 52#64) + 4#64 =
              ab 0 + 56#64 by bv_omega,
              show (ver.zeroExtend 64).truncate 32 = ver.zeroExtend 32 by
                bv_omega]
          ir_sep_rw [hvc_split]
          ir_alloca_split (ab 0 + 60#64), [16, 16, 16, 16, 16, 16, 8, 8]
          ir_materialize_uninit (ab 0 + 140#64), addrTail16, haddrTail16
          ir_blk wrongReceiverNew_ir_7
          rw [hw7]
          have hhdr_at :
              (ptsToU64 (ab 0 + 60#64) .full 33#64 ∗
                ptsToU64 (ab 0 + 60#64 + 8#64) .full rkPtr ∗
                ptsToU64 (ab 0 + 60#64 + 16#64) .full 33#64 ∗
                ptsToU64 (ab 0 + 60#64 + 16#64 + 8#64) .full
                  (BitVec.ofNat 64 ct.length) ∗
                ptsToU64 (ab 0 + 60#64 + 32#64) .full ctTmpPtr ∗
                ptsToU64 (ab 0 + 60#64 + 32#64 + 8#64) .full
                  (BitVec.ofNat 64 ct.length) ∗
                ptsToU64 (ab 0 + 60#64 + 48#64) .full
                  (BitVec.ofNat 64 pqMsg.length) ∗
                ptsToU64 (ab 0 + 60#64 + 48#64 + 8#64) .full pqTmpPtr ∗
                ptsToU64 (ab 0 + 60#64 + 64#64) .full
                  (BitVec.ofNat 64 pqMsg.length) ∗
                ptsToU64 (ab 0 + 60#64 + 64#64 + 8#64) .full
                  18446744073709551615#64 ∗
                ptsTo (ab 0 + 60#64 + 80#64) .full addrTail16 ∗
                ptsToU64 (ab 0 + 60#64 + 96#64) .full
                  (BitVec.zeroExtend 64 1#32 |||
                    (counter.zeroExtend 64 <<< 32)) ∗
                ptsToU64 (ab 0 + 60#64 + 104#64) .full
                  (BitVec.zeroExtend 64 1#32 |||
                    ((BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)).zeroExtend 64 <<< 32))) ⊢
              ProtoWireSignalMessageAt (ab 0 + 60#64) .full hdr := by
            unfold ProtoWireSignalMessageAt
            refine pure_sepConj_intro_left (by bv_omega) ?_
            have h1 : (ptsToU64 (ab 0 + 60#64) .full 33#64 ∗
                ptsToU64 (ab 0 + 60#64 + 8#64) .full rkPtr ∗
                ptsToU64 (ab 0 + 60#64 + 16#64) .full 33#64) ⊢
                OptWireVecSlotAt (ab 0 + 60#64) .full hdr.ratchetKey := by
              dsimp only [hdr, OptWireVecSlotAt]
              exact pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide⟩
                Entails.rfl
            have h2 : (ptsToU64 (ab 0 + 60#64 + 16#64 + 8#64) .full
                  (BitVec.ofNat 64 ct.length) ∗
                ptsToU64 (ab 0 + 60#64 + 32#64) .full ctTmpPtr ∗
                ptsToU64 (ab 0 + 60#64 + 32#64 + 8#64) .full
                  (BitVec.ofNat 64 ct.length)) ⊢
                OptWireVecSlotAt (ab 0 + 60#64 + 0x18#64) .full
                  hdr.ciphertext := by
              dsimp only [hdr, OptWireVecSlotAt]
              rw [show ab 0 + 60#64 + 0x18#64 = ab 0 + 60#64 + 16#64 + 8#64 by bv_omega,
                show ab 0 + 60#64 + 16#64 + 8#64 + 8#64 = ab 0 + 60#64 + 32#64 by bv_omega,
                show ab 0 + 60#64 + 16#64 + 8#64 + 16#64 = ab 0 + 60#64 + 32#64 + 8#64 by bv_omega]
              exact pure_sepConj_intro_left ⟨by bv_omega, by omega, by omega⟩
                Entails.rfl
            have h3 : (ptsToU64 (ab 0 + 60#64 + 48#64) .full
                  (BitVec.ofNat 64 pqMsg.length) ∗
                ptsToU64 (ab 0 + 60#64 + 48#64 + 8#64) .full pqTmpPtr ∗
                ptsToU64 (ab 0 + 60#64 + 64#64) .full
                  (BitVec.ofNat 64 pqMsg.length)) ⊢
                OptWireVecSlotAt (ab 0 + 60#64 + 0x30#64) .full
                  hdr.pqRatchet := by
              dsimp only [hdr, OptWireVecSlotAt]
              rw [show ab 0 + 60#64 + 0x30#64 = ab 0 + 60#64 + 48#64 by bv_omega,
                show ab 0 + 60#64 + 48#64 + 16#64 = ab 0 + 60#64 + 64#64 by bv_omega]
              exact pure_sepConj_intro_left ⟨by bv_omega, by omega, by omega⟩
                Entails.rfl
            have h4 : (ptsToU64 (ab 0 + 60#64 + 64#64 + 8#64) .full
                  18446744073709551615#64 ∗
                ptsTo (ab 0 + 60#64 + 80#64) .full addrTail16) ⊢
                OptWireVecSlotAt (ab 0 + 60#64 + 0x48#64) .full
                  hdr.addresses := by
              dsimp only [hdr, OptWireVecSlotAt]
              rw [show ab 0 + 60#64 + 0x48#64 = ab 0 + 60#64 + 64#64 + 8#64 by bv_omega,
                show ab 0 + 60#64 + 64#64 + 8#64 + 8#64 = ab 0 + 60#64 + 80#64 by bv_omega,
                show vecNoneNicheWord = 18446744073709551615#64 from rfl]
              refine Entails.trans ?_ (sepExists_intro _ addrTail16)
              exact pure_sepConj_intro_left ⟨by bv_omega, haddrTail16⟩
                Entails.rfl
            have h5 : ptsToU64 (ab 0 + 60#64 + 96#64) .full
                (BitVec.zeroExtend 64 1#32 ||| (counter.zeroExtend 64 <<< 32)) ⊢
                OptU32WordAt (ab 0 + 60#64 + 0x60#64) .full hdr.counter := by
              dsimp only [hdr, OptU32WordAt]
              rw [show ab 0 + 60#64 + 0x60#64 = ab 0 + 60#64 + 96#64 by bv_omega,
                wr_u32_pair_of_pack]
              exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
            have h6 : ptsToU64 (ab 0 + 60#64 + 104#64) .full
                (BitVec.zeroExtend 64 1#32 |||
                  ((BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter)).zeroExtend 64 <<< 32)) ⊢
                OptU32WordAt (ab 0 + 60#64 + 0x68#64) .full
                  hdr.previousCounter := by
              dsimp only [hdr, OptU32WordAt]
              rw [show ab 0 + 60#64 + 0x68#64 = ab 0 + 60#64 + 104#64 by bv_omega,
                show BitVec.truncate 32 (BitVec.zeroExtend 64 prevCounter) =
                  prevCounter by bv_omega,
                wr_u32_pair_of_pack]
              exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
            sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
          ir_sep_apply hhdr_at
          ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 60#64) .full hdr)
            with encLen1
          swap; · exact ⟨rfl, by omega⟩
          ir_pure_left henc1
          subst henc1
          ir_steps
          have hcs1 : (AtomSep.addPState (BitVec.ofNat 64 wireLen) 1#64).c =
              false := by
            rw [AtomSep.addPState_c, BitVec.toNat_ofNat,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_false (by omega)
          ir_branch hov1
          · exfalso; rw [hcs1] at hov1; cases hov1
          · -- B8: cap = wireLen + 9
            ir_blk wrongReceiverNew_ir_8
            have hcc2 : (AtomSep.subPState
                (BitVec.ofNat 64 wireLen + 9#64)
                (BitVec.ofNat 64 wireLen + 1#64)).c = true := by
              rw [VDec.IR.subPState_c_eq_decide]
              have h1 : (BitVec.ofNat 64 wireLen + 1#64).toNat = wireLen + 1 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have h9 : (BitVec.ofNat 64 wireLen + 9#64).toNat = wireLen + 9 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (9#64 : BitVec 64).toNat = 9 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h1, h9]; simp
            ir_branch hov2
            · exfalso; dsimp only [wireLen] at hcc2; rw [hcc2] at hov2; cases hov2
            · -- B9: check cap < 2^63
              ir_blk wrongReceiverNew_ir_9
              have hcap_eq : BitVec.ofNat 64 wireLen + 9#64 =
                  BitVec.ofNat 64 cap := by
                dsimp only [cap]
                rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl,
                  ← BitVec.ofNat_add]
              rw [hcap_eq]
              have hbit63 : (BitVec.ofNat 64 cap).getLsbD 63 = false := by
                rw [BitVec.getLsbD_eq_getElem (by decide),
                  BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)]
                exact Nat.testBit_lt_two_pow hcap63
              ir_branch hneg
              swap
              · exfalso; rw [hbit63] at hneg; simp at hneg
              · -- B12: store prevCounter, pqCapWord; alloc serPtr(cap)
                have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                ir_blk wrongReceiverNew_ir_12
                ir_call (wrCallees_hasCall_shim F m)
                ir_steps
                ir_call (rdlAllocSpec m.Heap m.Block
                  (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length -
                    mallocPhysCost pqMsg.length)
                  (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length -
                    mallocSlotsCost pqMsg.length)
                  m.mallocStackNeed) with serPtr
                swap
                · exact ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
                    by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
                    by rw [hcap_toNat]; exact hbud.2.2.2.2.2.2.1,
                    by rw [hcap_toNat]; exact hbud.2.2.2.2.2.2.2.1⟩
                simp only [hcap_toNat]
                ir_pure_left ⟨hserNe, _, _, hserBd⟩
                ir_steps
                ir_branch hserNull
                · exfalso; exact hserNe (by simpa using hserNull)
                · -- B13: init VecU8CapOwn at ab 0 + 172, write versionByte, encoded_len
                  ir_alloca_split (ab 0 + 172#64), [16, 8]
                  have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1)
                    (n := cap - 1) (by omega)
                  rw [show 1 + (cap - 1) = cap by omega] at hser_sp1
                  ir_sep_rw [hser_sp1]
                  ir_blk wrongReceiverNew_ir_13
                  ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 60#64) .full
                    hdr) with encLen2
                  swap; · exact ⟨rfl, by omega⟩
                  ir_pure_left henc2; subst henc2
                  ir_steps
                  have hhi13 :
                      ((AtomSep.subPState (BitVec.ofNat 64 wireLen)
                        0x7ffffffffffffffe#64).c &&
                        !(BitVec.ofNat 64 wireLen ==
                          0x7ffffffffffffffe#64)) = false := by
                    have hc13 : (AtomSep.subPState (BitVec.ofNat 64 wireLen)
                        0x7ffffffffffffffe#64).c = false := by
                      rw [VDec.IR.subPState_c_eq_decide]
                      exact decide_eq_false (by
                        simp only [BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : wireLen < 2 ^ 64)]
                        omega)
                    rw [hc13]; rfl
                  ir_branch hmax13
                  · exfalso; rw [hhi13] at hmax13; cases hmax13
                  · -- Pack VecU8CapOwn at ab 0 + 172 with [versionByte ver]
                    have hv0 :
                        (ptsToU64 (ab 0 + 172#64) .full (BitVec.ofNat 64 cap) ∗
                          ptsToU64 (ab 0 + 172#64 + 8#64) .full serPtr ∗
                          ptsToU64 (ab 0 + 172#64 + 16#64) .full 1#64 ∗
                          ptsToU8 serPtr .full
                            (BitVec.truncate 8 (4#32 |||
                              ((ver.zeroExtend 32) <<< 4))) ∗
                          ptsToUninit (serPtr + 1#64) (cap - 1)) ⊢
                        VecU8CapOwn (ab 0 + 172#64) serPtr cap
                          [versionByte ver] := by
                      rw [wr_versionByte_eq]
                      unfold VecU8CapOwn ptsToU8
                      exact pure_sepConj_intro_left
                        ⟨by bv_omega, by simp; omega, by omega, hcap63, hserNe,
                          hserBd⟩
                        Entails.rfl
                    ir_sep_apply hv0
                    have hv172 : (ab 0 + 172#64).toNat + 24 ≤ 2 ^ 64 := by
                      bv_omega
                    have hcapPos : 0 < cap := by omega
                    -- B14 → B15 → B16: field 1 ratchetKey (tag 0x0a, varint 33, 33B)
                    ir_blk wrongReceiverNew_ir_14
                    have hne14 : (BitVec.ofNat 64 cap == 1#64) = false :=
                      wr_sub_ne_zero cap 1 hcap63 (by omega)
                    ir_branch hb14
                    · exfalso; rw [hne14] at hb14; cases hb14
                    · ir_blk wrongReceiverNew_ir_15
                      have hbs0 : [versionByte ver].length = 1 := rfl
                      have hlen_f1 : 1 + 1 + (encodeVarint 33#64).length + 33 ≤
                          1 + wireLen := by
                        have hkey : (encodeKey 1 .lengthDelimited).length = 1 :=
                          by decide
                        have hvar : (encodeVarint 33#64).length = 1 :=
                          wr_encVar33_len
                        have hf1 : optBytesFieldLen (hdr.ratchetKey.map
                            WireVecSlot.len) = 35 := by
                          dsimp only [hdr, Option.map, optBytesFieldLen]
                          have : varintLen 33#64 = 1 := by decide
                          omega
                        unfold wireLen protoWireSignalMessageEncodedLen at *
                        omega
                      ir_sep_apply (vecU8CapOwn_open_push1
                        (ab 0 + 172#64) serPtr cap [versionByte ver]
                        (by omega))
                      ir_pure_left _
                      ir_blk wrongReceiverNew_ir_16
                      ir_sep_apply (vecU8CapOwn_close_push1
                        (ab 0 + 172#64) serPtr cap [versionByte ver] 0x0a#8
                        hv172 (by omega) hcap63 hserNe hserBd)
                      ir_call (prostEncodeVarintCapSpec 33#64 (ab 0 + 172#64)
                        serPtr cap ([versionByte ver] ++ [0x0a#8])) with _ev1
                      swap; · exact ⟨rfl, rfl, by
                        simp only [List.length_append, List.length_singleton]
                        omega⟩
                      set bs1a := [versionByte ver] ++ [0x0a#8] ++
                        encodeVarint 33#64
                      have hcap_f1 : bs1a.length + 33 ≤ cap := by
                        dsimp only [bs1a]
                        simp only [List.length_append, List.length_singleton]
                        omega
                      ir_sep_apply (vecU8CapOwn_open_copy
                        (ab 0 + 172#64) serPtr cap 33 bs1a hcap_f1)
                      ir_pure_left _
                      ir_steps
                      ir_branch hgrow16
                      · exfalso
                        rw [wr_append_bytes_check cap bs1a.length 33 hcap63
                          hcap_f1] at hgrow16
                        cases hgrow16
                      · -- B17 → B18: memcpy 33 bytes of srk.serialize
                        ir_blk wrongReceiverNew_ir_17
                        ir_branch h33z
                        · exfalso; revert h33z; decide
                        · ir_blk wrongReceiverNew_ir_18
                          ir_sep_rw [show ptsToUninit
                              (serPtr + BitVec.ofNat 64 bs1a.length) 33 =
                            ptsToUninit (serPtr + BitVec.ofNat 64 bs1a.length)
                              (33#64 : BitVec 64).toNat from rfl]
                          ir_call (memcpyUninitSpec .full srk.serialize)
                            with _mc1
                          swap
                          · exact ⟨by rw [h33]; rfl, by bv_omega, hrkBd⟩
                          ir_pure_left _
                          ir_steps
                          set bs1 := bs1a ++ srk.serialize
                          have hbs1_len_sum : bs1a.length + srk.serialize.length =
                              bs1.length := (List.length_append ..).symm
                          rw [show BitVec.ofNat 64 bs1a.length + 33#64 =
                              BitVec.ofNat 64 (bs1a.length + srk.serialize.length) by
                              rw [h33]; bv_omega,
                            show bs1a.length + 33 = bs1a.length + srk.serialize.length by
                              rw [h33]]
                          ir_sep_apply (vecU8CapOwn_close_copy
                            (ab 0 + 172#64) serPtr cap bs1a srk.serialize
                            hv172 (by rw [h33]; exact hcap_f1) hcapPos hcap63
                            hserNe hserBd)
                          rw [hbs1_len_sum]
                          have hbs1_eq : bs1 = [versionByte ver] ++
                              encodeBytesField 1 srk.serialize := by
                            dsimp only [bs1, bs1a]
                            rw [encodeBytesField_eq_spqr (tag := 1)
                                (tagByte := 0x0a#8) (by decide), h33]
                            simp only [List.append_assoc]
                          -- B19 → B20: field 2 counter (tag 0x10, varint counter)
                          have hlen_f2 : bs1.length + 1 +
                              (encodeVarint (counter.zeroExtend 64)).length ≤
                              1 + wireLen := by
                            have hf12 :
                                optBytesFieldLen (hdr.ratchetKey.map
                                  WireVecSlot.len) +
                                optU32FieldLen hdr.counter =
                                35 + 1 + varintLen (counter.zeroExtend 64) := by
                              dsimp only [hdr, Option.map, optBytesFieldLen,
                                optU32FieldLen]
                              have : varintLen 33#64 = 1 := by decide
                              omega
                            have hv1 : (encodeVarint 33#64).length = 1 :=
                              wr_encVar33_len
                            have hvc := spqrProto_encodeVarint_length
                              (counter.zeroExtend 64)
                            have hbs1_len : bs1.length = 36 := by
                              dsimp only [bs1, bs1a]
                              simp [List.length_append, hv1, h33]
                            unfold wireLen protoWireSignalMessageEncodedLen at *
                            omega
                          ir_blk wrongReceiverNew_ir_19
                          ir_branch hb19
                          · exfalso
                            rw [wr_sub_ne_zero cap bs1.length hcap63
                              (by omega)] at hb19
                            cases hb19
                          · ir_sep_apply (vecU8CapOwn_open_push1
                              (ab 0 + 172#64) serPtr cap bs1 (by omega))
                            ir_pure_left _
                            ir_blk wrongReceiverNew_ir_20
                            rw [show BitVec.ofNat 64 bs1.length + 1#64 =
                                BitVec.ofNat 64 (bs1.length + 1) by bv_omega]
                            ir_sep_apply (vecU8CapOwn_close_push1
                              (ab 0 + 172#64) serPtr cap bs1 0x10#8 hv172
                              (by omega) hcap63 hserNe hserBd)
                            ir_call (prostEncodeVarintCapSpec
                              (counter.zeroExtend 64) (ab 0 + 172#64) serPtr cap
                              (bs1 ++ [0x10#8])) with _ev2
                            swap; · exact ⟨rfl, rfl, by
                              simp only [List.length_append,
                                List.length_singleton]; omega⟩
                            set bs2 := bs1 ++ [0x10#8] ++
                              encodeVarint (counter.zeroExtend 64)
                            have hbs2_eq : bs2 = bs1 ++
                                encodeUint32Field 2 counter := by
                              dsimp only [bs2]
                              rw [encodeUint32Field_eq_spqr (tag := 2)
                                  (tagByte := 0x10#8) (by decide)]
                              simp only [List.append_assoc]
                            have hlen_f3 : bs2.length + 1 +
                                (encodeVarint
                                  (prevCounter.zeroExtend 64)).length ≤
                                1 + wireLen := by
                              have hf123 :
                                  optBytesFieldLen (hdr.ratchetKey.map
                                    WireVecSlot.len) +
                                  optU32FieldLen hdr.counter +
                                  optU32FieldLen hdr.previousCounter =
                                  35 + (1 + varintLen (counter.zeroExtend 64)) +
                                    (1 + varintLen (prevCounter.zeroExtend 64)) := by
                                dsimp only [hdr, Option.map, optBytesFieldLen,
                                  optU32FieldLen]
                                have : varintLen 33#64 = 1 := by decide
                                omega
                              have hv1 : (encodeVarint 33#64).length = 1 :=
                                wr_encVar33_len
                              have hvc := spqrProto_encodeVarint_length
                                (counter.zeroExtend 64)
                              have hvpc := spqrProto_encodeVarint_length
                                (prevCounter.zeroExtend 64)
                              have hbs2_len : bs2.length = 37 +
                                  varintLen (counter.zeroExtend 64) := by
                                dsimp only [bs2, bs1, bs1a]
                                simp [List.length_append, hv1, h33, hvc]
                                omega
                              unfold wireLen protoWireSignalMessageEncodedLen
                                at *
                              omega
                            -- Re-read cap/len at end of B20
                            ir_sep_apply (vecU8CapOwn_open_push1
                              (ab 0 + 172#64) serPtr cap bs2 (by omega))
                            ir_pure_left _
                            ir_steps
                            ir_branch hb20
                            · exfalso
                              rw [wr_sub_ne_zero cap bs2.length hcap63
                                (by omega)] at hb20
                              cases hb20
                            · -- B21: field 3 prevCounter (tag 0x18, varint prevCounter)
                              ir_blk wrongReceiverNew_ir_21
                              rw [show BitVec.ofNat 64 bs2.length + 1#64 =
                                  BitVec.ofNat 64 (bs2.length + 1) by bv_omega]
                              ir_sep_apply (vecU8CapOwn_close_push1
                                (ab 0 + 172#64) serPtr cap bs2 0x18#8 hv172
                                (by omega) hcap63 hserNe hserBd)
                              ir_call (prostEncodeVarintCapSpec
                                (prevCounter.zeroExtend 64) (ab 0 + 172#64)
                                serPtr cap (bs2 ++ [0x18#8])) with _ev3
                              swap; · exact ⟨by bv_omega, rfl, by
                                simp only [List.length_append,
                                  List.length_singleton]; omega⟩
                              set bs3 := bs2 ++ [0x18#8] ++
                                encodeVarint (prevCounter.zeroExtend 64)
                              have hbs3_eq : bs3 = bs2 ++
                                  encodeUint32Field 3 prevCounter := by
                                dsimp only [bs3]
                                rw [encodeUint32Field_eq_spqr (tag := 3)
                                    (tagByte := 0x18#8) (by decide)]
                                simp only [List.append_assoc]
                              have hlen_f4 : bs3.length + 1 +
                                  (encodeVarint
                                    (BitVec.ofNat 64 ct.length)).length +
                                  ct.length ≤ 1 + wireLen := by
                                have hv1 : (encodeVarint 33#64).length = 1 :=
                                  wr_encVar33_len
                                have hvc := spqrProto_encodeVarint_length
                                  (counter.zeroExtend 64)
                                have hvpc := spqrProto_encodeVarint_length
                                  (prevCounter.zeroExtend 64)
                                have hvct := spqrProto_encodeVarint_length
                                  (BitVec.ofNat 64 ct.length)
                                have hbs3_len : bs3.length = 38 +
                                    varintLen (counter.zeroExtend 64) +
                                    varintLen (prevCounter.zeroExtend 64) := by
                                  dsimp only [bs3, bs2, bs1, bs1a]
                                  simp [List.length_append, hv1, h33, hvc, hvpc]
                                  omega
                                unfold wireLen protoWireSignalMessageEncodedLen
                                  at *
                                dsimp only [hdr, Option.map, optBytesFieldLen,
                                  optU32FieldLen] at *
                                have : varintLen 33#64 = 1 := by decide
                                omega
                              ir_sep_apply (vecU8CapOwn_open_push1
                                (ab 0 + 172#64) serPtr cap bs3 (by omega))
                              ir_pure_left _
                              ir_steps
                              ir_branch hb21
                              · exfalso
                                rw [wr_sub_ne_zero cap bs3.length hcap63
                                  (by omega)] at hb21
                                cases hb21
                              · -- B22 → B23 → B24: field 4 ciphertext
                                ir_blk wrongReceiverNew_ir_22
                                rw [show BitVec.ofNat 64 bs3.length + 1#64 =
                                    BitVec.ofNat 64 (bs3.length + 1) by bv_omega]
                                ir_sep_apply (vecU8CapOwn_close_push1
                                  (ab 0 + 172#64) serPtr cap bs3 0x22#8 hv172
                                  (by omega) hcap63 hserNe hserBd)
                                ir_call (prostEncodeVarintCapSpec
                                  (BitVec.ofNat 64 ct.length) (ab 0 + 172#64)
                                  serPtr cap (bs3 ++ [0x22#8])) with _ev4
                                swap; · exact ⟨rfl, rfl, by
                                  simp only [List.length_append,
                                    List.length_singleton]; omega⟩
                                set bs4a := bs3 ++ [0x22#8] ++
                                  encodeVarint (BitVec.ofNat 64 ct.length)
                                have hcap_f4 : bs4a.length + ct.length ≤ cap := by
                                  dsimp only [bs4a]
                                  simp only [List.length_append,
                                    List.length_singleton]
                                  omega
                                ir_sep_apply (vecU8CapOwn_open_copy
                                  (ab 0 + 172#64) serPtr cap ct.length bs4a
                                  hcap_f4)
                                ir_pure_left _
                                ir_steps
                                ir_branch hgrow22
                                · exfalso
                                  rw [wr_append_bytes_check cap bs4a.length
                                    ct.length hcap63 hcap_f4] at hgrow22
                                  cases hgrow22
                                · ir_blk wrongReceiverNew_ir_23
                                  ir_branch hctz23
                                  · exfalso
                                    rw [wr_ofNat_ne_zero ct.length (by omega)
                                      hctNz] at hctz23
                                    cases hctz23
                                  · ir_blk wrongReceiverNew_ir_24
                                    ir_sep_rw [show ptsToUninit
                                        (serPtr + BitVec.ofNat 64 bs4a.length)
                                        ct.length =
                                      ptsToUninit
                                        (serPtr + BitVec.ofNat 64 bs4a.length)
                                        (BitVec.ofNat 64 ct.length).toNat by
                                      rw [hct_toNat]]
                                    ir_call (memcpyUninitSpec .full ct)
                                      with _mc4
                                    swap
                                    · exact ⟨by rw [hct_toNat],
                                        by rw [hct_toNat]; bv_omega,
                                        by rw [hct_toNat]; exact hctTmpBd⟩
                                    ir_pure_left _
                                    ir_steps
                                    set bs4 := bs4a ++ ct
                                    have hbs4_len_sum : bs4a.length + ct.length =
                                        bs4.length := (List.length_append ..).symm
                                    rw [show BitVec.ofNat 64 bs4a.length +
                                        BitVec.ofNat 64 ct.length =
                                      BitVec.ofNat 64 (bs4a.length + ct.length) by
                                      bv_omega]
                                    ir_sep_apply (vecU8CapOwn_close_copy
                                      (ab 0 + 172#64) serPtr cap bs4a ct hv172
                                      hcap_f4 hcapPos hcap63 hserNe hserBd)
                                    rw [hbs4_len_sum]
                                    have hbs4_eq : bs4 = bs3 ++
                                        encodeBytesField 4 ct := by
                                      dsimp only [bs4, bs4a]
                                      rw [encodeBytesField_eq_spqr (tag := 4)
                                          (tagByte := 0x22#8) (by decide)]
                                      simp only [List.append_assoc]
                                    -- B25 → B26 → B27 → B28 → B29: field 5 pqRatchet
                                    ir_blk wrongReceiverNew_ir_25
                                    ir_branch hpqNone25
                                    · exfalso
                                      rw [wr_add_one_z_false pqMsg.length
                                        (by omega)] at hpqNone25
                                      cases hpqNone25
                                    · have hlen_f5 : bs4.length + 1 +
                                          (encodeVarint
                                            (BitVec.ofNat 64
                                              pqMsg.length)).length +
                                          pqMsg.length = 1 + wireLen := by
                                        have hv1 :
                                            (encodeVarint 33#64).length = 1 :=
                                          wr_encVar33_len
                                        have hvc := spqrProto_encodeVarint_length
                                          (counter.zeroExtend 64)
                                        have hvpc :=
                                          spqrProto_encodeVarint_length
                                            (prevCounter.zeroExtend 64)
                                        have hvct :=
                                          spqrProto_encodeVarint_length
                                            (BitVec.ofNat 64 ct.length)
                                        have hvpq :=
                                          spqrProto_encodeVarint_length
                                            (BitVec.ofNat 64 pqMsg.length)
                                        have hbs4_len : bs4.length = 39 +
                                            varintLen (counter.zeroExtend 64) +
                                            varintLen
                                              (prevCounter.zeroExtend 64) +
                                            varintLen
                                              (BitVec.ofNat 64 ct.length) +
                                            ct.length := by
                                          dsimp only [bs4, bs4a, bs3, bs2, bs1,
                                            bs1a]
                                          simp [List.length_append, hv1, h33,
                                            hvc, hvpc, hvct]
                                          omega
                                        unfold wireLen
                                          protoWireSignalMessageEncodedLen at *
                                        dsimp only [hdr, Option.map,
                                          optBytesFieldLen,
                                          optU32FieldLen] at *
                                        have : varintLen 33#64 = 1 := by decide
                                        omega
                                      ir_sep_apply (vecU8CapOwn_open_push1
                                        (ab 0 + 172#64) serPtr cap bs4
                                        (by omega))
                                      ir_pure_left _
                                      ir_blk wrongReceiverNew_ir_26
                                      ir_branch hb26
                                      · exfalso
                                        rw [wr_sub_ne_zero cap bs4.length
                                          hcap63 (by omega)] at hb26
                                        cases hb26
                                      · ir_blk wrongReceiverNew_ir_27
                                        rw [show BitVec.ofNat 64 bs4.length + 1#64 =
                                            BitVec.ofNat 64 (bs4.length + 1) by
                                            bv_omega]
                                        ir_sep_apply (vecU8CapOwn_close_push1
                                          (ab 0 + 172#64) serPtr cap
                                          bs4 0x2a#8 hv172 (by omega) hcap63
                                          hserNe hserBd)
                                        ir_call (prostEncodeVarintCapSpec
                                          (BitVec.ofNat 64 pqMsg.length)
                                          (ab 0 + 172#64) serPtr cap
                                          (bs4 ++ [0x2a#8])) with _ev5
                                        swap; · exact ⟨rfl, rfl, by
                                          simp only [List.length_append,
                                            List.length_singleton]; omega⟩
                                        set bs5a := bs4 ++ [0x2a#8] ++
                                          encodeVarint
                                            (BitVec.ofNat 64 pqMsg.length)
                                        have hcap_f5 :
                                            bs5a.length + pqMsg.length ≤ cap := by
                                          dsimp only [bs5a]
                                          simp only [List.length_append,
                                            List.length_singleton]
                                          omega
                                        ir_sep_apply (vecU8CapOwn_open_copy
                                          (ab 0 + 172#64) serPtr cap
                                          pqMsg.length bs5a hcap_f5)
                                        ir_pure_left _
                                        ir_steps
                                        ir_branch hgrow27
                                        · exfalso
                                          rw [wr_append_bytes_check cap
                                            bs5a.length pqMsg.length hcap63
                                            hcap_f5] at hgrow27
                                          cases hgrow27
                                        · ir_blk wrongReceiverNew_ir_28
                                          ir_branch hpqz28
                                          · exfalso
                                            rw [wr_ofNat_ne_zero pqMsg.length
                                              (by omega) hpqNz] at hpqz28
                                            cases hpqz28
                                          · ir_blk wrongReceiverNew_ir_29
                                            ir_sep_rw [show ptsToUninit
                                                (serPtr + BitVec.ofNat 64
                                                  bs5a.length) pqMsg.length =
                                              ptsToUninit
                                                (serPtr + BitVec.ofNat 64
                                                  bs5a.length)
                                                (BitVec.ofNat 64
                                                  pqMsg.length).toNat by
                                              rw [hpq_toNat]]
                                            ir_call (memcpyUninitSpec .full
                                              pqMsg) with _mc5
                                            swap
                                            · exact ⟨by rw [hpq_toNat],
                                                by rw [hpq_toNat]; bv_omega,
                                                by rw [hpq_toNat]; exact hpqTmpBd⟩
                                            ir_pure_left _
                                            ir_steps
                                            set content := bs5a ++ pqMsg
                                            have hcnt_len_sum :
                                                bs5a.length + pqMsg.length =
                                                content.length :=
                                              (List.length_append ..).symm
                                            rw [show BitVec.ofNat 64 bs5a.length +
                                                BitVec.ofNat 64 pqMsg.length =
                                              BitVec.ofNat 64 (bs5a.length +
                                                pqMsg.length) by bv_omega]
                                            ir_sep_apply
                                              (vecU8CapOwn_close_copy
                                                (ab 0 + 172#64) serPtr cap bs5a
                                                pqMsg hv172 hcap_f5 hcapPos
                                                hcap63 hserNe hserBd)
                                            rw [hcnt_len_sum]
                                            have hpqEmpty :
                                                pqMsg.isEmpty = false := by
                                              cases pqMsg with
                                              | nil => exact absurd rfl hpqNz
                                              | cons _ _ => rfl
                                            have hcontent_eq :
                                                content = serializeContent
                                                  protoSignalCodec ver srk
                                                  counter prevCounter ct pqMsg
                                                  none := by
                                              have h5 : content = bs4 ++
                                                  encodeBytesField 5 pqMsg := by
                                                dsimp only [content, bs5a]
                                                rw [encodeBytesField_eq_spqr
                                                    (tag := 5) (tagByte := 0x2a#8)
                                                    (by decide)]
                                                simp only [List.append_assoc]
                                              rw [h5, hbs4_eq, hbs3_eq, hbs2_eq,
                                                hbs1_eq]
                                              unfold serializeContent
                                                protoSignalCodec
                                                CryptoVerification.LibsignalProtoCodec.encode
                                              simp only [hpqEmpty,
                                                Bool.false_eq_true, ↓reduceIte,
                                                List.cons_append,
                                                List.nil_append,
                                                List.append_assoc]
                                              rw [show encodeBytesField 6 none =
                                                  [] by unfold encodeBytesField; rfl,
                                                List.append_nil]
                                            have hclen :
                                                content.length = 1 + wireLen := by
                                              rw [hcontent_eq, hcontent_len]
                                            -- B30: call compute_mac on content
                                            have hpa4 :
                                                physAvail - mallocPhysCost 33 -
                                                  mallocPhysCost ct.length -
                                                  mallocPhysCost pqMsg.length -
                                                  mallocPhysCost cap =
                                                (physAvail - mallocPhysCost 33 -
                                                  mallocPhysCost ct.length -
                                                  mallocPhysCost pqMsg.length -
                                                  mallocPhysCost cap) := rfl
                                            ir_sep_apply (vecU8CapOwn_open_copy
                                              (ab 0 + 172#64) serPtr cap 8
                                              content (by omega))
                                            ir_pure_left _
                                            ir_blk wrongReceiverNew_ir_30
                                            ir_call (computeMacSpec F m
                                              (ab 0 + 196#64) localIkPtr
                                              remoteIkPtr macKeyPtr serPtr
                                              dqLik dqRik dqMac .full
                                              localIk remoteIk macKey content
                                              (physAvail - mallocPhysCost 33 -
                                                mallocPhysCost ct.length -
                                                mallocPhysCost pqMsg.length -
                                                mallocPhysCost cap)
                                              (slotsAvail - mallocSlotsCost 33 -
                                                mallocSlotsCost ct.length -
                                                mallocSlotsCost pqMsg.length -
                                                mallocSlotsCost cap)) with _cm
                                            swap
                                            · exact ⟨rfl, rfl, rfl, rfl, rfl,
                                                rfl, rfl,
                                                by bv_omega, hmacNw,
                                                by bv_omega, by omega,
                                                by have := hbud.2.2.2.2.2.2.2.2.1; omega,
                                                by have := hbud.2.2.2.2.2.2.2.2.2.1; omega⟩
                                            ir_sep_rw [wr_ptsToU64_of_len8
                                              (ab 0 + 196#64 + 8#64)
                                              (computeMac F localIk remoteIk
                                                macKey content)
                                              (computeMac_length F localIk
                                                remoteIk macKey content)]
                                            ir_steps
                                            ir_branch hmacErr
                                            · exfalso; revert hmacErr; decide
                                            · -- B31: check cap - content.length > 7
                                              ir_blk wrongReceiverNew_ir_31
                                              ir_branch hgrow31
                                              · exfalso
                                                rw [wr_sub_ge8_check cap
                                                  content.length hcap63
                                                  (by omega)] at hgrow31
                                                simp at hgrow31
                                              · -- B32: store 8B MAC, cap = len → B34
                                                ir_blk wrongReceiverNew_ir_32
                                                have hclen8 :
                                                    BitVec.ofNat 64
                                                      content.length + 8#64 =
                                                    BitVec.ofNat 64 cap := by
                                                  rw [show (8#64 : BitVec 64) =
                                                      BitVec.ofNat 64 8 from rfl,
                                                    ← BitVec.ofNat_add]
                                                  exact congrArg
                                                    (BitVec.ofNat 64) (by omega)
                                                rw [hclen8]
                                                ir_branch hre32
                                                swap
                                                · exfalso
                                                  simp only [beq_self_eq_true,
                                                    Bool.not_true,
                                                    Bool.and_false,
                                                    Bool.not_false] at hre32
                                                  cases hre32
                                                · have hser_full :
                                                      (ptsTo serPtr .full content
                                                        ∗ ptsToU64
                                                          (serPtr + BitVec.ofNat
                                                            64 content.length)
                                                          .full
                                                          (word64OfBytesLE
                                                            (computeMac F localIk
                                                              remoteIk macKey
                                                              content) 0)) =
                                                      ptsTo serPtr .full
                                                        (content ++ computeMac F
                                                          localIk remoteIk macKey
                                                          content) := by
                                                    have hml := computeMac_length
                                                      F localIk remoteIk macKey
                                                      content
                                                    rw [← wr_ptsToU64_of_len8 _ _
                                                        hml,
                                                      ← ptsTo_append
                                                        (by rw [hml]; change content.length + 8 ≤ 2 ^ 64; omega)]
                                                  ir_sep_rw [hser_full]
                                                  -- B34 → B35 → B36: clone ctOutPtr
                                                  ir_blk wrongReceiverNew_ir_34
                                                  ir_branch hctz34
                                                  · exfalso
                                                    rw [wr_ofNat_ne_zero
                                                      ct.length (by omega)
                                                      hctNz] at hctz34
                                                    cases hctz34
                                                  · ir_blk
                                                      wrongReceiverNew_ir_35
                                                    ir_call (wrCallees_hasCall_shim F m)
                                                    ir_steps
                                                    let paMac :=
                                                      computeMacPhysAfter
                                                        (physAvail -
                                                          mallocPhysCost 33 -
                                                          mallocPhysCost
                                                            ct.length -
                                                          mallocPhysCost
                                                            pqMsg.length -
                                                          mallocPhysCost cap)
                                                    let saMac :=
                                                      computeMacSlotsAfter
                                                        (slotsAvail -
                                                          mallocSlotsCost 33 -
                                                          mallocSlotsCost
                                                            ct.length -
                                                          mallocSlotsCost
                                                            pqMsg.length -
                                                          mallocSlotsCost cap)
                                                    ir_call (rdlAllocSpec m.Heap
                                                      m.Block paMac saMac
                                                      m.mallocStackNeed)
                                                      with ctOutPtr
                                                    swap
                                                    · exact ⟨by rw [hct_toNat]; omega,
                                                        by rw [hct_toNat]; exact hctMax,
                                                        by decide,
                                                        by rw [hct_toNat]; change 1 ≤ ct.length; omega,
                                                        by
                                                          rw [hct_toNat]
                                                          dsimp only [paMac,
                                                            computeMacPhysAfter]
                                                          omega,
                                                        by
                                                          rw [hct_toNat]
                                                          dsimp only [saMac,
                                                            computeMacSlotsAfter]
                                                          omega⟩
                                                    simp only [hct_toNat]
                                                    ir_pure_left ⟨hctOutNe, _,
                                                      _, hctOutBd⟩
                                                    ir_steps
                                                    ir_branch hctOutNull
                                                    · exfalso
                                                      exact hctOutNe
                                                        (by simpa using
                                                          hctOutNull)
                                                    · ir_blk
                                                        wrongReceiverNew_ir_36
                                                      ir_sep_rw [show ptsToUninit
                                                          ctOutPtr ct.length =
                                                        ptsToUninit ctOutPtr
                                                          (BitVec.ofNat 64
                                                            ct.length).toNat by
                                                        rw [hct_toNat]]
                                                      ir_call (memcpyUninitSpec
                                                        dqCt ct) with _mcOutCt
                                                      ir_pure_left _
                                                      ir_steps
                                                      ir_branch hpqz36
                                                      · exfalso
                                                        rw [wr_ofNat_ne_zero
                                                          pqMsg.length
                                                          (by omega) hpqNz]
                                                          at hpqz36
                                                        cases hpqz36
                                                      · -- B37 → B38: clone pqOutPtr
                                                        ir_blk
                                                          wrongReceiverNew_ir_37
                                                        ir_call
                                                          (wrCallees_hasCall_shim F m)
                                                        ir_steps
                                                        ir_call (rdlAllocSpec
                                                          m.Heap m.Block
                                                          (paMac -
                                                            mallocPhysCost
                                                              ct.length)
                                                          (saMac -
                                                            mallocSlotsCost
                                                              ct.length)
                                                          m.mallocStackNeed)
                                                          with pqOutPtr
                                                        swap
                                                        · exact ⟨by rw [hpq_toNat]; omega,
                                                            by rw [hpq_toNat]; exact hpqMax,
                                                            by decide,
                                                            by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
                                                            by
                                                              rw [hpq_toNat]
                                                              dsimp only [paMac,
                                                                computeMacPhysAfter]
                                                              omega,
                                                            by
                                                              rw [hpq_toNat]
                                                              dsimp only [saMac,
                                                                computeMacSlotsAfter]
                                                              omega⟩
                                                        simp only [hpq_toNat]
                                                        ir_pure_left ⟨hpqOutNe,
                                                          _, _, hpqOutBd⟩
                                                        ir_steps
                                                        ir_branch hpqOutNull
                                                        · exfalso
                                                          exact hpqOutNe
                                                            (by simpa using
                                                              hpqOutNull)
                                                        · ir_blk
                                                            wrongReceiverNew_ir_38
                                                          ir_sep_rw [show ptsToUninit
                                                              pqOutPtr
                                                              pqMsg.length =
                                                            ptsToUninit pqOutPtr
                                                              (BitVec.ofNat 64
                                                                pqMsg.length).toNat by
                                                            rw [hpq_toNat]]
                                                          ir_call
                                                            (memcpyUninitSpec
                                                              dqPq pqMsg)
                                                            with _mcOutPq
                                                          ir_pure_left _
                                                          ir_steps
                                                          -- B49: write SignalMessageResultOwn to sretPtr
                                                          ir_alloca_split
                                                            sretPtr,
                                                            [8, 8, 8, 8, 8, 8,
                                                             8, 16, 16, 8, 8, 8,
                                                             1, 7]
                                                          ir_materialize_uninit
                                                            (sretPtr + 96#64),
                                                            addrPad8, haddrPad8
                                                          ir_materialize_uninit
                                                            (sretPtr + 113#64),
                                                            pad7, hpad7
                                                          have hsrk32 :
                                                              srk.bytes.toList.length
                                                              = 32 :=
                                                            srk.bytes.toList_length
                                                          ir_sep_rw [show
                                                            PublicKeyAt srkPtr
                                                              dqSrk srk =
                                                            (⌜srkPtr.toNat + 32
                                                              ≤ 2 ^ 64⌝ ∗
                                                              ptsTo srkPtr dqSrk
                                                                srk.bytes.toList)
                                                            from rfl]
                                                          ir_pure_left hsrkBd
                                                          ir_sep_rw
                                                            [wr_ptsTo_split32_2Q
                                                              srkPtr dqSrk
                                                              srk.bytes.toList
                                                              hsrk32]
                                                          ir_blk
                                                            wrongReceiverNew_ir_49
                                                          have hsrk_out :
                                                              (ptsToU128
                                                                (sretPtr + 56#64)
                                                                .full
                                                                (word128OfBytesLE
                                                                  srk.bytes.toList
                                                                  0) ∗
                                                                ptsToU128
                                                                (sretPtr + 72#64)
                                                                .full
                                                                (word128OfBytesLE
                                                                  srk.bytes.toList
                                                                  16)) =
                                                              ptsTo
                                                                (sretPtr + 56#64)
                                                                .full
                                                                srk.bytes.toList := by
                                                            rw [wr_ptsTo_split32_2Q
                                                                (sretPtr + 56#64)
                                                                .full
                                                                srk.bytes.toList
                                                                hsrk32,
                                                              BitVec.add_assoc]
                                                            rfl
                                                          have hver_tr :
                                                              BitVec.truncate 8
                                                                (ver.zeroExtend
                                                                  32) = ver := by
                                                            bv_omega
                                                          have hpc_tr :
                                                              BitVec.truncate 32
                                                                (BitVec.zeroExtend
                                                                  64 prevCounter)
                                                              = prevCounter := by
                                                            bv_omega
                                                          rw [hver_tr, hpc_tr]
                                                          have hsm_own :
                                                              (ptsToU64 sretPtr
                                                                .full
                                                                (BitVec.ofNat 64
                                                                  pqMsg.length) ∗
                                                                ptsToU64
                                                                (sretPtr + 8#64)
                                                                .full pqOutPtr ∗
                                                                ptsToU64
                                                                (sretPtr + 16#64)
                                                                .full
                                                                (BitVec.ofNat 64
                                                                  pqMsg.length) ∗
                                                                ptsTo pqOutPtr
                                                                  .full pqMsg ∗
                                                                m.Block pqOutPtr
                                                                  pqMsg.length ∗
                                                                ptsToU64
                                                                (sretPtr + 24#64)
                                                                .full ctOutPtr ∗
                                                                ptsToU64
                                                                (sretPtr + 32#64)
                                                                .full
                                                                (BitVec.ofNat 64
                                                                  ct.length) ∗
                                                                ptsTo ctOutPtr
                                                                  .full ct ∗
                                                                m.Block ctOutPtr
                                                                  ct.length ∗
                                                                ptsToU64
                                                                (sretPtr + 40#64)
                                                                .full serPtr ∗
                                                                ptsToU64
                                                                (sretPtr + 48#64)
                                                                .full
                                                                (BitVec.ofNat 64
                                                                  cap) ∗
                                                                ptsTo serPtr
                                                                  .full
                                                                  (content ++
                                                                    computeMac F
                                                                    localIk
                                                                    remoteIk
                                                                    macKey
                                                                    content) ∗
                                                                m.Block serPtr
                                                                  cap ∗
                                                                ptsTo
                                                                (sretPtr + 56#64)
                                                                .full
                                                                srk.bytes.toList ∗
                                                                ptsToU64
                                                                (sretPtr + 88#64)
                                                                .full 0#64 ∗
                                                                ptsTo
                                                                (sretPtr + 96#64)
                                                                .full addrPad8 ∗
                                                                ptsToU64
                                                                (sretPtr + 104#64)
                                                                .full
                                                                (counter.zeroExtend
                                                                  64 |||
                                                                  (prevCounter.zeroExtend
                                                                    64 <<< 32)) ∗
                                                                ptsToU8
                                                                (sretPtr + 112#64)
                                                                .full ver ∗
                                                                ptsTo
                                                                (sretPtr + 113#64)
                                                                .full pad7) ⊢
                                                              SignalMessageResultOwn
                                                                m.Block sretPtr
                                                                .full
                                                                (.ok smPair) := by
                                                            have hsm_eq :
                                                                smPair =
                                                                ({ messageVersion := ver,
                                                                   senderRatchetKey := srk,
                                                                   counter := counter,
                                                                   previousCounter := prevCounter,
                                                                   ciphertext := ct,
                                                                   pqRatchet := pqMsg,
                                                                   addresses := none,
                                                                   serialized := content ++
                                                                     computeMac F
                                                                    localIk
                                                                    remoteIk
                                                                    macKey
                                                                    content },
                                                                 none) := by
                                                              dsimp only [smPair]
                                                              unfold
                                                                wrongReceiverSmNew
                                                                SignalMessage.new
                                                              rw [← hcontent_eq]
                                                            rw [hsm_eq]
                                                            dsimp only
                                                              [SignalMessageResultOwn,
                                                               SignalMessageOwn]
                                                            refine Entails.trans
                                                              ?_
                                                              (sepExists_intro _
                                                                pad7)
                                                            refine
                                                              pure_sepConj_intro_left
                                                                ⟨hsret120,
                                                                 hpad7⟩ ?_
                                                            have hpq_own :
                                                                (ptsToU64 sretPtr
                                                                  .full
                                                                  (BitVec.ofNat 64
                                                                    pqMsg.length)
                                                                  ∗ ptsToU64
                                                                  (sretPtr + 8#64)
                                                                  .full pqOutPtr
                                                                  ∗ ptsToU64
                                                                  (sretPtr +
                                                                    16#64) .full
                                                                  (BitVec.ofNat 64
                                                                    pqMsg.length)
                                                                  ∗ ptsTo pqOutPtr
                                                                    .full pqMsg
                                                                  ∗ m.Block
                                                                    pqOutPtr
                                                                    pqMsg.length) ⊢
                                                                RustVecU8Own
                                                                  m.Block sretPtr
                                                                  .full pqMsg := by
                                                              unfold RustVecU8Own
                                                              refine Entails.trans
                                                                ?_
                                                                (sepExists_intro _
                                                                  pqMsg.length)
                                                              refine Entails.trans
                                                                ?_
                                                                (sepExists_intro _
                                                                  pqOutPtr)
                                                              refine
                                                                pure_sepConj_intro_left
                                                                  ⟨by bv_omega,
                                                                   Nat.le_refl _,
                                                                   by omega,
                                                                   hpqOutNe,
                                                                   hpqOutBd⟩ ?_
                                                              simp only [hpqNz,
                                                                ↓reduceIte,
                                                                Nat.sub_self,
                                                                AtomSep.ptsToUninit_zero]
                                                              sep_perm
                                                            have hct_own :
                                                                (ptsToU64
                                                                  (sretPtr +
                                                                    24#64) .full
                                                                  ctOutPtr ∗
                                                                  ptsToU64
                                                                  (sretPtr +
                                                                    32#64) .full
                                                                  (BitVec.ofNat 64
                                                                    ct.length) ∗
                                                                  ptsTo ctOutPtr
                                                                    .full ct ∗
                                                                  m.Block ctOutPtr
                                                                    ct.length) ⊢
                                                                RustBoxSliceOwn
                                                                  m.Block
                                                                  (sretPtr +
                                                                    0x18#64)
                                                                  .full ct := by
                                                              unfold
                                                                RustBoxSliceOwn
                                                              rw [show
                                                                (0x18#64 : BitVec
                                                                  64) = 24#64
                                                                from rfl,
                                                                show (sretPtr +
                                                                  24#64) + 8#64 =
                                                                  sretPtr + 32#64
                                                                  by bv_omega]
                                                              refine Entails.trans
                                                                ?_
                                                                (sepExists_intro _
                                                                  ctOutPtr)
                                                              refine
                                                                pure_sepConj_intro_left
                                                                  ⟨by bv_omega,
                                                                   by omega,
                                                                   hctOutNe,
                                                                   hctOutBd⟩ ?_
                                                              simp only [hctNz,
                                                                ↓reduceIte]
                                                              sep_perm
                                                            have hser_len :
                                                                (content ++
                                                                  computeMac F
                                                                  localIk
                                                                  remoteIk
                                                                  macKey
                                                                  content).length
                                                                = cap := by
                                                              rw [List.length_append,
                                                                computeMac_length]
                                                              change content.length + 8 = cap
                                                              omega
                                                            have hser_own :
                                                                (ptsToU64
                                                                  (sretPtr +
                                                                    40#64) .full
                                                                  serPtr ∗
                                                                  ptsToU64
                                                                  (sretPtr +
                                                                    48#64) .full
                                                                  (BitVec.ofNat 64
                                                                    cap) ∗
                                                                  ptsTo serPtr
                                                                    .full
                                                                    (content ++
                                                                      computeMac F
                                                                      localIk
                                                                      remoteIk
                                                                      macKey
                                                                      content) ∗
                                                                  m.Block serPtr
                                                                    cap) ⊢
                                                                RustBoxSliceOwn
                                                                  m.Block
                                                                  (sretPtr +
                                                                    0x28#64)
                                                                  .full
                                                                  (content ++
                                                                    computeMac F
                                                                    localIk
                                                                    remoteIk
                                                                    macKey
                                                                    content) := by
                                                              unfold
                                                                RustBoxSliceOwn
                                                              rw [show
                                                                (0x28#64 : BitVec
                                                                  64) = 40#64
                                                                from rfl,
                                                                show (sretPtr +
                                                                  40#64) + 8#64 =
                                                                  sretPtr + 48#64
                                                                  by bv_omega,
                                                                hser_len]
                                                              refine Entails.trans
                                                                ?_
                                                                (sepExists_intro _
                                                                  serPtr)
                                                              refine
                                                                pure_sepConj_intro_left
                                                                  ⟨by bv_omega,
                                                                   by omega,
                                                                   hserNe,
                                                                   hserBd⟩ ?_
                                                              simp only [
                                                                show cap ≠ 0 by
                                                                  omega,
                                                                ↓reduceIte]
                                                              sep_perm
                                                            have haddr_own :
                                                                (ptsToU64
                                                                  (sretPtr +
                                                                    88#64) .full
                                                                  0#64 ∗
                                                                  ptsTo
                                                                  (sretPtr +
                                                                    96#64) .full
                                                                  addrPad8) ⊢
                                                                OptBoxSliceOwn
                                                                  m.Block
                                                                  (sretPtr +
                                                                    0x58#64)
                                                                  .full none := by
                                                              dsimp only
                                                                [OptBoxSliceOwn]
                                                              rw [show
                                                                (0x58#64 : BitVec
                                                                  64) = 88#64
                                                                from rfl,
                                                                show (sretPtr +
                                                                  88#64) + 8#64 =
                                                                  sretPtr + 96#64
                                                                  by bv_omega]
                                                              refine Entails.trans
                                                                ?_
                                                                (sepExists_intro _
                                                                  addrPad8)
                                                              exact
                                                                pure_sepConj_intro_left
                                                                  ⟨by bv_omega,
                                                                   haddrPad8⟩
                                                                  Entails.rfl
                                                            have hcnt_own :
                                                                ptsToU64
                                                                  (sretPtr +
                                                                    104#64) .full
                                                                  (counter.zeroExtend
                                                                    64 |||
                                                                    (prevCounter.zeroExtend
                                                                      64 <<< 32))
                                                                =
                                                                (ptsToU32
                                                                  (sretPtr +
                                                                    0x68#64)
                                                                  .full counter ∗
                                                                  ptsToU32
                                                                  (sretPtr +
                                                                    0x6c#64)
                                                                  .full
                                                                  prevCounter) := by
                                                              rw [wr_u32_pair_of_pack,
                                                                show (sretPtr +
                                                                  104#64) + 4#64 =
                                                                  sretPtr +
                                                                    0x6c#64 by
                                                                    bv_omega,
                                                                show
                                                                  (0x68#64 :
                                                                    BitVec 64) =
                                                                  104#64 from rfl]
                                                            have hpk_own :
                                                                ptsTo
                                                                  (sretPtr +
                                                                    56#64) .full
                                                                  srk.bytes.toList
                                                                ⊢ PublicKeyAt
                                                                  (sretPtr +
                                                                    0x38#64)
                                                                  .full srk := by
                                                              unfold PublicKeyAt
                                                              rw [show
                                                                (0x38#64 : BitVec
                                                                  64) = 56#64
                                                                from rfl]
                                                              exact
                                                                pure_sepConj_intro_left
                                                                  (by bv_omega)
                                                                  Entails.rfl
                                                            sep_rw [hpq_own,
                                                              hct_own, hser_own,
                                                              hpk_own, haddr_own,
                                                              Entails.of_eq
                                                                hcnt_own]
                                                            rw [show
                                                              (0x70#64 : BitVec
                                                                64) = 112#64
                                                              from rfl,
                                                              show
                                                              (0x71#64 : BitVec
                                                                64) = 113#64
                                                              from rfl]
                                                            sep_perm
                                                          ir_branch hrk33
                                                          · exfalso; revert hrk33
                                                            decide
                                                          · ir_sep_rw [←
                                                              wr_ptsTo_split32_2Q
                                                                srkPtr dqSrk
                                                                srk.bytes.toList
                                                                hsrk32]
                                                            ir_sep_rw [hsrk_out]
                                                            ir_sep_apply hsm_own
                                                            ir_sep_apply (show
                                                              ptsTo srkPtr dqSrk
                                                                srk.bytes.toList
                                                              ⊢ PublicKeyAt
                                                                srkPtr dqSrk srk
                                                              from
                                                              pure_sepConj_intro_left
                                                                hsrkBd
                                                                Entails.rfl)
                                                            -- B50: free rkPtr
                                                            ir_blk
                                                              wrongReceiverNew_ir_50
                                                            ir_sep_apply (show
                                                              ptsTo rkPtr .full
                                                                srk.serialize ⊢
                                                              |==> ptsToUninit
                                                                rkPtr 33 by
                                                              rw [show (33 : Nat)
                                                                = srk.serialize.length
                                                                from h33.symm]
                                                              exact
                                                                ptsTo_uninit_of_full
                                                                  _ _)
                                                            let paFin := paMac -
                                                              mallocPhysCost
                                                                ct.length -
                                                              mallocPhysCost
                                                                pqMsg.length
                                                            let saFin := saMac -
                                                              mallocSlotsCost
                                                                ct.length -
                                                              mallocSlotsCost
                                                                pqMsg.length
                                                            ir_call
                                                              (freeBlockNoRefundSpec
                                                                m.Heap m.Block
                                                                rkPtr 33 paFin
                                                                saFin
                                                                m.freeStackNeed)
                                                            ir_steps
                                                            -- B51 → B52: free ctTmpPtr
                                                            ir_blk
                                                              wrongReceiverNew_ir_51
                                                            ir_branch hctz51
                                                            · exfalso
                                                              rw [wr_ofNat_ne_zero
                                                                ct.length
                                                                (by omega) hctNz]
                                                                at hctz51
                                                              cases hctz51
                                                            · ir_blk
                                                                wrongReceiverNew_ir_52
                                                              ir_sep_apply (show
                                                                ptsTo ctTmpPtr
                                                                  .full ct ⊢
                                                                |==> ptsToUninit
                                                                  ctTmpPtr
                                                                  ct.length from
                                                                ptsTo_uninit_of_full
                                                                  _ _)
                                                              ir_call
                                                                (freeBlockNoRefundSpec
                                                                  m.Heap m.Block
                                                                  ctTmpPtr
                                                                  ct.length paFin
                                                                  saFin
                                                                  m.freeStackNeed)
                                                              ir_steps
                                                              -- B53 → B46: tailCall dealloc(pqTmpPtr)
                                                              ir_blk
                                                                wrongReceiverNew_ir_53
                                                              ir_branch hpq53
                                                              swap
                                                              · exfalso
                                                                rw [wr_add_one_z_false
                                                                  pqMsg.length
                                                                  (by omega)]
                                                                  at hpq53
                                                                cases hpq53
                                                              · ir_sep_apply (wr_protoWire_uninit
                                                                  (ab 0 + 60#64) hdr counter
                                                                  prevCounter rfl rfl)
                                                                ir_alloca_reclaim (ab 0), 252
                                                                ir_sep_apply (ptsTo_uninit_of_full pqTmpPtr pqMsg)
                                                                ir_blk wrongReceiverNew_ir_46
                                                                dsimp only [VDec.IR.wpTerm,
                                                                  VDec.IR.envGetList,
                                                                  VDec.IR.envGet,
                                                                  List.getD,
                                                                  wrongReceiverNewIR,
                                                                  VDec.IR.allocasUninit]
                                                                refine ⟨abiCallSpec 3 0
                                                                  (freeBlockNoRefundSpec
                                                                    m.Heap m.Block
                                                                    pqTmpPtr pqMsg.length
                                                                    paFin saFin
                                                                    m.freeStackNeed),
                                                                  SignalMessageResultOwn
                                                                    m.Block sretPtr .full
                                                                    (.ok smPair) ∗
                                                                  ptsTo macKeyPtr dqMac
                                                                    (keyToBytes32 macKey) ∗
                                                                  addrOwn ∗
                                                                  PublicKeyAt srkPtr dqSrk srk ∗
                                                                  ptsTo ctPtr dqCt ct ∗
                                                                  IdentityKeyAt localIkPtr
                                                                    dqLik localIk ∗
                                                                  IdentityKeyAt remoteIkPtr
                                                                    dqRik remoteIk ∗
                                                                  ptsTo pqMsgPtr dqPq pqMsg,
                                                                  ⟨pqTmpPtr, pqMsg.length,
                                                                    paFin, saFin, rfl⟩,
                                                                  ?_, ?_⟩
                                                                · rw [show BitVec.zeroExtend 64
                                                                      1#32 = 1#64 from rfl,
                                                                    wr_dealloc_pre,
                                                                    show cap - (content.length + 8) =
                                                                      0 by omega,
                                                                    AtomSep.ptsToUninit_zero,
                                                                    AtomSep.sepConj_assoc,
                                                                    AtomSep.sepConj_assoc]
                                                                  refine pure_sepConj_intro_left
                                                                    ⟨rfl, hpqTmpNe⟩ ?_
                                                                  sep_cancel
                                                                · intro rv
                                                                  cases rv with
                                                                  | nil =>
                                                                    rw [show BitVec.zeroExtend 64
                                                                        1#32 = 1#64 from rfl,
                                                                      wr_dealloc_post]
                                                                    refine pure_sepConj_intro_left rfl ?_
                                                                    refine Entails.trans ?_ (sepExists_intro _ paFin)
                                                                    refine Entails.trans ?_ (sepExists_intro _ saFin)
                                                                    refine pure_sepConj_intro_left
                                                                      ⟨hbud.2.2.2.2.2.2.2.2.2.2.1,
                                                                       hbud.2.2.2.2.2.2.2.2.2.2.2⟩ ?_
                                                                    sep_cancel
                                                                  | cons _ _ =>
                                                                    dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost]
                                                                    exact AtomSep.pure_sepConj_elim_left False.elim

end BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew
