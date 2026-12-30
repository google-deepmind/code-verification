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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SignalMsgNewDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify3a
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `SignalMessage::new` Top-Level Contract (`P032`, `Protocol.CodecsWireMsg5`)

Proves the `0-sorry` layout-generic `AbiCallOk` contracts `signal_message_new_atom_ok`,
`signal_message_new_sym_ok`, and `signal_message_new_valid_sym_ok` for `P032`
(`SignalMessage::new`) via ProofLib V5 Tier-0 `MidProg` + `AtSp` stack-argument bridge
(`GeneratedLean.VDec.ProtoV5SignalMsgNewDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_intro sepImp_elim sepForall_intro sepForall_elim bupd_intro bupd_mono bupd_frame_l bupd_frame_r
  pers_dup pers_mono
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rustNoAllocShimSym rustAllocSym rustDeallocSym rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey IdentityKey SignalMessage ProtoSignalMessage
  versionByte serializeContent computeMac
)
open CryptoVerification.LibsignalProtoCodec (
  protoSignalCodec encodeBytesField encodeUint32Field encodeKey
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx ProtocolCodecsCtx sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word PublicKeyAt IdentityKeyAt ProtocolAddressOwn
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys ProtocolProstPrimitives prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds optU32FieldLen optBytesFieldLen
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWireSignalMessageHdr ProtoWireSignalMessageAt protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec wire_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  serializeProtocolAddresses serializeProtocolAddresses_some_length
  OtrAddressesOwn SerializeAddressesPost serializeAddressesSpec serialize_addresses_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec compute_mac_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  signalMessageNewAtom signalMessageNewSym
  protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed signalMessageNewCallSpec
  mallocPhysCost_le_stepPhys bytesMergeStepPhys_mono mallocSlotsCost_le_32
  spqrProto_encodeVarint_length encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open ProofLib.V4 (
  SymId CallConvId AllocaId BlockId VarId Val V4Fn V4CallSpec CallConv CallConvTable envGetList
  wpOps wpTerm wpBlockTerm wpFnTerm wpBlockTerm_unfold FnRefinesTerm
)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes wpProgCall)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc arm64V4Arch
  FrameChunksAbLayout FrameChunksAbLayoutAt frameChunksCallerSp
  allocaRes checkArm64Atom checkArm64AtomHeader
  checkArm64AtomBlocksSliceNoTpidr checkArm64AtomBlocksSliceNoTpidr_append
  checkArm64Atom_of_header_and_blocksNoTpidr
  fnUsesTlsBase callConvToCallSig? readCallConvArgs readCallConvRets
  Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_liveVeneers
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp
  atomLiveVeneersLoaded_of_noVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSoundAtSp machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt
  arm64ExtSoundAtSp_empty arm64ExtSoundAtSp_withCall_regular
  wpProgCall_empty_entails_machCallWpAtSp
)
open GeneratedLean.VDec.ProtoV5SignalMsgNewDecomp (
  protoSignalMsgNew_cc protoSignalMsgNew_ccTable protoSignalMsgNew_hints protoSignalMsgNew_l1
)

/-! ## 1. Pure Length, Budget, & Stack-Slot Helpers -/

private def ValidOtrAddrOwn (block : BitVec 64 → Nat → SepProp) (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
  (localAddrOptPtr ≠ 0#64 ∧
    ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev ∧
      addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn block remoteAddrPtr dqR rName rDev)) ∨
  addrOwn = OtrAddressesOwn block uuidParse localAddrOptPtr remoteAddrPtr serializedAddrs

private def smNewPaB (pa : Nat) (a : Bool) : Nat :=
  (if a then pa - mallocPhysCost 36 else pa) - mallocPhysCost 33
private def smNewSaB (sa : Nat) (a : Bool) : Nat :=
  (if a then sa - mallocSlotsCost 36 else sa) - mallocSlotsCost 33
private def smNewPaC (c pa : Nat) (a : Bool) : Nat :=
  if c = 0 then smNewPaB pa a else smNewPaB pa a - mallocPhysCost c
private def smNewSaC (c sa : Nat) (a : Bool) : Nat :=
  if c = 0 then smNewSaB sa a else smNewSaB sa a - mallocSlotsCost c
private def smNewPaD (c p pa : Nat) (a : Bool) : Nat :=
  if p = 0 then smNewPaC c pa a else smNewPaC c pa a - mallocPhysCost p
private def smNewSaD (c p sa : Nat) (a : Bool) : Nat :=
  if p = 0 then smNewSaC c sa a else smNewSaC c sa a - mallocSlotsCost p

private theorem sm_new_budgets_ok (ctLen pqLen cap physAvail slotsAvail : Nat) (addrSome : Bool)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    let paA := if addrSome then physAvail - mallocPhysCost 36 else physAvail
    let saA := if addrSome then slotsAvail - mallocSlotsCost 36 else slotsAvail
    let paEnc := smNewPaD ctLen pqLen physAvail addrSome - mallocPhysCost cap
    let saEnc := smNewSaD ctLen pqLen slotsAvail addrSome - mallocSlotsCost cap
    mallocPhysCost 36 ≤ physAvail ∧ mallocSlotsCost 36 ≤ slotsAvail ∧
    mallocPhysCost 33 ≤ paA ∧ mallocSlotsCost 33 ≤ saA ∧
    mallocPhysCost ctLen ≤ smNewPaB physAvail addrSome ∧ mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSome ∧
    mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrSome ∧ mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSome ∧
    mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrSome ∧ mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSome ∧
    2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤ paEnc ∧
    2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤ saEnc ∧
    physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
      computeMacPhysAfter paEnc - mallocPhysCost ctLen - mallocPhysCost pqLen ∧
    slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter saEnc - mallocSlotsCost ctLen - mallocSlotsCost pqLen := by
  dsimp only [smNewPaD, smNewSaD, smNewPaC, smNewSaC, smNewPaB, smNewSaB]
  have hp36 : mallocPhysCost 36 ≤ 1081344 := by decide
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
  have hs36 : mallocSlotsCost 36 ≤ 32 := mallocSlotsCost_le_32 36
  have hs33 : mallocSlotsCost 33 ≤ 32 := mallocSlotsCost_le_32 33
  have hpc := mallocPhysCost_le_stepPhys ctLen; have hpp := mallocPhysCost_le_stepPhys pqLen
  have hpcap : mallocPhysCost cap ≤ bytesMergeStepPhys (ctLen + pqLen + 256) :=
    Nat.le_trans (mallocPhysCost_le_stepPhys cap) (bytesMergeStepPhys_mono hcap_le)
  have hsc := mallocSlotsCost_le_32 ctLen; have hsp := mallocSlotsCost_le_32 pqLen
  have hscap := mallocSlotsCost_le_32 cap
  unfold signalMessageNewPhysNeed at hphys ⊢; unfold smNewSlotsNeed at hslots ⊢
  unfold computeMacPhysAfter computeMacSlotsAfter
  generalize (1081344 : Nat) = K at hphys hp36 hp33 ⊢
  generalize mallocPhysCost 36 = m36 at hp36 ⊢; generalize mallocPhysCost 33 = m33 at hp33 ⊢
  generalize mallocSlotsCost 36 = s36 at hs36 ⊢; generalize mallocSlotsCost 33 = s33 at hs33 ⊢
  generalize mallocPhysCost ctLen = mc at hpc ⊢; generalize mallocPhysCost pqLen = mp at hpp ⊢
  generalize mallocPhysCost cap = mcap at hpcap ⊢
  generalize bytesMergeStepPhys ctLen = bc at hphys hpc ⊢; generalize bytesMergeStepPhys pqLen = bp at hphys hpp ⊢
  generalize bytesMergeStepPhys (ctLen + pqLen + 256) = bcap at hphys hpcap ⊢
  generalize mallocSlotsCost ctLen = sc at hsc ⊢; generalize mallocSlotsCost pqLen = sp at hsp ⊢
  generalize mallocSlotsCost cap = scap at hscap ⊢
  cases addrSome <;> by_cases hc0 : ctLen = 0 <;> by_cases hp0 : pqLen = 0 <;>
    simp only [hc0, hp0, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem wireEncodedLen_le (hdr : ProtoWireSignalMessageHdr) (ctLen pqLen : Nat)
    (hrk : hdr.ratchetKey = some ⟨33, hdr.ratchetKey.getD ⟨0, 0, 0⟩ |>.bufPtr, 33⟩)
    (hct : hdr.ciphertext.map WireVecSlot.len = some ctLen)
    (hpq : hdr.pqRatchet.map WireVecSlot.len = (if pqLen = 0 then none else some pqLen))
    (haddr : ∀ s, hdr.addresses = some s → s.len = 36) :
    protoWireSignalMessageEncodedLen hdr ≤ ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen
  have h1 : optBytesFieldLen (hdr.ratchetKey.map WireVecSlot.len) ≤ 44 := by
    rw [hrk]; dsimp only [Option.map, optBytesFieldLen]; have := (varintLen_bounds 33#64).2; omega
  have h2 : optU32FieldLen hdr.counter ≤ 11 := by
    cases hdr.counter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h3 : optU32FieldLen hdr.previousCounter ≤ 11 := by
    cases hdr.previousCounter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h4 : optBytesFieldLen (hdr.ciphertext.map WireVecSlot.len) ≤ 11 + ctLen := by
    rw [hct]; dsimp only [optBytesFieldLen]; have := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2; omega
  have h5 : optBytesFieldLen (hdr.pqRatchet.map WireVecSlot.len) ≤ 11 + pqLen := by
    rw [hpq]; split
    · simp [optBytesFieldLen]
    · dsimp only [optBytesFieldLen]; have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; omega
  have h6 : optBytesFieldLen (hdr.addresses.map WireVecSlot.len) ≤ 47 := by
    cases ha : hdr.addresses with
    | none => simp [optBytesFieldLen]
    | some s =>
      dsimp only [Option.map, optBytesFieldLen]; rw [haddr s ha]
      have := (varintLen_bounds 36#64).2; omega
  omega

private theorem computeMac_len8 (F : ShaCompress) (localIk remoteIk : IdentityKey)
    (macKey : BitVec 256) (content : List (BitVec 8)) :
    (computeMac F localIk remoteIk macKey content).length = 8 := by
  simp only [computeMac, CryptoGames.HMAC.hmacSha256Trunc8, List.length_take,
    CryptoHmacInit.hmacWith_length]; decide

private theorem stackArgs6_split (sp v0 v1 v2 v3 v4 v5 : BitVec 64) :
    ptsTo sp .full (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++
        leBytes64 v3 ++ leBytes64 v4 ++ leBytes64 v5) =
      (ptsToU64 sp .full v0 ∗ ptsToU64 (sp + 8#64) .full v1 ∗
       ptsToU64 (sp + 16#64) .full v2 ∗ ptsToU64 (sp + 24#64) .full v3 ∗
       ptsToU64 (sp + 32#64) .full v4 ∗ ptsToU64 (sp + 40#64) .full v5) := by
  unfold ptsToU64
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private def optAddrBufOwn (block : BitVec 64 → Nat → SepProp) (addrBufPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) : SepProp :=
  match serializedAddrs with
  | none => emp
  | some ab_ => ptsTo addrBufPtr .full ab_ ∗ block addrBufPtr 36

private theorem u128_pack_u64 (lo hi : BitVec 64) :
    leBytes128 (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]
  · intro i hi1 _
    have hi16 : i < 16 := by simpa [AtomSep.Pure.leBytes128_length] using hi1
    interval_cases i <;> simp [leBytes128, leBytes64] <;>
      (ext j hj; interval_cases j <;> simp)

private theorem ptsToU128_eq_u64_pair (p : BitVec 64) (lo hi : BitVec 64) :
    ptsToU128 p .full (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) := by
  unfold ptsToU128 ptsToU64
  rw [u128_pack_u64, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
      AtomSep.Pure.leBytes64_length]

private theorem ptsToU64_of_len8 (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_16_to_u64_pair (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 16) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE (bs.take 8) 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0)) := by
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by omega),
      ptsToU64_of_len8 _ _ (by simp [hl]), ptsToU64_of_len8 _ _ (by simp [hl])]

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem version_byte_trunc (ver : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (4#32 ||| (BitVec.truncate 32 (ver.zeroExtend 64) <<< 4))) =
      versionByte ver := by
  revert ver; decide

private theorem sm_cap_le_63 (ctLen pqLen cap : Nat)
    (hct : ctLen ≤ MAX_MALLOC_REQ) (hpq : pqLen ≤ MAX_MALLOC_REQ)
    (hcap : cap ≤ ctLen + pqLen + 144) :
    cap < 2 ^ 63 ∧ cap ≤ MAX_MALLOC_REQ + MAX_MALLOC_REQ + 144 := by
  have hmax : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  omega

private theorem bv64_sub_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2, h3,
      show (2 ^ 64 - b + a) % 2 ^ 64 = (2 ^ 64 + (a - b)) % 2 ^ 64 by congr 1; omega,
      Nat.add_mod_left, h3]

private theorem bv64_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem evalOvf_addU_ofNat_false (a b : Nat) (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  dsimp only [ProofLib.V4.evalOvfPred, BitVec.uaddOverflow, ProofLib.V4.W.bits]
  rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. ProofLib V5 Split-Tail Certificate, `AtSp` Bridge, & External Environment -/

private def smNewTailDeallocSym : SymId := 12

private def smNewTailDeallocDesc : Arm64AtomCalleeDesc :=
  { sym := smNewTailDeallocSym
    target := .sym rustDeallocSym false
    addend := 0
    ccId := 1
    stackNeed := 0
    flavor := .sysv }

private def smNewHints : Arm64AtomHints :=
  { protoSignalMsgNew_hints with
    callees := protoSignalMsgNew_hints.callees ++ [smNewTailDeallocDesc] }

private def smNewL1 : V4Fn :=
  { protoSignalMsgNew_l1 with
    blocks := protoSignalMsgNew_l1.blocks.set 72
      { protoSignalMsgNew_l1.blocks[72]! with term := .tailCall smNewTailDeallocSym 1 [3, 2, 0] } }

private theorem smNew_cc_eq :
    protoSignalMsgNew_ccTable.lookup smNewL1.cc = some protoSignalMsgNew_cc := by
  decide

private theorem smNew_hdr_ok :
    checkArm64AtomHeader signalMessageNewAtom protoSignalMsgNew_ccTable smNewHints smNewL1 = true := by
  decide +kernel

private theorem smNew_blk_s0 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 10 = true := by
  decide +kernel

private theorem smNew_blk_s1 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 10 10 = true := by
  decide +kernel

private theorem smNew_blk_s2 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 20 10 = true := by
  decide +kernel

private theorem smNew_blk_s3 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 30 10 = true := by
  decide +kernel

private theorem smNew_blk_s4 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 40 10 = true := by
  decide +kernel

private theorem smNew_blk_s5 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 50 10 = true := by
  decide +kernel

private theorem smNew_blk_s6 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 60 10 = true := by
  decide +kernel

private theorem smNew_blk_s7 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 70 10 = true := by
  decide +kernel

private theorem smNew_blk_s8 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 80 10 = true := by
  decide +kernel

private theorem smNew_blk_s9 :
    checkArm64AtomBlocksSliceNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 90 6 = true := by
  decide +kernel

private theorem smNew_atom_ok :
    checkArm64Atom signalMessageNewAtom protoSignalMsgNew_ccTable smNewHints smNewL1 = true := by
  have hlen : smNewHints.blocks.length = 96 := by decide
  have h01 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 10 10 smNew_blk_s0 smNew_blk_s1
  have h02 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 20 10 h01 smNew_blk_s2
  have h03 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 30 10 h02 smNew_blk_s3
  have h04 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 40 10 h03 smNew_blk_s4
  have h05 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 50 10 h04 smNew_blk_s5
  have h06 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 60 10 h05 smNew_blk_s6
  have h07 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 70 10 h06 smNew_blk_s7
  have h08 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 80 10 h07 smNew_blk_s8
  have h09 := checkArm64AtomBlocksSliceNoTpidr_append signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 0 90 6 h08 smNew_blk_s9
  exact checkArm64Atom_of_header_and_blocksNoTpidr signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1 smNew_cc_eq smNew_hdr_ok (hlen.symm ▸ h09)

private theorem smNew_no_tls : fnUsesTlsBase smNewL1 = false := by
  decide +kernel

private theorem smNew_no_call12 :
    smNewL1.blocks.all (fun b => b.ops.all fun
      | .call 12 _ _ => false
      | _ => true) = true := by
  decide +kernel

private theorem smNew_only_tail12 :
    smNewL1.blocks.all (fun b =>
      match b.term with
      | .tailCall sym cc _ => sym == 12 && cc == 1
      | _ => true) = true := by
  decide +kernel

section V5Env

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private def smNewSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId
  | 1 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 2 => pl.symAddr rustNoAllocShimSym
  | 3 => pl.symAddr rustAllocSym
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  | 6 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 7 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  | 8 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  | 9 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
  | 10 => pl.symAddr rustDeallocSym
  | 11 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 12 => pl.symAddr rustDeallocSym
  | _ => 0#64

private def smNewMcs (m : MallocngIface onExit pl) : Nat := smNewStackNeed m - 416

private def smNewStackOf (m : MallocngIface onExit pl) : SymId → Nat :=
  fun _ => smNewMcs m

private def serAddrV4Spec (m : MallocngIface onExit pl)
    (sretPtr sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs => match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sretPtr ∧ x1 = sPtr ∧ x2 = rPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            mallocPhysCost 36 ≤ pa ∧ mallocSlotsCost 36 ≤ sa⌝ ∗
          ptsToUninit sretPtr 24 ∗ ProtocolAddressOwn m.Block sPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block rPtr dqR rName rDev ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ProtocolAddressOwn m.Block sPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block rPtr dqR rName rDev ∗
      SerializeAddressesPost m sretPtr (serializeProtocolAddresses uuidTryParse sName sDev rName rDev) pa sa)

private def pkSerV4Spec (m : MallocngIface onExit pl)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 2
    (fun xs => match xs with
      | [x0] => ⌜x0 = pkPtr ∧ mallocPhysCost 33 ≤ pa ∧ mallocSlotsCost 33 ≤ sa⌝ ∗
          PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] => PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block r0 r1 pk.serialize ∗
          m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)
      | _ => ⌜False⌝)

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (m : MallocngIface onExit pl) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 1
    (fun xs => match xs with
      | [sz, al] =>
          ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
            mallocPhysCost sz.toNat ≤ pa ∧ mallocSlotsCost sz.toNat ≤ sa⌝ ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [p] =>
          ⌜p ≠ 0#64 ∧ p.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit p sz.toNat ∗ m.Block p sz.toNat ∗
          m.Heap (pa - mallocPhysCost sz.toNat) (sa - mallocSlotsCost sz.toNat)
      | _, _ => ⌜False⌝)

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 5 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
          ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def encLenV4Spec (ptr : BitVec 64) (dq : Dfrac) (hdr : ProtoWireSignalMessageHdr) : V4CallSpec SepProp :=
  mkV4GprSpec 6 1 1
    (fun xs => match xs with
      | [x0] => ⌜x0 = ptr ∧ protoWireSignalMessageEncodedLen hdr < 2 ^ 64⌝ ∗ ProtoWireSignalMessageAt ptr dq hdr
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 (protoWireSignalMessageEncodedLen hdr)⌝ ∗
          ProtoWireSignalMessageAt ptr dq hdr
      | _ => ⌜False⌝)

private def encVarintV4Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 1
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
          VecU8CapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ => VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private def computeMacV4Spec (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr sIkPtr rIkPtr mkPtr msgPtr : BitVec 64) (dqS dqR dqK dqM : Dfrac)
    (sIk rIk : IdentityKey) (mk : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 8 7 1
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4, x5, x6] =>
          ⌜x0 = sretPtr ∧ x1 = sIkPtr ∧ x2 = rIkPtr ∧ x3 = mkPtr ∧ x4 = 32#64 ∧
            x5 = msgPtr ∧ x6 = BitVec.ofNat 64 msg.length ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
            mkPtr.toNat + 32 ≤ 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
            msg.length < 2 ^ 58 ∧ 2 * mallocPhysCost 33 ≤ pa ∧ 2 * mallocSlotsCost 33 ≤ sa⌝ ∗
          ptsToUninit sretPtr 48 ∗ IdentityKeyAt sIkPtr dqS sIk ∗ IdentityKeyAt rIkPtr dqR rIk ∗
          ptsTo mkPtr dqK (keyToBytes32 mk) ∗ ptsTo msgPtr dqM msg ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      IdentityKeyAt sIkPtr dqS sIk ∗ IdentityKeyAt rIkPtr dqR rIk ∗
      ptsTo mkPtr dqK (keyToBytes32 mk) ∗ ptsTo msgPtr dqM msg ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsTo (sretPtr + 8#64) .full (computeMac F sIk rIk mk msg) ∗
      ptsToUninit (sretPtr + 16#64) 32 ∗
      m.Heap (computeMacPhysAfter pa) (computeMacSlotsAfter sa))

private def deallocV4Spec (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs => match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)

private def smNewExt (F : ShaCompress) (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := smNewSymAddr pl
  calls sym ccId spec :=
    (sym = 0 ∧ ccId = 1 ∧ ∃ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
      spec = serAddrV4Spec m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa) ∨
    (sym = 1 ∧ ccId = 2 ∧ ∃ pkPtr dqPk pk pa sa, spec = pkSerV4Spec m pkPtr dqPk pk pa sa) ∨
    (sym = 2 ∧ ccId = 3 ∧ spec = shimV4Spec) ∨
    (sym = 3 ∧ ccId = 4 ∧ ∃ pa sa, spec = allocV4Spec m pa sa) ∨
    (sym = 4 ∧ ccId = 5 ∧ ∃ dq srcBs, spec = memcpyV4Spec dq srcBs) ∨
    (sym = 5 ∧ ccId = 6 ∧ ∃ ptr dq hdr, spec = encLenV4Spec ptr dq hdr) ∨
    (sym = 7 ∧ ccId = 4 ∧ ∃ val vecPtr bufPtr cap bs, spec = encVarintV4Spec val vecPtr bufPtr cap bs) ∨
    (sym = 8 ∧ ccId = 8 ∧ ∃ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
      spec = computeMacV4Spec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa) ∨
    (sym = 10 ∧ ccId = 1 ∧ ∃ ptr req pa sa, spec = deallocV4Spec m ptr req pa sa)
  callsInd := fun _ _ _ => False
  callConvs := protoSignalMsgNew_ccTable

private def smNewMachEnv (ctx : SepProp) (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := smNewSymAddr pl
  calls sym ccId spec :=
    if sym = 12 then
      ccId = 1 ∧ ∃ ptr req pa sa,
        spec = ProofLib.Arm64.V4.V4CallSpec.withTailAlloca smNewL1.allocas ab (deallocV4Spec m ptr req pa sa)
    else
      (machEnvCtxAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
        (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv).calls sym ccId spec
  callsInd := fun _ _ _ => False
  callConvs := protoSignalMsgNew_ccTable

private theorem smNewExt_sound {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (callerSp : BitVec 64) :
    Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m) callerSp .sysv := by
  have halloc_stk : m.mallocStackNeed ≤ smNewMcs m := by
    unfold smNewMcs smNewStackNeed; simp only [Nat.max_def]; split <;> omega
  have hfree_stk : m.freeStackNeed ≤ smNewMcs m := by
    unfold smNewMcs smNewStackNeed; simp only [Nat.max_def]; split <;> omega
  have hser_stk : 128 + Nat.max 1104 m.mallocStackNeed ≤ smNewMcs m := by
    unfold smNewMcs smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hmac_stk : 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ smNewMcs m := by
    unfold smNewMcs smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hpk_stk : 64 + m.mallocStackNeed ≤ smNewMcs m := by
    unfold smNewMcs smNewStackNeed; simp only [Nat.max_def]; split <;> omega
  have h64_stk : 64 ≤ smNewMcs m := by unfold smNewMcs smNewStackNeed; omega
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with
    ⟨rfl, rfl, sretPtr, sPtr, rPtr, dqS, dqR, sName, rName, sDev, rDev, pa, sa, rfl⟩ |
    ⟨rfl, rfl, pkPtr, dqPk, pk, pa, sa, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, pa, sa, rfl⟩ |
    ⟨rfl, rfl, dq, srcBs, rfl⟩ |
    ⟨rfl, rfl, ptr, dq, hdr, rfl⟩ |
    ⟨rfl, rfl, val, vecPtr, bufPtr, cap, bs, rfl⟩ |
    ⟨rfl, rfl, sretPtr, sIkPtr, rIkPtr, mkPtr, msgPtr, dqS, dqR, dqK, dqM, sIk, rIk, mk, msg, pa, sa, rfl⟩ |
    ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk hser_stk (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (serialize_addresses_atom_ok m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa
        hpl rt wire hcore hcodecs hrt hm)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk (by dsimp [publicKeySerializeSpec, smNewStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl rt hcore hrt hm)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk (by dsimp [rustNoAllocShimSpec, smNewStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk halloc_stk (fun _ => Entails.rfl)
      (fun _ _ => pure_sepConj_elim_left fun ⟨h1, _, _, h4⟩ => pure_sepConj_intro_left ⟨h1, h4⟩ Entails.rfl)
      (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk (by dsimp [memcpyUninitSpec, smNewStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hmemcpy dq srcBs)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk (by dsimp [wireSignalMessageEncodedLenSpec, smNewStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (wire_signal_message_encoded_len_ctx_ok ptr dq hdr
        (Entails.trans hcodecs LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.protocolCodecsCtx_to_coreNoTryFrom))
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk (by dsimp [prostEncodeVarintCapSpec, smNewStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (prost.encode_varint_cap_ok val vecPtr bufPtr cap bs)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk hmac_stk (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (compute_mac_atom_ok F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa
        hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset)
  · cases hLk; cases hSig
    refine Entails.trans ?_ ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec
    exact FnSpecAt.ofAbiCallOk hfree_stk (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm)

private theorem smNew_lowerSound {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (smNewMachEnv ctx F m) protoSignalMsgNew_cc (smNewHints.frameSize + smNewMcs m) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 smNewHints.frameSize smNewHints.chunks ab) smNewL1 := by
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded signalMessageNewAtom smNewHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers signalMessageNewAtom.id))
  have hfree_stk : m.freeStackNeed ≤ smNewMcs m := by
    unfold smNewMcs smNewStackNeed; simp only [Nat.max_def]; split <;> omega
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_liveVeneers onExit signalMessageNewAtom pl ctx
    protoSignalMsgNew_ccTable protoSignalMsgNew_cc smNewHints smNewL1
    (smNewMachEnv ctx F m) (smNewMcs m) (fun _ => smNewMcs m)
    rfl (fun _ h => h) hcode hven smNew_atom_ok (fun _ _ => Nat.le_refl _) ?_ smNew_no_tls ?_
  · intro ab desc calleeCc sig spec _ hHasCall hDesc hCc hSig hCall
    simp only [smNewHints, protoSignalMsgNew_hints, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hDesc
    rcases hDesc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        rustNoAllocShimSym] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        rustAllocSym] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        rustDeallocSym] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa [smNewMachEnv, smNewExt, smNewSymAddr, smNewStackOf, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        machEnvCtxAtSp_fnSpecAt (ctx := ctx) (ext := smNewExt F m) (stackOf := smNewStackOf m)
          (callerSp := frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) hCc hSig hCall
    · exfalso
      rcases hHasCall with ⟨b, hb, argVars, hOp⟩
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp smNew_no_call12 b hb) _ hOp
      simp [smNewTailDeallocDesc, smNewTailDeallocSym] at h1
  · intro ab desc calleeCc sig spec _ hHasTail hDesc hCc hSig hCall
    rcases hHasTail with ⟨b, hb, argVars, hTerm⟩
    have hOnly := List.all_eq_true.mp smNew_only_tail12 b hb
    rw [hTerm] at hOnly
    simp only [Bool.and_eq_true, beq_iff_eq] at hOnly
    rcases hOnly with ⟨hSym12, _⟩
    simp only [smNewHints, protoSignalMsgNew_hints, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hDesc
    rcases hDesc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases hSym12
    simp only [smNewTailDeallocDesc, smNewTailDeallocSym, smNewMachEnv, ↓reduceIte] at hCc hSig hCall ⊢
    rcases hCall with ⟨_, ptr, req, pa, sa, rfl⟩
    cases hCc; cases hSig
    refine ⟨deallocV4Spec m ptr req pa sa, fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca]
      exact bupd_frame_r _ _
    · have hAddr : pl.resolveTarget (.sym rustDeallocSym false) 0 = pl.symAddr rustDeallocSym := by
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      rw [hAddr]
      exact FnSpecAt.ofAbiCallOk hfree_stk (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm)

private abbrev smWpBlk {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 }
    smNewL1 ab post tailPost (fun o _ => onExit o) blkId args

private theorem matchGprList_0_elim {k : List (BitVec 64) → SepProp} {F : SepProp}
    {Q : List Val → SepProp} {rets : List Val} (h : (k [] ∗ F) ⊢ Q []) :
    (ProofLib.Arm64.V5.matchGprList 0 rets k ∗ F) ⊢ Q rets := by
  cases rets with
  | nil => exact h
  | cons _ _ => exact pure_sepConj_elim_left False.elim

private theorem matchGprList_1_elim {k : List (BitVec 64) → SepProp} {F : SepProp}
    {Q : List Val → SepProp} {rets : List Val}
    (h : ∀ r0 : BitVec 64, (k [r0] ∗ F) ⊢ Q [.int .w64 r0]) :
    (ProofLib.Arm64.V5.matchGprList 1 rets k ∗ F) ⊢ Q rets := by
  rcases rets with _ | ⟨v, rest⟩
  · exact pure_sepConj_elim_left False.elim
  · rcases v with ⟨w, r0⟩ | _ | _ <;> try exact pure_sepConj_elim_left False.elim
    cases w <;> try exact pure_sepConj_elim_left False.elim
    cases rest with
    | nil => exact h r0
    | cons _ _ => exact pure_sepConj_elim_left False.elim

private theorem matchGprList_2_elim {k : List (BitVec 64) → SepProp} {F : SepProp}
    {Q : List Val → SepProp} {rets : List Val}
    (h : ∀ r0 r1 : BitVec 64, (k [r0, r1] ∗ F) ⊢ Q [.int .w64 r0, .int .w64 r1]) :
    (ProofLib.Arm64.V5.matchGprList 2 rets k ∗ F) ⊢ Q rets := by
  rcases rets with _ | ⟨v0, _ | ⟨v1, rest⟩⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w0 _ => cases w0 <;> exact pure_sepConj_elim_left False.elim
    | v128 _ => exact pure_sepConj_elim_left False.elim
    | bool _ => exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w0 r0 =>
      cases w0 <;> try exact pure_sepConj_elim_left False.elim
      cases v1 with
      | int w1 r1 =>
        cases w1 <;> try exact pure_sepConj_elim_left False.elim
        cases rest with
        | nil => exact h r0 r1
        | cons _ _ => exact pure_sepConj_elim_left False.elim
      | v128 _ => exact pure_sepConj_elim_left False.elim
      | bool _ => exact pure_sepConj_elim_left False.elim
    | v128 _ => exact pure_sepConj_elim_left False.elim
    | bool _ => exact pure_sepConj_elim_left False.elim

private theorem smNewMachEnv_hasCall {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {spec : V4CallSpec SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (hNe12 : sym ≠ 12) (hCall : (smNewExt F m).calls sym cc spec) :
    (smNewMachEnv ctx F m ab).calls sym cc spec := by
  dsimp only [smNewMachEnv]; rw [ite_eq_right hNe12]
  intro vs
  refine Entails.trans ?_ (wpProgCall_empty_entails_machCallWpAtSp (tp := 0#64) hExt sym cc vs (spec.post vs))
  exact ProofLib.Core.V5.wpProgCall_ext (A := arm64V4Arch) (P := MidProg.empty) (ext := smNewExt F m)
    (F := emp) rfl hCall (by dsimp [arm64V4Arch]; rw [sepConj_emp]; exact Entails.rfl)
    (fun _ => by dsimp [arm64V4Arch]; rw [sepConj_emp]; exact Entails.rfl)

private theorem sm_call_step {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (hNe12 : sym ≠ 12) (hCall : (smNewExt F m).calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ Frame)
    (hCont : ∀ rets, (spec.post (envGetList env argVars) rets ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := smNewMachEnv ctx F m ab) (cfg := { tlsBase := 0#64 }) (ab := ab)
    (onExit := fun o _ => onExit o) (smNewMachEnv_hasCall hExt hNe12 hCall) hPre hCont

private theorem sm_step_shim {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (hArgs : envGetList env argVars = [])
    (hCont : P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 2 3 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (Frame := P) ?_ ?_
  · rw [hArgs]; dsimp only [shimV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    rw [emp_sepConj]; exact Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [shimV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_0_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    dsimp only [List.reverse_nil, List.nil_append]; rw [emp_sepConj]; exact hCont

private theorem sm_step_serAddr {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (sretPtr sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32) (pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 sretPtr, .int .w64 sPtr, .int .w64 rPtr])
    (hBnd : sretPtr.toNat + 24 ≤ 2 ^ 64) (hPa : mallocPhysCost 36 ≤ pa) (hSa : mallocSlotsCost 36 ≤ sa)
    (hPre : P ⊢ ptsToUninit sretPtr 24 ∗ ProtocolAddressOwn m.Block sPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block rPtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
    (hCont : (ProtocolAddressOwn m.Block sPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block rPtr dqR rName rDev ∗
      SerializeAddressesPost m sretPtr (serializeProtocolAddresses uuidTryParse sName sDev rName rDev) pa sa ∗
      Frame) ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide)
    (Or.inl ⟨rfl, rfl, sretPtr, sPtr, rPtr, dqS, dqR, sName, rName, sDev, rDev, pa, sa, rfl⟩)
    (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [serAddrV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hBnd, hPa, hSa⟩ ?_; sep_perm
  · intro rets; rw [hArgs]; dsimp only [serAddrV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_0_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    dsimp only [List.reverse_nil, List.nil_append]
    refine Entails.trans ?_ hCont; sep_perm

private theorem sm_step_pkSer {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 pkPtr])
    (hPa : mallocPhysCost 33 ≤ pa) (hSa : mallocSlotsCost 33 ≤ sa)
    (hPre : P ⊢ PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa ∗ Frame)
    (hCont : ∀ rkPtr rkLen : BitVec 64,
      (PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block rkPtr rkLen pk.serialize ∗
        m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 rkLen :: .int .w64 rkPtr :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inl ⟨rfl, rfl, pkPtr, dqPk, pk, pa, sa, rfl⟩)) (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [pkSerV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨rfl, hPa, hSa⟩ ?_; sep_perm
  · intro rets; rw [hArgs]; dsimp only [pkSerV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_2_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    intro r0 r1
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine Entails.trans ?_ (hCont r0 r1); sep_perm

private theorem sm_step_alloc {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (sz pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 sz), .int .w64 1#64])
    (hSz : 1 ≤ sz) (hMax : sz ≤ MAX_MALLOC_REQ)
    (hPa : mallocPhysCost sz ≤ pa) (hSa : mallocSlotsCost sz ≤ sa)
    (hPre : P ⊢ m.Heap pa sa ∗ Frame)
    (hCont : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat + sz ≤ 2 ^ 64 →
      (ptsToUninit p sz ∗ m.Block p sz ∗ m.Heap (pa - mallocPhysCost sz) (sa - mallocSlotsCost sz) ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 p :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 3 4 argVars :: rest) env k := by
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hToNat : (BitVec.ofNat 64 sz).toNat = sz := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pa, sa, rfl⟩)))) (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    refine pure_sepConj_intro_left ?_ Entails.rfl
    rw [hToNat]; exact ⟨hSz, hMax, by decide, by show 1 ≤ sz; omega, hPa, hSa⟩
  · intro rets; rw [hArgs]; dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_1_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    intro p
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [hToNat, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hne, hbnd⟩ => ?_
    refine Entails.trans ?_ (hCont p hne hbnd); sep_perm

private theorem sm_step_memcpy {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (dst src : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length)])
    (hLen : srcBs.length < 2 ^ 64)
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hSrc : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hPre : P ⊢ ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs ∗ Frame)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 dst :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 4 5 argVars :: rest) env k := by
  have hToNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen]
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, srcBs, rfl⟩))))) (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [memcpyV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    rw [hToNat]; refine Entails.trans hPre ?_; rw [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨rfl, hDst, hSrc⟩ ?_; sep_perm
  · intro rets; rw [hArgs]; dsimp only [memcpyV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_1_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    intro r0
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have hPull : ((ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝) ∗ Frame) =
        (⌜r0 = dst⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame)) := by sep_perm
    rw [hPull]
    exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont

private theorem sm_step_encLen {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (ptr : BitVec 64) (dq : Dfrac) (hdr : ProtoWireSignalMessageHdr)
    (hArgs : envGetList env argVars = [.int .w64 ptr])
    (hLt : protoWireSignalMessageEncodedLen hdr < 2 ^ 64)
    (hPre : P ⊢ ProtoWireSignalMessageAt ptr dq hdr ∗ Frame)
    (hCont : (ProtoWireSignalMessageAt ptr dq hdr ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 (BitVec.ofNat 64 (protoWireSignalMessageEncodedLen hdr)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 5 6 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, dq, hdr, rfl⟩)))))) (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [encLenV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    exact pure_sepConj_intro_left ⟨rfl, hLt⟩ Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [encLenV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_1_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    intro r0
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun hr => by subst hr; exact hCont

private theorem sm_step_encVarint {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hArgs : envGetList env argVars = [.int .w64 val, .int .w64 vecPtr])
    (hCap : bs.length + (encodeVarint val).length ≤ cap)
    (hPre : P ⊢ VecU8CapOwn vecPtr bufPtr cap bs ∗ Frame)
    (hCont : ∀ r0 : BitVec 64, (VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 7 4 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, val, vecPtr, bufPtr, cap, bs, rfl⟩)))))))
    (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [encVarintV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    exact pure_sepConj_intro_left ⟨rfl, rfl, hCap⟩ Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [encVarintV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_1_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    intro r0
    exact hCont r0

private theorem sm_step_computeMac {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (sretPtr sIkPtr rIkPtr mkPtr msgPtr : BitVec 64) (dqS dqR dqK dqM : Dfrac)
    (sIk rIk : IdentityKey) (mk : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat)
    (hArgs : envGetList env argVars =
      [.int .w64 sretPtr, .int .w64 sIkPtr, .int .w64 rIkPtr, .int .w64 mkPtr,
       .int .w64 32#64, .int .w64 msgPtr, .int .w64 (BitVec.ofNat 64 msg.length)])
    (hSret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hMk : mkPtr.toNat + 32 ≤ 2 ^ 64)
    (hMsg : msgPtr.toNat + msg.length ≤ 2 ^ 64) (hLen : msg.length < 2 ^ 58)
    (hPa : 2 * mallocPhysCost 33 ≤ pa) (hSa : 2 * mallocSlotsCost 33 ≤ sa)
    (hPre : P ⊢ ptsToUninit sretPtr 48 ∗ IdentityKeyAt sIkPtr dqS sIk ∗ IdentityKeyAt rIkPtr dqR rIk ∗
      ptsTo mkPtr dqK (keyToBytes32 mk) ∗ ptsTo msgPtr dqM msg ∗ m.Heap pa sa ∗ Frame)
    (hCont : ∀ r0 : BitVec 64,
      (IdentityKeyAt sIkPtr dqS sIk ∗ IdentityKeyAt rIkPtr dqR rIk ∗
        ptsTo mkPtr dqK (keyToBytes32 mk) ∗ ptsTo msgPtr dqM msg ∗
        ptsToU64 sretPtr .full resultOkNeg2Word ∗
        ptsTo (sretPtr + 8#64) .full (computeMac F sIk rIk mk msg) ∗
        ptsToUninit (sretPtr + 16#64) 32 ∗
        m.Heap (computeMacPhysAfter pa) (computeMacSlotsAfter sa) ∗ Frame) ⊢
      wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 8 8 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, sretPtr, sIkPtr, rIkPtr, mkPtr, msgPtr, dqS, dqR, dqK, dqM, sIk, rIk, mk, msg, pa, sa, rfl⟩))))))))
    (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [computeMacV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSret, hMk, hMsg, hLen, hPa, hSa⟩ ?_
    sep_perm
  · intro rets; rw [hArgs]; dsimp only [computeMacV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_1_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    intro r0
    refine Entails.trans ?_ (hCont r0); sep_perm

private theorem sm_step_dealloc {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (ptr a1 a2 : BitVec 64) (req pa sa : Nat)
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 a1, .int .w64 a2])
    (hNe : ptr ≠ 0#64)
    (hPre : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ Frame)
    (hCont : (m.Heap pa sa ∗ Frame) ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call 10 1 argVars :: rest) env k := by
  refine sm_call_step hExt (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩))))))))
    (Frame := Frame) ?_ ?_
  · rw [hArgs]; dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans hPre ?_; rw [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨rfl, hNe⟩ ?_; sep_perm
  · intro rets; rw [hArgs]; dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine matchGprList_0_elim (Q := fun rs => wpOps arm64V4Arch .erased (smNewMachEnv ctx F m ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (rs.reverse ++ env) k) ?_
    dsimp only [List.reverse_nil, List.nil_append]; exact hCont

end V5Env

/-! ## 3. Core `P032` `SignalMessage::new` Proof via ProofLib V5 -/

attribute [local irreducible]
  SignalMessage.new serializeContent protoSignalCodec signalMessageNewPhysNeed

private theorem sm_new_stage1_b2_b8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (srkPtr ctPtr pqMsgPtr : BitVec 64) (dqSrk dqCt dqPq : Dfrac)
    (srk : PublicKey) (ct pqMsg : List (BitVec 8))
    (x22 x23 x24 : BitVec 64) (paA saA : Nat)
    (hct_bnd : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpq_bnd : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hpct : mallocPhysCost ct.length ≤ paA - mallocPhysCost 33)
    (hsct : mallocSlotsCost ct.length ≤ saA - mallocSlotsCost 33)
    (hppq : mallocPhysCost pqMsg.length ≤
      (if ct.length = 0 then paA - mallocPhysCost 33 else paA - mallocPhysCost 33 - mallocPhysCost ct.length))
    (hspq : mallocSlotsCost pqMsg.length ≤
      (if ct.length = 0 then saA - mallocSlotsCost 33 else saA - mallocSlotsCost 33 - mallocSlotsCost ct.length))
    (R : SepProp)
    (hCont : ∀ (rkPtr ctTmpPtr pqTmpPtr : BitVec 64) (paD saD : Nat),
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      (ct.length = 0 → ctTmpPtr = 1#64) →
      (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64) →
      (pqMsg.length = 0 → pqTmpPtr = ctPtr) →
      (pqMsg.length ≠ 0 → pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
      paD = (if pqMsg.length = 0 then
              (if ct.length = 0 then paA - mallocPhysCost 33 else paA - mallocPhysCost 33 - mallocPhysCost ct.length)
            else
              (if ct.length = 0 then paA - mallocPhysCost 33 else paA - mallocPhysCost 33 - mallocPhysCost ct.length) -
                mallocPhysCost pqMsg.length) →
      saD = (if pqMsg.length = 0 then
              (if ct.length = 0 then saA - mallocSlotsCost 33 else saA - mallocSlotsCost 33 - mallocSlotsCost ct.length)
            else
              (if ct.length = 0 then saA - mallocSlotsCost 33 else saA - mallocSlotsCost 33 - mallocSlotsCost ct.length) -
                mallocSlotsCost pqMsg.length) →
      (PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
       (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
       (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
       ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
       ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
       m.Heap paD saD ∗ R) ⊢
      smWpBlk (ctx := ctx) F m ab post tailPost 9
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 srkPtr, .int .w64 x22, .int .w64 x23,
         .int .w64 x24, .int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
         .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr,
         .int .w64 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)]) :
    ∀ (rkPtr : BitVec 64),
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      (PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
       m.Heap (paA - mallocPhysCost 33) (saA - mallocSlotsCost 33) ∗ R) ⊢
      (if (BitVec.ofNat 64 ct.length == 0#64) then
        smWpBlk (ctx := ctx) F m ab post tailPost 7
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 srkPtr, .int .w64 x22, .int .w64 x23,
           .int .w64 x24, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr]
      else
        smWpBlk (ctx := ctx) F m ab post tailPost 2
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 srkPtr, .int .w64 x22, .int .w64 x23,
           .int .w64 x24, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr]) := by
  intro rkPtr hrk_ne hrk_bnd
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPqStage : ∀ (ctTmpPtr : BitVec 64) (paC saC : Nat),
      (ct.length = 0 → ctTmpPtr = 1#64) →
      (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64) →
      paC = (if ct.length = 0 then paA - mallocPhysCost 33 else paA - mallocPhysCost 33 - mallocPhysCost ct.length) →
      saC = (if ct.length = 0 then saA - mallocSlotsCost 33 else saA - mallocSlotsCost 33 - mallocSlotsCost ct.length) →
      (PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
       (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
       ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
       ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
       m.Heap paC saC ∗ R) ⊢
      (if (BitVec.ofNat 64 pqMsg.length == 0#64) then
        smWpBlk (ctx := ctx) F m ab post tailPost 8
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 srkPtr, .int .w64 x22, .int .w64 x23,
           .int .w64 x24, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr]
      else
        smWpBlk (ctx := ctx) F m ab post tailPost 4
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 srkPtr, .int .w64 x22, .int .w64 x23,
           .int .w64 x24, .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr]) := by
    intro ctTmpPtr paC saC hct0 hctN hpaC hsaC
    by_cases hpq0 : pqMsg.length = 0
    · have hpqZ : (BitVec.ofNat 64 pqMsg.length == 0#64) = true := by simp [hpq0]
      simp only [hpqZ, ↓reduceIte]
      prog_enter; prog_steps_block
      have hC := hCont rkPtr ctTmpPtr ctPtr paC saC hrk_ne hrk_bnd hct0 hctN
        (fun _ => rfl) (fun h => absurd hpq0 h) (by simp [hpq0, hpaC]) (by simp [hpq0, hsaC])
      simp only [hpq0, ↓reduceIte] at hC ⊢
      refine Entails.trans ?_ hC; sep_perm
    · have hpqNZ : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h; rw [hpq_toNat] at ht; exact hpq0 ht
      simp only [hpqNZ, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine sm_step_shim hExt rfl ?_
      prog_steps_block
      refine sm_step_alloc hExt pqMsg.length paC saC rfl (by omega) hpqMax
        (by rw [hpaC]; exact hppq) (by rw [hsaC]; exact hspq) (by sep_cancel; exact Entails.rfl) ?_
      intro pqTmpPtr hpq_ne hpq_tbnd
      prog_steps_block
      have hneZ : (pqTmpPtr == 0#64) = false := beq_false_of_ne hpq_ne
      simp only [hneZ, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine sm_step_memcpy hExt pqTmpPtr pqMsgPtr dqPq pqMsg rfl (by omega) hpq_tbnd hpq_bnd
        (by sep_cancel; exact Entails.rfl) ?_
      prog_steps_block
      have hC := hCont rkPtr ctTmpPtr pqTmpPtr (paC - mallocPhysCost pqMsg.length)
        (saC - mallocSlotsCost pqMsg.length) hrk_ne hrk_bnd hct0 hctN
        (fun h => absurd h hpq0) (fun _ => ⟨hpq_ne, hpq_tbnd⟩) (by simp [hpq0, hpaC]) (by simp [hpq0, hsaC])
      simp only [hpq0, ↓reduceIte] at hC ⊢
      refine Entails.trans ?_ hC; sep_perm
  -- Dispatch on ct.length == 0
  by_cases hct0 : ct.length = 0
  · have hctZ : (BitVec.ofNat 64 ct.length == 0#64) = true := by simp [hct0]
    simp only [hctZ, ↓reduceIte]
    prog_enter; prog_steps_block
    have hEq := hPqStage 1#64 (paA - mallocPhysCost 33) (saA - mallocSlotsCost 33)
      (fun _ => rfl) (fun h => absurd hct0 h) (by simp [hct0]) (by simp [hct0])
    by_cases hpq0 : pqMsg.length = 0
    · have hpqZ : (BitVec.ofNat 64 pqMsg.length == 0#64) = true := by simp [hpq0]
      have hpqNeF : (BitVec.ofNat 64 pqMsg.length != 0#64) = false := by simp [hpq0]
      simp only [hpqZ, hct0, ↓reduceIte] at hEq ⊢
      simp only [hpqNeF, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ hEq
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
    · have hpqNZ : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h; rw [hpq_toNat] at ht; exact hpq0 ht
      have hpqNeT : (BitVec.ofNat 64 pqMsg.length != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have ht := congrArg BitVec.toNat h; rw [hpq_toNat] at ht; exact hpq0 ht
      simp only [hpqNZ, hct0, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      simp only [hpqNeT, ↓reduceIte]
      refine Entails.trans ?_ hEq
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  · have hctNZ : (BitVec.ofNat 64 ct.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h; rw [hct_toNat] at ht; exact hct0 ht
    simp only [hctNZ, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    refine sm_step_shim hExt rfl ?_
    prog_steps_block
    refine sm_step_alloc hExt ct.length (paA - mallocPhysCost 33) (saA - mallocSlotsCost 33) rfl
      (by omega) hctMax hpct hsct (by sep_cancel; exact Entails.rfl) ?_
    intro ctTmpPtr hct_ne hct_tbnd
    prog_steps_block
    have hneZ : (ctTmpPtr == 0#64) = false := beq_false_of_ne hct_ne
    simp only [hneZ, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine sm_step_memcpy hExt ctTmpPtr ctPtr dqCt ct rfl (by omega) hct_tbnd hct_bnd
      (by sep_cancel; exact Entails.rfl) ?_
    prog_steps_block
    have hEq := hPqStage ctTmpPtr (paA - mallocPhysCost 33 - mallocPhysCost ct.length)
      (saA - mallocSlotsCost 33 - mallocSlotsCost ct.length)
      (fun h => absurd h hct0) (fun _ => ⟨hct_ne, hct_tbnd⟩) (by simp [hct0]) (by simp [hct0])
    simp only [hct0, ↓reduceIte] at hEq
    refine Entails.trans ?_ hEq
    dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm

private theorem sm_new_stage2_b9 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (srkPtr sretPtr rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (ver : BitVec 8) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (paD saD : Nat) (addr104Res R : SepProp)
    (hab0_bnd : (ab 0).toNat + 320 ≤ 2 ^ 64)
    (hlen_max : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hpaEnc : ∀ cap, cap ≤ ct.length + pqMsg.length + 144 → mallocPhysCost cap ≤ paD)
    (hsaEnc : ∀ cap, cap ≤ ct.length + pqMsg.length + 144 → mallocSlotsCost cap ≤ saD)
    (hMat104 : ∀ (R' Q : SepProp), AtomSep.IPM.ElimUninit Q →
      (∀ (addrW0 addrW1 addrW2 : BitVec 64),
        (serializedAddrs = none → addrW0 = vecNoneNicheWord) →
        (∀ bs, serializedAddrs = some bs →
          bs.length = 36 ∧ addrW0 = 36#64 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64 ∧ addrW2 = 36#64) →
        (ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
         ptsToU64 (ab 0 + 120#64) .full addrW2 ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗ R') ⊢ Q) →
      (addr104Res ∗ R') ⊢ Q)
    (hCont : ∀ (addrW0 addrW1 addrW2 serPtr : BitVec 64) (hdr : ProtoWireSignalMessageHdr) (encLen cap : Nat),
      (serializedAddrs = none → addrW0 = vecNoneNicheWord) →
      (∀ bs, serializedAddrs = some bs →
        bs.length = 36 ∧ addrW0 = 36#64 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64 ∧ addrW2 = 36#64) →
      hdr = { ratchetKey := some ⟨33, rkPtr, 33⟩
              ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
              pqRatchet := if pqMsg.length = 0 then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
              addresses := serializedAddrs.map (fun _ => ⟨36, addrW1, 36⟩)
              counter := some counter
              previousCounter := some prevCounter } →
      encLen = protoWireSignalMessageEncodedLen hdr →
      cap = encLen + 9 →
      encLen ≤ ct.length + pqMsg.length + 135 →
      cap ≤ ct.length + pqMsg.length + 144 →
      serPtr ≠ 0#64 → serPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
       ptsToU64 (ab 0 + 120#64) .full addrW2 ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗
       ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
       ptsToU64 (ab 0 + 40#64) .full srkPtr ∗
       ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
       ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
       ProtoWireSignalMessageAt (ab 0 + 128#64) .full hdr ∗
       VecU8CapOwn (ab 0 + 240#64) serPtr cap [versionByte ver] ∗
       m.Block serPtr cap ∗
       m.Heap (paD - mallocPhysCost cap) (saD - mallocSlotsCost cap) ∗ R) ⊢
      smWpBlk (ctx := ctx) F m ab post tailPost 16
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 (BitVec.ofNat 64 cap),
         .int .w64 serPtr, .int .w64 sretPtr, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
         .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr]) :
    (addr104Res ∗
     ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToUninit (ab 0 + 128#64) 112 ∗
     ptsToUninit (ab 0 + 240#64) 24 ∗
     m.Heap paD saD ∗ R) ⊢
    smWpBlk (ctx := ctx) F m ab post tailPost 9
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 srkPtr,
       .int .w64 (prevCounter.zeroExtend 64), .int .w64 (counter.zeroExtend 64),
       .int .w64 sretPtr, .int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
       .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr,
       .int .w64 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)] := by
  have hmax58 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hSplit112 : ptsToUninit (ab 0 + 128#64) 112 ⊢
      (ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗
       ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
       ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
       ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 184#64) 8 ∗
       ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 16 ∗
       ptsToUninit (ab 0 + 216#64) 8 ∗ ptsToUninit (ab 0 + 224#64) 4 ∗
       ptsToUninit (ab 0 + 228#64) 4 ∗ ptsToUninit (ab 0 + 232#64) 4 ∗
       ptsToUninit (ab 0 + 236#64) 4) := by
    have hstep : ∀ (a : BitVec 64) (m n : Nat),
        ptsToUninit a (m + n) ⊢ ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n := fun a m n => by
      simpa using AtomSep.IPM.ptsToUninit_slice0 (Prop_ := SepProp) (base := a) (total := m + n) m (by omega)
    refine Entails.trans (hstep (ab 0 + 128#64) 8 104) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 136#64) 8 96) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 144#64) 8 88) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 152#64) 8 80) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 160#64) 8 72) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 168#64) 8 64) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 176#64) 8 56) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 184#64) 8 48) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 192#64) 8 40) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 200#64) 16 24) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 216#64) 8 16) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 224#64) 4 12) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 228#64) 4 8) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ (Entails.trans (hstep (ab 0 + 232#64) 4 4) ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hSplit24 : ptsToUninit (ab 0 + 240#64) 24 ⊢
      (ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 8 ∗ ptsToUninit (ab 0 + 256#64) 8) := by
    have h1 := AtomSep.IPM.ptsToUninit_slice0 (Prop_ := SepProp) (base := ab 0 + 240#64) (total := 24) 8 (by decide)
    have h2 := AtomSep.IPM.ptsToUninit_slice0 (Prop_ := SepProp) (base := ab 0 + 248#64) (total := 16) 8 (by decide)
    refine Entails.trans h1 ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine sepConj_mono_right _ ?_; simpa [BitVec.add_assoc] using h2
  prog_enter
  refine Entails.trans (by sep_perm : _ ⊢ addr104Res ∗ _) ?_
  refine hMat104 _ _ inferInstance fun addrW0 addrW1 addrW2 hA0 hA1 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 128#64) 112 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplit112) ?_
  prog_steps_block
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
      pqRatchet := if pqMsg.length = 0 then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
      addresses := serializedAddrs.map (fun _ => ⟨36, addrW1, 36⟩)
      counter := some counter
      previousCounter := some prevCounter }
  have hEncLe : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
    wireEncodedLen_le hdr ct.length pqMsg.length rfl rfl (by by_cases h : pqMsg.length = 0 <;> simp [hdr, h])
      (fun s hs => by cases h : serializedAddrs <;> simp [hdr, h] at hs; subst hs; rfl)
  set encLen := protoWireSignalMessageEncodedLen hdr with hEncDef
  have hEncLt64 : encLen < 2 ^ 64 := by omega
  have hCapLe : encLen + 9 ≤ ct.length + pqMsg.length + 144 := by omega
  have hCapLt63 : encLen + 9 < 2 ^ 63 := by omega
  have hOffBnd : ∀ (k sz : Nat), 0 < sz → k + sz ≤ 320 → (ab 0 + BitVec.ofNat 64 k).toNat + sz ≤ 2 ^ 64 :=
    fun k sz hsz hk => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hPackHdr :
      (ptsToU64 (ab 0 + 128#64) .full 33#64 ∗ ptsToU64 (ab 0 + 136#64) .full rkPtr ∗
       ptsToU64 (ab 0 + 144#64) .full 33#64 ∗
       ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 ct.length) ∗
       ptsToU64 (ab 0 + 160#64) .full ctTmpPtr ∗
       ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 ct.length) ∗
       ptsToU64 (ab 0 + 176#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
       ptsToU64 (ab 0 + 184#64) .full pqTmpPtr ∗
       ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
       ptsToU128 (ab 0 + 200#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
       ptsToU64 (ab 0 + 216#64) .full addrW2 ∗
       ptsToU32 (ab 0 + 224#64) .full 1#32 ∗ ptsToU32 (ab 0 + 228#64) .full counter ∗
       ptsToU32 (ab 0 + 232#64) .full 1#32 ∗ ptsToU32 (ab 0 + 236#64) .full prevCounter) ⊢
      ProtoWireSignalMessageAt (ab 0 + 128#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left (hOffBnd 128 0x70 (by decide) (by decide)) ?_
    have hRk : (ptsToU64 (ab 0 + 128#64) .full 33#64 ∗ ptsToU64 (ab 0 + 136#64) .full rkPtr ∗
        ptsToU64 (ab 0 + 144#64) .full 33#64) ⊢ OptWireVecSlotAt (ab 0 + 128#64) .full hdr.ratchetKey := by
      dsimp only [hdr, OptWireVecSlotAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨hOffBnd 128 24 (by decide) (by decide), by decide, by decide⟩ Entails.rfl
    have hCt : (ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 ct.length) ∗
        ptsToU64 (ab 0 + 160#64) .full ctTmpPtr ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 ct.length)) ⊢
        OptWireVecSlotAt (ab 0 + 152#64) .full hdr.ciphertext := by
      dsimp only [hdr, OptWireVecSlotAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨hOffBnd 152 24 (by decide) (by decide), by omega, by omega⟩ Entails.rfl
    have hPq : (ptsToU64 (ab 0 + 176#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
        ptsToU64 (ab 0 + 184#64) .full pqTmpPtr ∗
        ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 pqMsg.length)) ⊢
        OptWireVecSlotAt (ab 0 + 176#64) .full hdr.pqRatchet := by
      dsimp only [hdr]
      by_cases hpq0 : pqMsg.length = 0
      · simp only [hpq0, ↓reduceIte, OptWireVecSlotAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepExists_intro _ (leBytes64 pqTmpPtr ++ leBytes64 (BitVec.ofNat 64 0)))
        refine pure_sepConj_intro_left ⟨hOffBnd 176 24 (by decide) (by decide), by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
      · simp only [hpq0, ↓reduceIte, OptWireVecSlotAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left ⟨hOffBnd 176 24 (by decide) (by decide), by omega, by omega⟩ Entails.rfl
    have hAd : (ptsToU128 (ab 0 + 200#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
        ptsToU64 (ab 0 + 216#64) .full addrW2) ⊢
        OptWireVecSlotAt (ab 0 + 200#64) .full hdr.addresses := by
      rw [ptsToU128_eq_u64_pair]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [hdr]
      cases hS : serializedAddrs with
      | none =>
        simp only [Option.map_none, OptWireVecSlotAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hA0 hS]
        refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addrW1 ++ leBytes64 addrW2))
        refine pure_sepConj_intro_left ⟨hOffBnd 200 24 (by decide) (by decide), by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
      | some bs =>
        rcases hA1 bs hS with ⟨_, hW0, _, _, hW2⟩
        simp only [Option.map_some, OptWireVecSlotAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hW0, hW2]
        exact pure_sepConj_intro_left ⟨hOffBnd 200 24 (by decide) (by decide), by decide, by decide⟩ (by sep_perm)
    have hCtr : (ptsToU32 (ab 0 + 224#64) .full 1#32 ∗ ptsToU32 (ab 0 + 228#64) .full counter) ⊢
        OptU32WordAt (ab 0 + 224#64) .full hdr.counter := by
      dsimp only [hdr, OptU32WordAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left (hOffBnd 224 8 (by decide) (by decide)) Entails.rfl
    have hPctr : (ptsToU32 (ab 0 + 232#64) .full 1#32 ∗ ptsToU32 (ab 0 + 236#64) .full prevCounter) ⊢
        OptU32WordAt (ab 0 + 232#64) .full hdr.previousCounter := by
      dsimp only [hdr, OptU32WordAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left (hOffBnd 232 8 (by decide) (by decide)) Entails.rfl
    have hAll := sepConj_mono hRk (sepConj_mono hCt (sepConj_mono hPq (sepConj_mono hAd (sepConj_mono hCtr hPctr))))
    refine Entails.trans ?_ hAll; sep_perm
  have hTruncCtr : BitVec.truncate 32 (counter.zeroExtend 64) = counter := by bv_solve
  have hTruncPctr : BitVec.truncate 32 (prevCounter.zeroExtend 64) = prevCounter := by bv_solve
  let R9 : SepProp :=
    ptsToU64 (ab 0 + 40#64) .full srkPtr ∗
    ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
    ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
    ptsToU64 (ab 0 + 120#64) .full addrW2 ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗
    ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
    ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
    ptsToUninit (ab 0 + 240#64) 24 ∗ m.Heap paD saD ∗ R
  refine Entails.trans (Q := ProtoWireSignalMessageAt (ab 0 + 128#64) .full hdr ∗ R9) ?_
    (sm_step_encLen hExt (ab 0 + 128#64) .full hdr rfl hEncLt64 Entails.rfl ?_)
  · refine Entails.trans ?_ (sepConj_mono_left R9 hPackHdr)
    dsimp only [R9, ptsToU64, ptsToU32, ptsToU128, Val.encodeLE, Val.as64, Val.as128]; sep_perm
  rw [← hEncDef]
  prog_steps_block
  -- B9 → B10 overflow check: encLen + 1 does not overflow u64
  have hOvf1 : ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 encLen) 1#64 = false :=
    evalOvf_addU_ofNat_false encLen 1 (by omega)
  simp only [hOvf1, Bool.false_eq_true, ↓reduceIte]
  -- B10
  have hEnc1 : BitVec.ofNat 64 encLen + 1#64 = BitVec.ofNat 64 (encLen + 1) :=
    bv64_add_ofNat encLen 1 (by omega)
  have hEnc9 : BitVec.ofNat 64 encLen + 9#64 = BitVec.ofNat 64 (encLen + 9) :=
    bv64_add_ofNat encLen 9 (by omega)
  rw [hEnc1]
  prog_enter; prog_steps_block
  rw [hEnc9]
  have hUge10 : (!(BitVec.ofNat 64 (encLen + 1)).ule (BitVec.ofNat 64 (encLen + 9))) = false := by
    rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : encLen + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : encLen + 9 < 2 ^ 64)]
    simp
  simp only [hUge10, Bool.false_eq_true, ↓reduceIte]
  -- B11
  prog_enter; prog_steps_block
  have hBit63 : ((BitVec.ofNat 64 (encLen + 9) &&& (1#64 <<< 63)) == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h63 : i = 63
    · subst h63; rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hCapLt63]
    · have hsh : (1#64 <<< 63 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft]; simp [show ¬(63 ≤ i) by omega]
      rw [hsh, Bool.and_false]
  change _ ⊢ if ((BitVec.ofNat 64 (encLen + 9) &&& (1#64 <<< 63)) == 0#64) = true then _ else _
  simp only [hBit63, ↓reduceIte]
  -- B14
  dsimp only [R9]
  prog_enter; prog_steps_block
  refine sm_step_shim hExt rfl ?_
  prog_steps_block
  have hPaCap : mallocPhysCost (encLen + 9) ≤ paD := hpaEnc (encLen + 9) hCapLe
  have hSaCap : mallocSlotsCost (encLen + 9) ≤ saD := hsaEnc (encLen + 9) hCapLe
  refine sm_step_alloc hExt (encLen + 9) paD saD rfl (by omega) (by omega)
    hPaCap hSaCap (by sep_cancel; exact Entails.rfl) ?_
  intro serPtr hSerNe hSerBnd
  prog_steps_block
  have hSerZ : (serPtr == 0#64) = false := beq_false_of_ne hSerNe
  simp only [hSerZ, Bool.false_eq_true, ↓reduceIte]
  -- B15
  have hSerSplit : ptsToUninit serPtr (encLen + 9) ⊢
      (ptsToUninit serPtr 1 ∗ ptsToUninit (serPtr + 1#64) (encLen + 8)) := by
    simpa using AtomSep.IPM.ptsToUninit_slice0 (Prop_ := SepProp) (base := serPtr) (total := encLen + 9) 1 (by omega)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 240#64) 24 ∗ ptsToUninit serPtr (encLen + 9) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit24 (sepConj_mono_left _ hSerSplit)) ?_
  prog_enter; prog_steps_block
  refine sm_step_encLen hExt (ab 0 + 128#64) .full hdr rfl hEncLt64 (by sep_cancel; exact Entails.rfl) ?_
  rw [← hEncDef]
  prog_steps_block
  have hUleMax : ((0x7ffffffffffffffe#64 : BitVec 64).ule (BitVec.ofNat 64 encLen)) = false := by
    rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : encLen < 2 ^ 64)]
    exact decide_eq_false (by omega)
  change _ ⊢ if ((0x7ffffffffffffffe#64 : BitVec 64).ule (BitVec.ofNat 64 encLen) && _) = true then _ else _
  simp only [hUleMax, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Pack VecU8CapOwn (ab 0 + 240) serPtr (encLen + 9) [versionByte ver]
  have hVecPack :
      (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (encLen + 9)) ∗
       ptsToU64 (ab 0 + 248#64) .full serPtr ∗
       ptsToU64 (ab 0 + 256#64) .full 1#64 ∗
       ptsTo serPtr .full [versionByte ver] ∗
       ptsToUninit (serPtr + 1#64) (encLen + 8)) ⊢
      VecU8CapOwn (ab 0 + 240#64) serPtr (encLen + 9) [versionByte ver] := by
    unfold VecU8CapOwn
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd,
      show encLen + 9 - 1 = encLen + 8 by omega]
    exact pure_sepConj_intro_left ⟨hOffBnd 240 24 (by decide) (by decide), by omega, by omega, hCapLt63, hSerNe, hSerBnd⟩
      Entails.rfl
  have hC := hCont addrW0 addrW1 addrW2 serPtr hdr encLen (encLen + 9) hA0 hA1 rfl hEncDef rfl
    hEncLe hCapLe hSerNe hSerBnd
  let R16 : SepProp :=
    ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
    ptsToU64 (ab 0 + 120#64) .full addrW2 ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗
    ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
    ptsToU64 (ab 0 + 40#64) .full srkPtr ∗
    ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
    ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
    ProtoWireSignalMessageAt (ab 0 + 128#64) .full hdr ∗
    m.Block serPtr (encLen + 9) ∗
    m.Heap (paD - mallocPhysCost (encLen + 9)) (saD - mallocSlotsCost (encLen + 9)) ∗ R
  refine Entails.trans ?_ (Entails.trans (sepConj_mono_left R16 hVecPack) (Entails.trans (by dsimp only [R16]; sep_perm) hC))
  rw [version_byte_trunc]
  dsimp only [R16, ptsToU64, ptsToU32, Val.encodeLE, Val.as64]; sep_perm

private theorem bv64_sub_ne_zero (cap len : Nat) (hcap : cap < 2 ^ 63) (hlt : len < cap) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 len == 0#64) = false := by
  rw [bv64_sub_ofNat cap len hcap (by omega), beq_eq_false_iff_ne]
  intro h; have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  change cap - len = 0 at ht; omega

private theorem bv64_copy_fit_check (cap len n : Nat) (hcap : cap < 2 ^ 63) (hle : len + n ≤ cap) :
    ((BitVec.ofNat 64 cap - BitVec.ofNat 64 len).ule (BitVec.ofNat 64 n) &&
      !(BitVec.ofNat 64 n - (BitVec.ofNat 64 cap - BitVec.ofNat 64 len) == 0#64)) = false := by
  rw [bv64_sub_ofNat cap len hcap (by omega)]
  by_cases heq : n = cap - len
  · subst heq; simp
  · rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [show ¬(cap - len ≤ n) by omega]

private theorem bv64_buf_slice_bnd (buf : BitVec 64) (cap len n : Nat)
    (hcap : cap < 2 ^ 63) (hbnd : buf.toNat + cap ≤ 2 ^ 64) (hle : len + n ≤ cap) :
    (buf + BitVec.ofNat 64 len).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; have := (buf + BitVec.ofNat 64 len).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : buf.toNat + len < 2 ^ 64)]
    omega

private theorem sm_new_stage3a_b16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (serPtr sretPtr rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (encLen cap : Nat) (R : SepProp)
    (hcap_eq : cap = encLen + 9) (hcap63 : cap < 2 ^ 63)
    (hct_le : 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length) ≤ 1 + encLen)
    (hrk_bnd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct_bnd : ct.length ≠ 0 → ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hCont : ∀ (bs10 : List (BitVec 8)),
      bs10 = [versionByte ver] ++ [10#8] ++ encodeVarint 33#64 ++ srk.serialize ++
             [16#8] ++ encodeVarint (counter.zeroExtend 64) ++
             [24#8] ++ encodeVarint (prevCounter.zeroExtend 64) ++
             [34#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct →
      bs10.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
        optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length) →
      (ptsTo rkPtr .full srk.serialize ∗
       (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct) ∗
       ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
       ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
       ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
       VecU8CapOwn (ab 0 + 240#64) serPtr cap bs10 ∗ R) ⊢
      smWpBlk (ctx := ctx) F m ab post tailPost 27
        [.int .w64 (BitVec.ofNat 64 ct.length),
         .int .w64 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length),
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs10.length),
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
         .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr]) :
    (ptsTo rkPtr .full srk.serialize ∗
     (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct) ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
     VecU8CapOwn (ab 0 + 240#64) serPtr cap [versionByte ver] ∗ R) ⊢
    smWpBlk (ctx := ctx) F m ab post tailPost 16
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 serPtr, .int .w64 sretPtr, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
       .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr] := by
  have hsrk_len : srk.serialize.length = 33 := by simp [PublicKey.serialize]
  have hv33 : (encodeVarint 33#64).length = varintLen 33#64 := spqrProto_encodeVarint_length 33#64
  have hvCtr : (encodeVarint (counter.zeroExtend 64)).length = varintLen (counter.zeroExtend 64) :=
    spqrProto_encodeVarint_length _
  have hvPctr : (encodeVarint (prevCounter.zeroExtend 64)).length = varintLen (prevCounter.zeroExtend 64) :=
    spqrProto_encodeVarint_length _
  have hvCt : (encodeVarint (BitVec.ofNat 64 ct.length)).length = varintLen (BitVec.ofNat 64 ct.length) :=
    spqrProto_encodeVarint_length _
  have hlen1 : optBytesFieldLen (some 33) = 1 + varintLen 33#64 + 33 := rfl
  have hlen2 : optU32FieldLen (some counter) = 1 + varintLen (counter.zeroExtend 64) := rfl
  have hlen3 : optU32FieldLen (some prevCounter) = 1 + varintLen (prevCounter.zeroExtend 64) := rfl
  have hlen4 : optBytesFieldLen (some ct.length) = 1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length := rfl
  -- B16 → B17 → B18
  prog_enter; prog_steps_block
  rw [bv64_sub_ne_zero cap 1 hcap63 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  -- B18: push 10#8 (ratchet_key tag) + encode_varint 33
  set bs0 : List (BitVec 8) := [versionByte ver]
  have hLen0 : bs0.length = 1 := rfl
  refine Entails.trans (by sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 240#64) serPtr cap bs0 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ cap bs0 (by omega))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv240, _, hSerNe, hSerBnd⟩ => ?_
  simp only [hLen0, BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  set bs1 : List (BitVec 8) := bs0 ++ [10#8]
  have hLen1 : bs1.length = 2 := rfl
  have hClose1 := vecU8CapOwn_close_push1 (ab 0 + 240#64) serPtr cap bs0 10#8 hv240 (by omega) hcap63 hSerNe hSerBnd
  simp only [hLen0, BitVec.add_assoc, BitVec.reduceAdd] at hClose1
  refine Entails.trans (by
    dsimp only [ptsToU64, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 248#64) .full serPtr ∗ ptsToU64 (ab 0 + 256#64) .full 2#64 ∗
      ptsTo serPtr .full bs0 ∗ ptsTo (serPtr + 1#64) .full [10#8] ∗
      ptsToUninit (serPtr + 2#64) (cap - 2)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hClose1) ?_
  refine sm_step_encVarint hExt 33#64 (ab 0 + 240#64) serPtr cap bs1
    (by simp only [envGetList]; rfl)
    (by rw [hLen1, hv33]; omega) (by sep_cancel; exact Entails.rfl) ?_
  intro _
  set bs2 : List (BitVec 8) := bs1 ++ encodeVarint 33#64
  have hLen2 : bs2.length = 3 := by simp [bs2, bs1, bs0, hv33]; decide +kernel
  have hv33_1 : varintLen 33#64 = 1 := by decide +kernel
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ cap 33 bs2 (by omega))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  simp only [hLen2, BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [bv64_copy_fit_check cap 3 33 hcap63 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B19 → B20 (memcpy 33B ratchetKey)
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  refine sm_step_memcpy hExt (serPtr + 3#64) rkPtr .full srk.serialize
    (by simp only [envGetList, hsrk_len]; rfl) (by omega)
    (by rw [hsrk_len]; exact bv64_buf_slice_bnd serPtr cap 3 33 hcap63 hSerBnd (by omega))
    (by rw [hsrk_len]; exact hrk_bnd)
    (by rw [hsrk_len]; sep_cancel; exact Entails.rfl) ?_
  prog_steps_block
  set bs3 : List (BitVec 8) := bs2 ++ srk.serialize
  have hLen3 : bs3.length = 1 + optBytesFieldLen (some 33) := by simp [bs3, hLen2, hsrk_len, hlen1, hv33_1]
  have hLen3_36 : bs3.length = 36 := by simp [bs3, hLen2, hsrk_len]
  have hClose3 := vecU8CapOwn_close_copy (ab 0 + 240#64) serPtr cap bs2 srk.serialize hv240
    (by omega) (by omega) hcap63 hSerNe hSerBnd
  simp only [hLen2, hsrk_len, BitVec.add_assoc, BitVec.reduceAdd] at hClose3
  -- B21 → B22 (push 16#8 + encode_varint counter)
  prog_enter; prog_steps_block
  rw [bv64_sub_ne_zero cap 36 hcap63 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by
    dsimp only [ptsToU64, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 248#64) .full serPtr ∗
      ptsToU64 (ab 0 + 256#64) .full 36#64 ∗
      ptsTo serPtr .full bs2 ∗ ptsTo (serPtr + 3#64) .full srk.serialize ∗
      ptsToUninit (serPtr + 36#64) (cap - 36)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans hClose3 (vecU8CapOwn_open_push1 _ _ cap bs3 (by omega)))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  simp only [hLen3_36, BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  set bs4 : List (BitVec 8) := bs3 ++ [16#8]
  have hLen4 : bs4.length = 37 := by simp [bs4, hLen3_36]
  have hClose4 := vecU8CapOwn_close_push1 (ab 0 + 240#64) serPtr cap bs3 16#8 hv240 (by omega) hcap63 hSerNe hSerBnd
  simp only [hLen3_36, BitVec.add_assoc, BitVec.reduceAdd] at hClose4
  refine Entails.trans (by
    dsimp only [ptsToU64, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 248#64) .full serPtr ∗
      ptsToU64 (ab 0 + 256#64) .full 37#64 ∗
      ptsTo serPtr .full bs3 ∗ ptsTo (serPtr + 36#64) .full [16#8] ∗
      ptsToUninit (serPtr + 37#64) (cap - 37)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hClose4) ?_
  refine sm_step_encVarint hExt (counter.zeroExtend 64) (ab 0 + 240#64) serPtr cap bs4
    (by simp only [envGetList]; rfl)
    (by rw [hLen4, hvCtr]; omega) (by sep_cancel; exact Entails.rfl) ?_
  intro _
  set bs5 : List (BitVec 8) := bs4 ++ encodeVarint (counter.zeroExtend 64)
  have hLen5 : bs5.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) := by
    simp [bs5, hLen4, hvCtr, hlen2]; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ cap bs5 (by omega))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [bv64_sub_ne_zero cap bs5.length hcap63 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B23: push 24#8 + encode_varint prevCounter
  prog_enter; prog_steps_block
  rw [bv64_add_ofNat bs5.length 1 (by omega)]
  set bs6 : List (BitVec 8) := bs5 ++ [24#8]
  have hLen6 : bs6.length = bs5.length + 1 := by simp [bs6]
  have hClose6 := vecU8CapOwn_close_push1 (ab 0 + 240#64) serPtr cap bs5 24#8 hv240 (by omega) hcap63 hSerNe hSerBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hClose6
  refine Entails.trans (by
    dsimp only [ptsToU64, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 248#64) .full serPtr ∗
      ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 (bs5.length + 1)) ∗
      ptsTo serPtr .full bs5 ∗ ptsTo (serPtr + BitVec.ofNat 64 bs5.length) .full [24#8] ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 (bs5.length + 1)) (cap - (bs5.length + 1))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hClose6) ?_
  refine sm_step_encVarint hExt (prevCounter.zeroExtend 64) (ab 0 + 240#64) serPtr cap bs6
    (by simp only [envGetList]; rfl)
    (by rw [hLen6, hLen5, hvPctr]; omega) (by sep_cancel; exact Entails.rfl) ?_
  intro _
  set bs7 : List (BitVec 8) := bs6 ++ encodeVarint (prevCounter.zeroExtend 64)
  have hLen7 : bs7.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) := by
    simp [bs7, hLen6, hLen5, hvPctr, hlen3]; omega
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ cap bs7 (by omega))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [bv64_sub_ne_zero cap bs7.length hcap63 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B24: push 34#8 + encode_varint ct.length
  prog_enter; prog_steps_block
  rw [bv64_add_ofNat bs7.length 1 (by omega)]
  set bs8 : List (BitVec 8) := bs7 ++ [34#8]
  have hLen8 : bs8.length = bs7.length + 1 := by simp [bs8]
  have hClose8 := vecU8CapOwn_close_push1 (ab 0 + 240#64) serPtr cap bs7 34#8 hv240 (by omega) hcap63 hSerNe hSerBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hClose8
  refine Entails.trans (by
    dsimp only [ptsToU64, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 248#64) .full serPtr ∗
      ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 (bs7.length + 1)) ∗
      ptsTo serPtr .full bs7 ∗ ptsTo (serPtr + BitVec.ofNat 64 bs7.length) .full [34#8] ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 (bs7.length + 1)) (cap - (bs7.length + 1))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hClose8) ?_
  refine sm_step_encVarint hExt (BitVec.ofNat 64 ct.length) (ab 0 + 240#64) serPtr cap bs8
    (by simp only [envGetList]; rfl)
    (by rw [hLen8, hLen7, hvCt]; omega) (by sep_cancel; exact Entails.rfl) ?_
  intro _
  set bs9 : List (BitVec 8) := bs8 ++ encodeVarint (BitVec.ofNat 64 ct.length)
  have hLen9 : bs9.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) + 1 + varintLen (BitVec.ofNat 64 ct.length) := by
    simp [bs9, hLen8, hLen7, hvCt]
  refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ cap ct.length bs9 (by omega))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [bv64_copy_fit_check cap bs9.length ct.length hcap63 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B25: ct.length == 0 → B27 directly, else B26 (memcpy ct) → B27
  prog_enter; prog_steps_block
  set bs10 : List (BitVec 8) := bs9 ++ ct
  have hBs10Eq : bs10 = [versionByte ver] ++ [10#8] ++ encodeVarint 33#64 ++ srk.serialize ++
      [16#8] ++ encodeVarint (counter.zeroExtend 64) ++
      [24#8] ++ encodeVarint (prevCounter.zeroExtend 64) ++
      [34#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct := by
    simp [bs10, bs9, bs8, bs7, bs6, bs5, bs4, bs3, bs2, bs1, bs0, List.append_assoc]
  have hLen10 : bs10.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length) := by
    simp [bs10, hLen9, hlen4]; omega
  have hC := hCont bs10 hBs10Eq hLen10
  by_cases hct0 : ct.length = 0
  · have hctNil : ct = [] := List.eq_nil_of_length_eq_zero hct0
    have hctZ : (BitVec.ofNat 64 ct.length == 0#64) = true := by simp [hct0]
    simp only [hctZ, ↓reduceIte]
    have hBs10Nil : bs10 = bs9 := by simp [bs10, hctNil]
    have hClose10 : (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 248#64) .full serPtr ∗
        ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 bs9.length) ∗
        ptsTo serPtr .full bs9 ∗ ptsToUninit (serPtr + BitVec.ofNat 64 bs9.length) 0 ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 (bs9.length + 0)) (cap - (bs9.length + 0))) ⊢
        VecU8CapOwn (ab 0 + 240#64) serPtr cap bs10 := by
      rw [hBs10Nil]; unfold VecU8CapOwn
      simp only [Nat.add_zero]
      have hM0 := (@ptsToUninit_add (serPtr + BitVec.ofNat 64 bs9.length) 0 (cap - bs9.length) (by omega)).symm
      simp only [Nat.zero_add, BitVec.add_zero] at hM0
      refine pure_sepConj_intro_left ⟨hv240, by omega, by omega, hcap63, hSerNe, hSerBnd⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (serPtr + BitVec.ofNat 64 bs9.length) 0 ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 bs9.length) (cap - bs9.length)) ∗ _) ?_
      rw [hM0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    simp only [hct0, ↓reduceIte] at hC ⊢
    rw [show bs10.length = bs9.length by rw [hBs10Nil]] at hC
    let F10 := ptsTo rkPtr .full srk.serialize ∗ emp ∗
      ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
      ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗ R
    refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F10 hClose10) (Entails.trans (by dsimp only [F10]; sep_perm) hC))
    dsimp only [F10, ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  · have hctNZ : (BitVec.ofNat 64 ct.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hct0 ht
    simp only [hctNZ, Bool.false_eq_true, ↓reduceIte]
    simp only [hct0, ↓reduceIte] at hC ⊢
    prog_enter; prog_steps_block
    refine sm_step_memcpy hExt (serPtr + BitVec.ofNat 64 bs9.length) ctTmpPtr .full ct rfl (by omega)
      (bv64_buf_slice_bnd serPtr cap bs9.length ct.length hcap63 hSerBnd (by omega)) (hct_bnd hct0)
      (by sep_cancel; exact Entails.rfl) ?_
    prog_steps_block
    rw [bv64_add_ofNat bs9.length ct.length (by omega)]
    have hClose10 := vecU8CapOwn_close_copy (ab 0 + 240#64) serPtr cap bs9 ct hv240
      (by omega) (by omega) hcap63 hSerNe hSerBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hClose10
    rw [show bs9.length + ct.length = bs10.length by simp [bs10]] at hClose10 ⊢
    let F10 := ptsTo rkPtr .full srk.serialize ∗ ptsTo ctTmpPtr .full ct ∗
      ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
      ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗ R
    refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F10 hClose10) (Entails.trans (by dsimp only [F10]; sep_perm) hC))
    dsimp only [F10, ptsToU64, Val.encodeLE, Val.as64]; sep_perm

private theorem sm_serializeContent_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8)))
    (haddr36 : ∀ bs, serializedAddrs = some bs → bs.length = 36) :
    ([versionByte ver] ++ [10#8] ++ encodeVarint 33#64 ++ srk.serialize ++
      [16#8] ++ encodeVarint (counter.zeroExtend 64) ++
      [24#8] ++ encodeVarint (prevCounter.zeroExtend 64) ++
      [34#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct) ++
      (if pqMsg.length = 0 then [] else [42#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg) ++
      serializedAddrs.elim [] (fun bs => [50#8] ++ encodeVarint 36#64 ++ bs) =
    serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs := by
  have hsrk_len : srk.serialize.length = 33 := by simp [PublicKey.serialize]
  have hf1 : encodeBytesField 1 (some srk.serialize) = [10#8] ++ encodeVarint 33#64 ++ srk.serialize := by
    rw [encodeBytesField_eq_spqr rfl, hsrk_len]; rfl
  have hf2 : encodeUint32Field 2 (some counter) = [16#8] ++ encodeVarint (counter.zeroExtend 64) := by
    rw [encodeUint32Field_eq_spqr rfl]; rfl
  have hf3 : encodeUint32Field 3 (some prevCounter) = [24#8] ++ encodeVarint (prevCounter.zeroExtend 64) := by
    rw [encodeUint32Field_eq_spqr rfl]; rfl
  have hf4 : encodeBytesField 4 (some ct) = [34#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct := by
    rw [encodeBytesField_eq_spqr rfl]; rfl
  have hf5 : encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg) =
      (if pqMsg.length = 0 then [] else [42#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg) := by
    cases pqMsg with
    | nil => simp [encodeBytesField]
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_one_ne_zero]
      rw [encodeBytesField_eq_spqr rfl]; rfl
  have hf6 : encodeBytesField 6 serializedAddrs =
      serializedAddrs.elim [] (fun bs => [50#8] ++ encodeVarint 36#64 ++ bs) := by
    cases ha : serializedAddrs with
    | none => simp [encodeBytesField]
    | some bs =>
      have h36 := haddr36 bs ha
      rw [encodeBytesField_eq_spqr rfl, h36]; rfl
  unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
  dsimp only
  rw [hf1, hf2, hf3, hf4, hf5, hf6]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem sm_new_stage3b_b27 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (serPtr sretPtr rkPtr ctTmpPtr pqTmpPtr addrW1 : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (bs10 : List (BitVec 8)) (encLen cap : Nat) (R : SepProp)
    (hcap_eq : cap = encLen + 9) (hcap63 : cap < 2 ^ 63)
    (hpq_le63 : pqMsg.length < 2 ^ 63)
    (hbs10_eq : bs10 = [versionByte ver] ++ [10#8] ++ encodeVarint 33#64 ++ srk.serialize ++
      [16#8] ++ encodeVarint (counter.zeroExtend 64) ++
      [24#8] ++ encodeVarint (prevCounter.zeroExtend 64) ++
      [34#8] ++ encodeVarint (BitVec.ofNat 64 ct.length) ++ ct)
    (hbs10_len : bs10.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length))
    (hencLen_eq : encLen = optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length) +
      optBytesFieldLen (if pqMsg.length = 0 then none else some pqMsg.length) +
      optBytesFieldLen (serializedAddrs.map fun _ => 36))
    (hpq_bnd : pqMsg.length ≠ 0 → pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (haddr_info : ∀ bs, serializedAddrs = some bs →
      bs.length = 36 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64)
    (hCont : ∀ (contentBs : List (BitVec 8)),
      contentBs = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs →
      contentBs.length = 1 + encLen →
      ((if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg) ∗
       ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
       ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
       ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
       OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
       optAddrBufOwn m.Block addrW1 serializedAddrs ∗
       VecU8CapOwn (ab 0 + 240#64) serPtr cap contentBs ∗ R) ⊢
      smWpBlk (ctx := ctx) F m ab post tailPost 39
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 32#64,
         .int .w64 (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord),
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 contentBs.length),
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
         .int .w64 33#64]) :
    ((if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg) ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
     ptsToU64 (ab 0 + 72#64) .full 32#64 ∗
     OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
     optAddrBufOwn m.Block addrW1 serializedAddrs ∗
     VecU8CapOwn (ab 0 + 240#64) serPtr cap bs10 ∗ R) ⊢
    smWpBlk (ctx := ctx) F m ab post tailPost 27
      [.int .w64 (BitVec.ofNat 64 ct.length),
       .int .w64 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length),
       .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs10.length),
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
       .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr] := by
  have hvPq : (encodeVarint (BitVec.ofNat 64 pqMsg.length)).length = varintLen (BitVec.ofNat 64 pqMsg.length) :=
    spqrProto_encodeVarint_length _
  have hv36 : (encodeVarint 36#64).length = 1 := by decide +kernel
  have hv36_len : varintLen 36#64 = 1 := by decide +kernel
  set bsPq : List (BitVec 8) :=
    bs10 ++ (if pqMsg.length = 0 then [] else [42#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg)
  have hLenPq : bsPq.length = 1 + optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
      optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length) +
      optBytesFieldLen (if pqMsg.length = 0 then none else some pqMsg.length) := by
    by_cases hp0 : pqMsg.length = 0
    · simp [bsPq, hp0, hbs10_len, optBytesFieldLen]
    · simp only [bsPq, hp0, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
        hbs10_len, hvPq, optBytesFieldLen]
  set contentBs : List (BitVec 8) :=
    bsPq ++ serializedAddrs.elim [] (fun bs => [50#8] ++ encodeVarint 36#64 ++ bs)
  have hContentEq : contentBs = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs := by
    dsimp only [contentBs, bsPq]; rw [hbs10_eq]
    exact sm_serializeContent_eq ver srk counter prevCounter ct pqMsg serializedAddrs (fun bs h => (haddr_info bs h).1)
  have hContentLen : contentBs.length = 1 + encLen := by
    cases ha : serializedAddrs with
    | none =>
      simp only [contentBs, ha, Option.elim_none, List.append_nil, hLenPq, hencLen_eq,
        Option.map_none, optBytesFieldLen]; omega
    | some ab_ =>
      have h36 := (haddr_info ab_ ha).1
      simp only [contentBs, ha, Option.elim_some, List.length_append, List.length_cons, List.length_nil,
        hLenPq, hv36, h36, hencLen_eq, Option.map_some, optBytesFieldLen, hv36_len]; omega
  have hC := hCont contentBs hContentEq hContentLen
  -- Shared suffix for B35 (when serializedAddrs = some ab_)
  have hDoB35 : ∀ (ab_ : List (BitVec 8)), serializedAddrs = some ab_ →
      ((if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg) ∗
       ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
       ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
       ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
       OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) ∗
       ptsTo addrW1 .full ab_ ∗ m.Block addrW1 36 ∗
       VecU8CapOwn (ab 0 + 240#64) serPtr cap bsPq ∗ R) ⊢
      smWpBlk (ctx := ctx) F m ab post tailPost 35
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 32#64, .int .w64 36#64,
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bsPq.length),
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
         .int .w64 33#64] := by
    intro ab_ ha
    obtain ⟨hab36, haw1_ne, haw1_bnd⟩ := haddr_info ab_ ha
    have hBsPqLt : bsPq.length + 38 ≤ cap := by
      have : contentBs.length = bsPq.length + 38 := by
        simp [contentBs, ha, hv36, hab36]
      omega
    -- Open OptWireVecSlotAt (ab 0 + 200) + VecU8CapOwn (ab 0 + 240)
    refine Entails.trans (by sep_perm : _ ⊢ OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) ∗
      VecU8CapOwn (ab 0 + 240#64) serPtr cap bsPq ∗ _) ?_
    unfold OptWireVecSlotAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hSlot200 => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 240#64) serPtr cap bsPq ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ cap bsPq (by omega))) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hv240, _, hSerNe, hSerBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter; prog_steps_block
    rw [bv64_sub_ne_zero cap bsPq.length hcap63 (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- B36: push 50#8 + encode_varint 36#64
    prog_enter; prog_steps_block
    rw [bv64_add_ofNat bsPq.length 1 (by omega)]
    set bsA1 : List (BitVec 8) := bsPq ++ [50#8]
    have hLenA1 : bsA1.length = bsPq.length + 1 := by simp [bsA1]
    have hCloseA1 := vecU8CapOwn_close_push1 (ab 0 + 240#64) serPtr cap bsPq 50#8 hv240 (by omega) hcap63 hSerNe hSerBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hCloseA1
    refine Entails.trans (by
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]
      sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 248#64) .full serPtr ∗
        ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 (bsPq.length + 1)) ∗
        ptsTo serPtr .full bsPq ∗ ptsTo (serPtr + BitVec.ofNat 64 bsPq.length) .full [50#8] ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 (bsPq.length + 1)) (cap - (bsPq.length + 1))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hCloseA1) ?_
    refine sm_step_encVarint hExt 36#64 (ab 0 + 240#64) serPtr cap bsA1
      (by simp only [envGetList]; rfl) (by rw [hLenA1, hv36]; omega)
      (by sep_cancel; exact Entails.rfl) ?_
    intro _
    set bsA2 : List (BitVec 8) := bsA1 ++ encodeVarint 36#64
    have hLenA2 : bsA2.length = bsPq.length + 2 := by simp [bsA2, hLenA1, hv36]
    refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ cap 36 bsA2 (by omega))) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    rw [bv64_copy_fit_check cap bsA2.length 36 hcap63 (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- B37 → B38 (memcpy 36B serializedAddrs) → B39
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    refine sm_step_memcpy hExt (serPtr + BitVec.ofNat 64 bsA2.length) addrW1 .full ab_
      (by simp only [envGetList, hab36]; rfl) (by omega)
      (by rw [hab36]; exact bv64_buf_slice_bnd serPtr cap bsA2.length 36 hcap63 hSerBnd (by omega))
      (by rw [hab36]; exact haw1_bnd)
      (by rw [hab36]; sep_cancel; exact Entails.rfl) ?_
    prog_steps_block
    rw [bv64_add_ofNat bsA2.length 36 (by omega)]
    have hCloseA3 := vecU8CapOwn_close_copy (ab 0 + 240#64) serPtr cap bsA2 ab_ hv240
      (by omega) (by omega) hcap63 hSerNe hSerBnd
    simp only [hab36, BitVec.add_assoc, BitVec.reduceAdd] at hCloseA3
    have hBsA3Eq : bsA2 ++ ab_ = contentBs := by
      simp [bsA2, bsA1, contentBs, ha, List.append_assoc]
    have hBsA3Len : bsA2.length + 36 = contentBs.length := by
      have := congrArg List.length hBsA3Eq; simpa [List.length_append, hab36] using this
    rw [hBsA3Eq, hBsA3Len] at hCloseA3
    simp only [hBsA3Len]
    have hRepack200 : (ptsToU64 (ab 0 + 200#64) .full 36#64 ∗ ptsToU64 (ab 0 + 208#64) .full addrW1 ∗
        ptsToU64 (ab 0 + 216#64) .full 36#64) ⊢
        OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) := by
      unfold OptWireVecSlotAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left hSlot200 Entails.rfl
    simp only [ha, Option.map_some, Option.isSome_some, ↓reduceIte, optAddrBufOwn] at hC
    let FA := (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg) ∗
      ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗ ptsTo addrW1 .full ab_ ∗ m.Block addrW1 36 ∗ R
    refine Entails.trans ?_
      (Entails.trans (sepConj_mono hCloseA3 (sepConj_mono_left FA hRepack200))
        (Entails.trans (by dsimp only [FA]; sep_perm) hC))
    dsimp only [FA, ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  -- Enter B27
  prog_enter; prog_steps_block
  by_cases hp0 : pqMsg.length = 0
  · -- pqMsg.length = 0: B27 → B34 → (B39 if none, B35 if some)
    simp only [hp0, ↓reduceIte]
    have hNicheAdd1 : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
    simp only [hNicheAdd1, ↓reduceIte]
    have hBsPqEq : bsPq = bs10 := by simp [bsPq, hp0]
    cases ha : serializedAddrs with
    | none =>
      simp only [ha, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optAddrBufOwn] at hC ⊢
      refine Entails.trans (by sep_perm : _ ⊢ OptWireVecSlotAt (ab 0 + 200#64) .full none ∗ _) ?_
      unfold OptWireVecSlotAt
      rw [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun tail => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hT => ?_
      prog_enter; prog_steps_block
      simp only [hNicheAdd1, ↓reduceIte]
      have hCntEq : contentBs = bs10 := by simp [contentBs, ha, hBsPqEq]
      rw [hCntEq] at hC
      simp only [hp0, ↓reduceIte] at hC
      have hRepack200 : (ptsToU64 (ab 0 + 200#64) .full vecNoneNicheWord ∗
          ptsTo (ab 0 + 200#64 + 8#64) .full tail) ⊢
          OptWireVecSlotAt (ab 0 + 200#64) .full none := by
        unfold OptWireVecSlotAt
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hT Entails.rfl
      let F0 := ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗ VecU8CapOwn (ab 0 + 240#64) serPtr cap bs10 ∗ R
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F0 hRepack200) (Entails.trans (by dsimp only [F0]; sep_perm) hC))
      dsimp only [F0, ptsToU64, Val.encodeLE, Val.as64]; sep_perm
    | some ab_ =>
      simp only [Option.map_some, optAddrBufOwn]
      refine Entails.trans (by sep_perm : _ ⊢ OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) ∗ _) ?_
      unfold OptWireVecSlotAt
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hS => ?_
      prog_enter; prog_steps_block
      have hB := hDoB35 ab_ ha
      simp only [hp0, ↓reduceIte] at hB
      rw [hBsPqEq] at hB
      have hRepack200 : (ptsToU64 (ab 0 + 200#64) .full 36#64 ∗ ptsToU64 (ab 0 + 200#64 + 8#64) .full addrW1 ∗
          ptsToU64 (ab 0 + 200#64 + 16#64) .full 36#64) ⊢
          OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) := by
        unfold OptWireVecSlotAt; exact pure_sepConj_intro_left hS Entails.rfl
      let F0 := ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗ ptsTo addrW1 .full ab_ ∗ m.Block addrW1 36 ∗
        VecU8CapOwn (ab 0 + 240#64) serPtr cap bs10 ∗ R
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F0 hRepack200) (Entails.trans (by dsimp only [F0]; sep_perm) hB))
      dsimp only [F0, ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  · -- pqMsg.length ≠ 0: B27 → B28 → B29 → B30 → B31 → B32 → (B33→B39 if none, B35 if some)
    simp only [hp0, ↓reduceIte]
    have hPqAdd1 : (BitVec.ofNat 64 pqMsg.length + 1#64 == 0#64) = false := by
      rw [bv64_add_ofNat pqMsg.length 1 (by omega), beq_eq_false_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change (pqMsg.length + 1) % 2 ^ 64 = 0 at ht; omega
    simp only [hPqAdd1, Bool.false_eq_true, ↓reduceIte]
    have hPqField : bs10.length + 1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length ≤ cap := by
      have : bsPq.length = bs10.length + 1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length := by
        simp [bsPq, hp0, hvPq]; omega
      have : bsPq.length ≤ contentBs.length := by simp [contentBs]
      omega
    -- B28
    refine Entails.trans (by sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 240#64) serPtr cap bs10 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_push1 _ _ cap bs10 (by omega))) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hv240, _, hSerNe, hSerBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter; prog_steps_block
    rw [bv64_sub_ne_zero cap bs10.length hcap63 (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- B29: push 42#8 + encode_varint pqMsg.length
    prog_enter; prog_steps_block
    rw [bv64_add_ofNat bs10.length 1 (by omega)]
    set bsP1 : List (BitVec 8) := bs10 ++ [42#8]
    have hLenP1 : bsP1.length = bs10.length + 1 := by simp [bsP1]
    have hCloseP1 := vecU8CapOwn_close_push1 (ab 0 + 240#64) serPtr cap bs10 42#8 hv240 (by omega) hcap63 hSerNe hSerBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hCloseP1
    refine Entails.trans (by
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]
      sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 248#64) .full serPtr ∗
        ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 (bs10.length + 1)) ∗
        ptsTo serPtr .full bs10 ∗ ptsTo (serPtr + BitVec.ofNat 64 bs10.length) .full [42#8] ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 (bs10.length + 1)) (cap - (bs10.length + 1))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hCloseP1) ?_
    refine sm_step_encVarint hExt (BitVec.ofNat 64 pqMsg.length) (ab 0 + 240#64) serPtr cap bsP1
      (by simp only [envGetList]; rfl) (by rw [hLenP1, hvPq]; omega)
      (by sep_cancel; exact Entails.rfl) ?_
    intro _
    set bsP2 : List (BitVec 8) := bsP1 ++ encodeVarint (BitVec.ofNat 64 pqMsg.length)
    have hLenP2 : bsP2.length = bs10.length + 1 + varintLen (BitVec.ofNat 64 pqMsg.length) := by
      simp [bsP2, hLenP1, hvPq]
    refine Entails.trans (sepConj_mono_left _ (vecU8CapOwn_open_copy _ _ cap pqMsg.length bsP2 (by omega))) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    rw [bv64_copy_fit_check cap bsP2.length pqMsg.length hcap63 (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- B30 → B31 (memcpy pqMsg) → B32
    have hPqNZ : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hp0 ht
    prog_enter; prog_steps_block
    simp only [hPqNZ, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine sm_step_memcpy hExt (serPtr + BitVec.ofNat 64 bsP2.length) pqTmpPtr .full pqMsg rfl (by omega)
      (bv64_buf_slice_bnd serPtr cap bsP2.length pqMsg.length hcap63 hSerBnd (by omega)) (hpq_bnd hp0)
      (by sep_cancel; exact Entails.rfl) ?_
    prog_steps_block
    rw [bv64_add_ofNat bsP2.length pqMsg.length (by omega)]
    have hCloseP3 := vecU8CapOwn_close_copy (ab 0 + 240#64) serPtr cap bsP2 pqMsg hv240
      (by omega) (by omega) hcap63 hSerNe hSerBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hCloseP3
    have hBsP3Eq : bsP2 ++ pqMsg = bsPq := by simp [bsP2, bsP1, bsPq, hp0, List.append_assoc]
    have hBsP3Len : bsP2.length + pqMsg.length = bsPq.length := by
      have := congrArg List.length hBsP3Eq; simpa [List.length_append] using this
    rw [hBsP3Eq, hBsP3Len] at hCloseP3
    simp only [hBsP3Len]
    -- Repack VecU8CapOwn before B32
    refine Entails.trans (by
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]
      sep_perm : _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 248#64) .full serPtr ∗
        ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 bsPq.length) ∗
        ptsTo serPtr .full bsP2 ∗ ptsTo (serPtr + BitVec.ofNat 64 bsP2.length) .full pqMsg ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 bsPq.length) (cap - bsPq.length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hCloseP3) ?_
    -- B32: check ab 0 + 200
    cases ha : serializedAddrs with
    | none =>
      simp only [ha, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optAddrBufOwn] at hC ⊢
      refine Entails.trans (by sep_perm : _ ⊢ OptWireVecSlotAt (ab 0 + 200#64) .full none ∗ _) ?_
      unfold OptWireVecSlotAt
      rw [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun tail => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hT => ?_
      prog_enter; prog_steps_block
      have hNicheNot : (!(vecNoneNicheWord + 1#64 == 0#64)) = false := by decide +kernel
      simp only [hNicheNot, Bool.false_eq_true, ↓reduceIte]
      -- B33 → B39 (B33 has empty ops)
      prog_enter
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, ProofLib.V4.envGet]
      have hCntEq : contentBs = bsPq := by simp [contentBs, ha]
      rw [hCntEq] at hC
      simp only [hp0, ↓reduceIte] at hC
      have hRepack200 : (ptsToU64 (ab 0 + 200#64) .full vecNoneNicheWord ∗
          ptsTo (ab 0 + 200#64 + 8#64) .full tail) ⊢
          OptWireVecSlotAt (ab 0 + 200#64) .full none := by
        unfold OptWireVecSlotAt
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hT Entails.rfl
      let F1 := ptsTo pqTmpPtr .full pqMsg ∗
        ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗ VecU8CapOwn (ab 0 + 240#64) serPtr cap bsPq ∗ R
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F1 hRepack200) (Entails.trans (by dsimp only [F1]; sep_perm) hC))
      dsimp only [F1, ptsToU64, Val.encodeLE, Val.as64]; sep_perm
    | some ab_ =>
      simp only [Option.map_some, optAddrBufOwn]
      refine Entails.trans (by sep_perm : _ ⊢ OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) ∗ _) ?_
      unfold OptWireVecSlotAt
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hS => ?_
      prog_enter; prog_steps_block
      have hB := hDoB35 ab_ ha
      simp only [hp0, ↓reduceIte] at hB
      have hRepack200 : (ptsToU64 (ab 0 + 200#64) .full 36#64 ∗ ptsToU64 (ab 0 + 200#64 + 8#64) .full addrW1 ∗
          ptsToU64 (ab 0 + 200#64 + 16#64) .full 36#64) ⊢
          OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) := by
        unfold OptWireVecSlotAt; exact pure_sepConj_intro_left hS Entails.rfl
      let F1 := ptsTo pqTmpPtr .full pqMsg ∗
        ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗ ptsTo addrW1 .full ab_ ∗ m.Block addrW1 36 ∗
        VecU8CapOwn (ab 0 + 240#64) serPtr cap bsPq ∗ R
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F1 hRepack200) (Entails.trans (by dsimp only [F1]; sep_perm) hB))
      dsimp only [F1, ptsToU64, Val.encodeLE, Val.as64]; sep_perm

private theorem sm_new_stage4_b39 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (macKeyPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr serPtr sretPtr addrW1 : BitVec 64)
    (dqMac dqCt dqLik dqRik dqPq : Dfrac) (macKey : BitVec 256)
    (localIk remoteIk : IdentityKey) (ct pqMsg contentBs : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8)))
    (encLen cap paEnc saEnc : Nat) (R : SepProp)
    (hcap_eq : cap = encLen + 9) (hcap63 : cap < 2 ^ 63)
    (hcnt_len : contentBs.length = 1 + encLen)
    (hcnt_58 : contentBs.length < 2 ^ 58)
    (hct_max : ct.length ≤ MAX_MALLOC_REQ) (hpq_max : pqMsg.length ≤ MAX_MALLOC_REQ)
    (h264_bnd : (ab 0 + 264#64).toNat + 48 ≤ 2 ^ 64)
    (hmac_bnd : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hct_bnd : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpq_bnd : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hPaMac : 2 * mallocPhysCost 33 + mallocPhysCost ct.length + mallocPhysCost pqMsg.length ≤ paEnc)
    (hSaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost ct.length + mallocSlotsCost pqMsg.length ≤ saEnc)
    (hCont : ∀ (ctOutPtr pqOutPtr addrOutPtr addrOutLen : BitVec 64) (paFin saFin : Nat),
      (ct.length = 0 → ctOutPtr = 1#64) →
      (ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
      (pqMsg.length = 0 → pqOutPtr = 1#64) →
      (pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
      (serializedAddrs = none → addrOutPtr = 0#64) →
      (∀ ab_, serializedAddrs = some ab_ → addrOutPtr = addrW1 ∧ addrOutLen = 36#64) →
      paFin = (if pqMsg.length = 0 then
                (if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length)
               else
                (if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length) -
                  mallocPhysCost pqMsg.length) →
      saFin = (if pqMsg.length = 0 then
                (if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length)
               else
                (if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length) -
                  mallocSlotsCost pqMsg.length) →
      (IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
       ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
       ptsToU64 (ab 0 + 64#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
       OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
       optAddrBufOwn m.Block addrW1 serializedAddrs ∗
       ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 248#64) .full serPtr ∗
       ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 contentBs.length) ∗
       ptsToU64 (ab 0 + 264#64) .full resultOkNeg2Word ∗
       ptsTo (ab 0 + 272#64) .full (computeMac F localIk remoteIk macKey contentBs) ∗
       ptsToUninit (ab 0 + 280#64) 32 ∗
       ptsTo serPtr .full (contentBs ++ computeMac F localIk remoteIk macKey contentBs) ∗
       (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
       (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
       m.Heap paFin saFin ∗ R) ⊢
      smWpBlk (ctx := ctx) F m ab post tailPost 66
        [.int .w64 addrOutPtr, .int .w64 (BitVec.ofNat 64 ct.length),
         .int .w64 addrOutLen, .int .w64 pqOutPtr, .int .w64 sretPtr,
         .int .w64 ctOutPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
         .int .w64 33#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 serPtr]) :
    (IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
     ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
     ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
     ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
     ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
     ptsToU64 (ab 0 + 64#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
     OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
     optAddrBufOwn m.Block addrW1 serializedAddrs ∗
     VecU8CapOwn (ab 0 + 240#64) serPtr cap contentBs ∗
     ptsToUninit (ab 0 + 264#64) 48 ∗
     m.Heap paEnc saEnc ∗ R) ⊢
    smWpBlk (ctx := ctx) F m ab post tailPost 39
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 32#64,
       .int .w64 (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord),
       .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 contentBs.length),
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (ab 0 + 320#64),
       .int .w64 33#64] := by
  have hMacLen : (computeMac F localIk remoteIk macKey contentBs).length = 8 := computeMac_len8 _ _ _ _ _
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hPaAfter : mallocPhysCost ct.length + mallocPhysCost pqMsg.length ≤ computeMacPhysAfter paEnc := by
    unfold computeMacPhysAfter; omega
  have hSaAfter : mallocSlotsCost ct.length + mallocSlotsCost pqMsg.length ≤ computeMacSlotsAfter saEnc := by
    unfold computeMacSlotsAfter; omega
  -- Open VecU8CapOwn (ab 0 + 240)
  refine Entails.trans (by sep_perm : _ ⊢ VecU8CapOwn (ab 0 + 240#64) serPtr cap contentBs ∗ _) ?_
  unfold VecU8CapOwn
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, _, _, _, hSerBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- B39: compute_mac
  prog_enter; prog_steps_block
  refine sm_step_computeMac hExt (ab 0 + 264#64) localIkPtr remoteIkPtr macKeyPtr serPtr
    dqLik dqRik dqMac .full localIk remoteIk macKey contentBs paEnc saEnc
    (by simp only [envGetList]; rfl) h264_bnd hmac_bnd (by omega) hcnt_58 (by omega) (by omega)
    (by sep_cancel; exact Entails.rfl) ?_
  intro _
  set macBs := computeMac F localIk remoteIk macKey contentBs
  have hMacPts : ptsTo (ab 0 + 264#64 + 8#64) .full macBs =
      ptsToU64 (ab 0 + 272#64) .full (word64OfBytesLE macBs 0) := by
    rw [show ab 0 + 264#64 + 8#64 = ab 0 + 272#64 by bv_solve]
    exact ptsToU64_of_len8 _ macBs hMacLen
  rw [hMacPts, show ab 0 + 264#64 + 16#64 = ab 0 + 280#64 by bv_solve]
  prog_steps_block
  have hResOk : (!(resultOkNeg2Word + 2#64 == 0#64)) = false := by decide +kernel
  simp only [hResOk, Bool.false_eq_true, ↓reduceIte]
  -- B40: cap - contentBs.length = 8 ≥ 8 → B41
  prog_enter; prog_steps_block
  have hCapSub : BitVec.ofNat 64 cap - BitVec.ofNat 64 contentBs.length = 8#64 := by
    rw [bv64_sub_ofNat cap contentBs.length hcap63 (by omega), show cap - contentBs.length = 8 by omega]
  simp only [hCapSub]
  have hB40Cond : (!((7#64 : BitVec 64).ule 8#64 && !(8#64 - 7#64 == 0#64))) = false := by decide +kernel
  simp only [hB40Cond, Bool.false_eq_true, ↓reduceIte]
  -- B41: store 8B MAC at serPtr + contentBs.length, check cap == newLen → B43
  have hRem8 : cap - contentBs.length = 8 := by omega
  rw [hRem8]
  prog_enter; prog_steps_block
  rw [bv64_add_ofNat contentBs.length 8 (by omega)]
  have hCapEq : contentBs.length + 8 = cap := by omega
  rw [hCapEq]
  have hB41Cond : (!((BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 cap) &&
      !(BitVec.ofNat 64 cap - BitVec.ofNat 64 cap == 0#64))) = true := by simp
  simp only [hB41Cond, ↓reduceIte]
  -- Merge contentBs ++ macBs at serPtr
  have hMergeSer : (ptsTo serPtr .full contentBs ∗
      ptsTo (serPtr + BitVec.ofNat 64 contentBs.length) .full
        (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE macBs 0)))) ⊢
      ptsTo serPtr .full (contentBs ++ macBs) := by
    dsimp only [Val.encodeLE, Val.as64]
    have h1 : ptsTo (serPtr + BitVec.ofNat 64 contentBs.length) .full (leBytes64 (word64OfBytesLE macBs 0)) =
        ptsTo (serPtr + BitVec.ofNat 64 contentBs.length) .full macBs := by
      exact (ptsToU64_of_len8 _ macBs hMacLen).symm
    rw [h1, ← ptsTo_append (by omega)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo serPtr .full contentBs ∗
      ptsTo (serPtr + BitVec.ofNat 64 contentBs.length) .full
        (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE macBs 0)))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hMergeSer) ?_
  -- Shared suffix after PQ clone: B48 (some) / B64 (none) → B66
  have hAfterPq : ∀ (ctOutPtr pqOutPtr addrOrMac : BitVec 64) (paFin saFin : Nat),
      (ct.length = 0 → ctOutPtr = 1#64) →
      (ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
      (pqMsg.length = 0 → pqOutPtr = 1#64) →
      (pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
      (serializedAddrs.isSome → addrOrMac = 36#64) →
      paFin = (if pqMsg.length = 0 then
                (if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length)
               else
                (if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length) -
                  mallocPhysCost pqMsg.length) →
      saFin = (if pqMsg.length = 0 then
                (if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length)
               else
                (if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length) -
                  mallocSlotsCost pqMsg.length) →
      (IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
       ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
       ptsToU64 (ab 0 + 64#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
       OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
       optAddrBufOwn m.Block addrW1 serializedAddrs ∗
       ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 248#64) .full serPtr ∗
       ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 contentBs.length) ∗
       ptsToU64 (ab 0 + 264#64) .full resultOkNeg2Word ∗
       ptsTo (ab 0 + 272#64) .full macBs ∗
       ptsToUninit (ab 0 + 280#64) 32 ∗
       ptsTo serPtr .full (contentBs ++ macBs) ∗
       (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
       (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
       m.Heap paFin saFin ∗ R) ⊢
      (if serializedAddrs.isSome then
        smWpBlk (ctx := ctx) F m ab post tailPost 48
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 addrOrMac,
           .int .w64 pqOutPtr, .int .w64 sretPtr, .int .w64 ctOutPtr,
           .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 33#64,
           .int .w64 (BitVec.ofNat 64 cap), .int .w64 serPtr]
       else
        smWpBlk (ctx := ctx) F m ab post tailPost 64
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 addrOrMac,
           .int .w64 pqOutPtr, .int .w64 sretPtr, .int .w64 ctOutPtr,
           .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 33#64,
           .int .w64 (BitVec.ofNat 64 cap), .int .w64 serPtr]) := by
    intro ctOutPtr pqOutPtr addrOrMac paFin saFin hct0 hctN hpq0 hpqN haM hpaF hsaF
    cases ha : serializedAddrs with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have hC := hCont ctOutPtr pqOutPtr 0#64 addrOrMac paFin saFin hct0 hctN hpq0 hpqN
        (fun _ => rfl) (fun _ h => by simp [ha] at h) hpaF hsaF
      simp only [ha] at hC ⊢
      exact hC
    | some ab_ =>
      simp only [Option.isSome_some, ↓reduceIte]
      have h36 : addrOrMac = 36#64 := haM (by simp [ha])
      subst h36
      refine Entails.trans (by sep_perm : _ ⊢ OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) ∗ _) ?_
      unfold OptWireVecSlotAt
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hS200 => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter; prog_steps_block
      have hC := hCont ctOutPtr pqOutPtr addrW1 36#64 paFin saFin hct0 hctN hpq0 hpqN
        (fun h => by simp [ha] at h) (fun _ _ => ⟨rfl, rfl⟩) hpaF hsaF
      simp only [ha, Option.map_some] at hC ⊢
      have hRepack200 : (ptsToU64 (ab 0 + 200#64) .full 36#64 ∗ ptsToU64 (ab 0 + 208#64) .full addrW1 ∗
          ptsToU64 (ab 0 + 216#64) .full 36#64) ⊢
          OptWireVecSlotAt (ab 0 + 200#64) .full (some ⟨36, addrW1, 36⟩) := by
        unfold OptWireVecSlotAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left hS200 Entails.rfl
      let F48 := IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
        ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
        ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
        ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 64#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
        optAddrBufOwn m.Block addrW1 (some ab_) ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 248#64) .full serPtr ∗
        ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 contentBs.length) ∗
        ptsToU64 (ab 0 + 264#64) .full resultOkNeg2Word ∗
        ptsTo (ab 0 + 272#64) .full macBs ∗
        ptsToUninit (ab 0 + 280#64) 32 ∗
        ptsTo serPtr .full (contentBs ++ macBs) ∗
        (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
        (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
        m.Heap paFin saFin ∗ R
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left F48 hRepack200) (Entails.trans (by dsimp only [F48]; sep_perm) hC))
      dsimp only [F48, ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  -- Shared suffix after CT clone: B46 (pq ≠ 0) / B63 (pq = 0)
  have hAfterCt : ∀ (ctOutPtr : BitVec 64) (paMid saMid : Nat),
      (ct.length = 0 → ctOutPtr = 1#64) →
      (ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
      paMid = (if ct.length = 0 then computeMacPhysAfter paEnc else computeMacPhysAfter paEnc - mallocPhysCost ct.length) →
      saMid = (if ct.length = 0 then computeMacSlotsAfter saEnc else computeMacSlotsAfter saEnc - mallocSlotsCost ct.length) →
      (IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
       ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
       ptsToU64 (ab 0 + 64#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
       OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
       optAddrBufOwn m.Block addrW1 serializedAddrs ∗
       ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 248#64) .full serPtr ∗
       ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 contentBs.length) ∗
       ptsToU64 (ab 0 + 264#64) .full resultOkNeg2Word ∗
       ptsTo (ab 0 + 272#64) .full macBs ∗
       ptsToUninit (ab 0 + 280#64) 32 ∗
       ptsTo serPtr .full (contentBs ++ macBs) ∗
       (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
       m.Heap paMid saMid ∗ R) ⊢
      (if pqMsg.length = 0 then
        smWpBlk (ctx := ctx) F m ab post tailPost 63
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 (word64OfBytesLE macBs 0),
           .int .w64 (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord),
           .int .w64 sretPtr, .int .w64 ctOutPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 33#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 serPtr]
       else
        smWpBlk (ctx := ctx) F m ab post tailPost 46
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 (word64OfBytesLE macBs 0),
           .int .w64 (if serializedAddrs.isSome then 36#64 else vecNoneNicheWord),
           .int .w64 sretPtr, .int .w64 ctOutPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 33#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 serPtr]) := by
    intro ctOutPtr paMid saMid hct0 hctN hpaM hsaM
    by_cases hp0 : pqMsg.length = 0
    · simp only [hp0, ↓reduceIte]
      prog_enter; prog_steps_block
      cases ha : serializedAddrs with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hNiche : (!(vecNoneNicheWord + 1#64 == 0#64)) = false := by decide +kernel
        simp only [hNiche, Bool.false_eq_true, ↓reduceIte]
        have hA := hAfterPq ctOutPtr 1#64 (word64OfBytesLE macBs 0) paMid saMid hct0 hctN
          (fun _ => rfl) (fun h => absurd hp0 h) (fun h => by simp [ha] at h)
          (by simp [hp0, hpaM]) (by simp [hp0, hsaM])
        simp only [ha, hp0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        refine Entails.trans ?_ hA; sep_perm
      | some ab_ =>
        simp only [Option.isSome_some, ↓reduceIte]
        have hA := hAfterPq ctOutPtr 1#64 36#64 paMid saMid hct0 hctN
          (fun _ => rfl) (fun h => absurd hp0 h) (fun _ => rfl)
          (by simp [hp0, hpaM]) (by simp [hp0, hsaM])
        simp only [ha, hp0, Option.isSome_some, ↓reduceIte] at hA ⊢
        refine Entails.trans ?_ hA; sep_perm
    · simp only [hp0, ↓reduceIte]
      have hPaPq : mallocPhysCost pqMsg.length ≤ paMid := by
        rw [hpaM]; by_cases hc0 : ct.length = 0 <;> simp [hc0] <;> omega
      have hSaPq : mallocSlotsCost pqMsg.length ≤ saMid := by
        rw [hsaM]; by_cases hc0 : ct.length = 0 <;> simp [hc0] <;> omega
      prog_enter
      refine sm_step_shim hExt rfl ?_
      prog_steps_block
      refine sm_step_alloc hExt pqMsg.length paMid saMid rfl (by omega) hpq_max hPaPq hSaPq
        (by sep_cancel; exact Entails.rfl) ?_
      intro pqOutPtr hpq_ne hpq_out_bnd
      prog_steps_block
      have hpqNeZ : (pqOutPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hpq_ne
      simp only [hpqNeZ, Bool.false_eq_true, ↓reduceIte]
      -- B47: memcpy pqMsg
      prog_enter; prog_steps_block
      refine sm_step_memcpy hExt pqOutPtr pqMsgPtr dqPq pqMsg rfl (by omega) hpq_out_bnd hpq_bnd
        (by sep_cancel; exact Entails.rfl) ?_
      prog_steps_block
      cases ha : serializedAddrs with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hNiche : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
        simp only [hNiche, ↓reduceIte]
        have hA := hAfterPq ctOutPtr pqOutPtr (word64OfBytesLE macBs 0)
          (paMid - mallocPhysCost pqMsg.length) (saMid - mallocSlotsCost pqMsg.length)
          hct0 hctN (fun h => absurd h hp0) (fun _ => ⟨hpq_ne, hpq_out_bnd⟩)
          (fun h => by simp [ha] at h) (by simp [hp0, hpaM]) (by simp [hp0, hsaM])
        simp only [ha, hp0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        refine Entails.trans ?_ hA
        dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
      | some ab_ =>
        simp only [Option.isSome_some, ↓reduceIte]
        have hA := hAfterPq ctOutPtr pqOutPtr 36#64
          (paMid - mallocPhysCost pqMsg.length) (saMid - mallocSlotsCost pqMsg.length)
          hct0 hctN (fun h => absurd h hp0) (fun _ => ⟨hpq_ne, hpq_out_bnd⟩)
          (fun _ => rfl) (by simp [hp0, hpaM]) (by simp [hp0, hsaM])
        simp only [ha, hp0, Option.isSome_some, ↓reduceIte] at hA ⊢
        refine Entails.trans ?_ hA
        dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  -- B43: branch on ct.length == 0
  prog_enter; prog_steps_block
  by_cases hc0 : ct.length = 0
  · have hctZ : (BitVec.ofNat 64 ct.length == 0#64) = true := by simp [hc0]
    simp only [hctZ, ↓reduceIte]
    -- B62
    prog_enter; prog_steps_block
    have hA := hAfterCt 1#64 (computeMacPhysAfter paEnc) (computeMacSlotsAfter saEnc)
      (fun _ => rfl) (fun h => absurd hc0 h) (by simp [hc0]) (by simp [hc0])
    simp only [hc0, ↓reduceIte] at hA ⊢
    by_cases hp0 : pqMsg.length = 0
    · simp only [hp0, ↓reduceIte] at hA ⊢
      refine Entails.trans ?_ hA
      rw [show ptsToU64 (ab 0 + 272#64) .full (word64OfBytesLE macBs 0) = ptsTo (ab 0 + 272#64) .full macBs from
        (ptsToU64_of_len8 _ macBs hMacLen).symm]
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
    · have hpqNZ : (BitVec.ofNat 64 pqMsg.length != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat] at ht; change pqMsg.length % 2 ^ 64 = 0 at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; exact hp0 ht
      simp only [hp0, hpqNZ, ↓reduceIte] at hA ⊢
      refine Entails.trans ?_ hA
      rw [show ptsToU64 (ab 0 + 272#64) .full (word64OfBytesLE macBs 0) = ptsTo (ab 0 + 272#64) .full macBs from
        (ptsToU64_of_len8 _ macBs hMacLen).symm]
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
  · have hctNZ : (BitVec.ofNat 64 ct.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hc0 ht
    simp only [hctNZ, Bool.false_eq_true, ↓reduceIte]
    -- B44: alloc ct.length
    prog_enter
    refine sm_step_shim hExt rfl ?_
    prog_steps_block
    refine sm_step_alloc hExt ct.length (computeMacPhysAfter paEnc) (computeMacSlotsAfter saEnc)
      rfl (by omega) hct_max (by omega) (by omega) (by sep_cancel; exact Entails.rfl) ?_
    intro ctOutPtr hct_ne hct_out_bnd
    prog_steps_block
    have hctNeZ : (ctOutPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hct_ne
    simp only [hctNeZ, Bool.false_eq_true, ↓reduceIte]
    -- B45: memcpy ct
    prog_enter; prog_steps_block
    refine sm_step_memcpy hExt ctOutPtr ctPtr dqCt ct rfl (by omega) hct_out_bnd hct_bnd
      (by sep_cancel; exact Entails.rfl) ?_
    prog_steps_block
    have hA := hAfterCt ctOutPtr
      (computeMacPhysAfter paEnc - mallocPhysCost ct.length)
      (computeMacSlotsAfter saEnc - mallocSlotsCost ct.length)
      (fun h => absurd h hc0) (fun _ => ⟨hct_ne, hct_out_bnd⟩) (by simp [hc0]) (by simp [hc0])
    simp only [hc0, ↓reduceIte] at hA ⊢
    by_cases hp0 : pqMsg.length = 0
    · simp only [hp0, ↓reduceIte] at hA ⊢
      refine Entails.trans ?_ hA
      rw [show ptsToU64 (ab 0 + 272#64) .full (word64OfBytesLE macBs 0) = ptsTo (ab 0 + 272#64) .full macBs from
        (ptsToU64_of_len8 _ macBs hMacLen).symm]
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm
    · have hpqNZ : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hp0 ht
      simp only [hp0, hpqNZ, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      refine Entails.trans ?_ hA
      rw [show ptsToU64 (ab 0 + 272#64) .full (word64OfBytesLE macBs 0) = ptsTo (ab 0 + 272#64) .full macBs from
        (ptsToU64_of_len8 _ macBs hMacLen).symm]
      dsimp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm

private theorem bupd_sep_mono {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : C ⊢ |==> D) :
    (A ∗ C) ⊢ |==> (B ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj B D)

private theorem ptsToU64_to_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64
  simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem ptsToU32_to_uninit (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32
  simpa [AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full p (leBytes32 v)

private theorem ptsToU128_to_uninit (p : BitVec 64) (v : BitVec 128) : ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 := by
  unfold ptsToU128
  simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full p (leBytes128 v)

private theorem optWireVecSlotAt_to_uninit (p : BitVec 64) (opt : Option WireVecSlot) :
    OptWireVecSlotAt p .full opt ⊢ |==> ptsToUninit p 24 := by
  cases opt with
  | none =>
    unfold OptWireVecSlotAt
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun hT => ?_
    refine Entails.trans (bupd_sep_mono (ptsToU64_to_uninit p vecNoneNicheWord)
      (by simpa [hT.2] using ptsTo_uninit_of_full (p + 8#64) tail)) ?_
    exact AtomSep.bupd_mono (by rw [← @ptsToUninit_add p 8 16 (by decide)]; exact Entails.rfl)
  | some s =>
    unfold OptWireVecSlotAt
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (bupd_sep_mono (ptsToU64_to_uninit p _)
      (bupd_sep_mono (ptsToU64_to_uninit (p + 8#64) _) (ptsToU64_to_uninit (p + 16#64) _))) ?_
    refine AtomSep.bupd_mono ?_
    have h1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit (p + 8#64) 16 := by
      rw [show p + 16#64 = (p + 8#64) + 8#64 by bv_solve, ← @ptsToUninit_add (p + 8#64) 8 8 (by decide)]
      exact Entails.rfl
    refine Entails.trans (sepConj_mono_right _ h1) ?_
    rw [← @ptsToUninit_add p 8 16 (by decide)]; exact Entails.rfl

private theorem optU32WordAt_to_uninit (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptU32WordAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    unfold OptU32WordAt
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun hP => ?_
    refine Entails.trans (bupd_sep_mono (ptsToU32_to_uninit p 0#32)
      (by simpa [hP.2] using ptsTo_uninit_of_full (p + 4#64) pad)) ?_
    exact AtomSep.bupd_mono (by rw [← @ptsToUninit_add p 4 4 (by decide)]; exact Entails.rfl)
  | some v =>
    unfold OptU32WordAt
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (bupd_sep_mono (ptsToU32_to_uninit p 1#32) (ptsToU32_to_uninit (p + 4#64) v)) ?_
    exact AtomSep.bupd_mono (by rw [← @ptsToUninit_add p 4 4 (by decide)]; exact Entails.rfl)

private theorem sm_reclaim_stack_320 (ab : AllocaId → BitVec 64)
    (rkPtr ctPtr pqTmpPtr srkPtr localIkPtr remoteIkPtr macKeyPtr ctTmpPtr pqMsgPtr
     pqOptCap addrW2 capW serPtr cntLenW : BitVec 64)
    (counter prevCounter ver32 : BitVec 32) (addrLo128 : BitVec 128)
    (hdr : ProtoWireSignalMessageHdr) (macBs : List (BitVec 8))
    (hab0_bnd : (ab 0).toNat + 320 ≤ 2 ^ 64) (hMacLen : macBs.length = 8) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
     ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗ ptsToU32 (ab 0 + 32#64) .full counter ∗
     ptsToU32 (ab 0 + 36#64) .full prevCounter ∗ ptsToU64 (ab 0 + 40#64) .full srkPtr ∗
     ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
     ptsToU64 (ab 0 + 64#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
     ptsToUninit (ab 0 + 80#64) 4 ∗ ptsToU32 (ab 0 + 84#64) .full ver32 ∗
     ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 96#64) .full pqOptCap ∗
     ptsToU128 (ab 0 + 104#64) .full addrLo128 ∗ ptsToU64 (ab 0 + 120#64) .full addrW2 ∗
     OptWireVecSlotAt (ab 0 + 128#64) .full hdr.ratchetKey ∗
     OptWireVecSlotAt (ab 0 + 152#64) .full hdr.ciphertext ∗
     OptWireVecSlotAt (ab 0 + 176#64) .full hdr.pqRatchet ∗
     OptWireVecSlotAt (ab 0 + 200#64) .full hdr.addresses ∗
     OptU32WordAt (ab 0 + 224#64) .full hdr.counter ∗
     OptU32WordAt (ab 0 + 232#64) .full hdr.previousCounter ∗
     ptsToU64 (ab 0 + 240#64) .full capW ∗ ptsToU64 (ab 0 + 248#64) .full serPtr ∗
     ptsToU64 (ab 0 + 256#64) .full cntLenW ∗ ptsToU64 (ab 0 + 264#64) .full resultOkNeg2Word ∗
     ptsTo (ab 0 + 272#64) .full macBs ∗ ptsToUninit (ab 0 + 280#64) 32 ∗
     ptsToUninit (ab 0 + 312#64) 8) ⊢
    |==> midAllocaRes arm64V4Arch.logic smNewL1.allocas ab := by
  have hMacU : ptsTo (ab 0 + 272#64) .full macBs ⊢ |==> ptsToUninit (ab 0 + 272#64) 8 := by
    simpa [hMacLen] using ptsTo_uninit_of_full (ab 0 + 272#64) macBs
  refine Entails.trans (bupd_sep_mono (AtomSep.bupd_intro _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU32_to_uninit _ _) (bupd_sep_mono (ptsToU32_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (AtomSep.bupd_intro _)
      (bupd_sep_mono (ptsToU32_to_uninit _ _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (ptsToU128_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (optWireVecSlotAt_to_uninit _ _)
      (bupd_sep_mono (optWireVecSlotAt_to_uninit _ _) (bupd_sep_mono (optWireVecSlotAt_to_uninit _ _)
      (bupd_sep_mono (optWireVecSlotAt_to_uninit _ _) (bupd_sep_mono (optU32WordAt_to_uninit _ _)
      (bupd_sep_mono (optU32WordAt_to_uninit _ _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono (ptsToU64_to_uninit _ _)
      (bupd_sep_mono (ptsToU64_to_uninit _ _) (bupd_sep_mono hMacU
      (bupd_sep_mono (AtomSep.bupd_intro _) (AtomSep.bupd_intro _))))))))))))))))))))))))))))))
    (AtomSep.bupd_mono ?_)
  have hSplit : ptsToUninit (ab 0) 320 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 4 ∗
       ptsToUninit (ab 0 + 84#64) 4 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 16 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
       ptsToUninit (ab 0 + 128#64) 24 ∗ ptsToUninit (ab 0 + 152#64) 24 ∗
       ptsToUninit (ab 0 + 176#64) 24 ∗ ptsToUninit (ab 0 + 200#64) 24 ∗
       ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 8 ∗
       ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 8 ∗
       ptsToUninit (ab 0 + 256#64) 8 ∗ ptsToUninit (ab 0 + 264#64) 8 ∗
       ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 32 ∗
       ptsToUninit (ab 0 + 312#64) 8) := by
    rw [show (320 : Nat) = 8 + (8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (8 + (8 + (4 + (4 +
        (8 + (8 + (16 + (8 + (24 + (24 + (24 + (24 + (8 + (8 + (8 + (8 + (8 + (8 + (8 +
        (32 + 8)))))))))))))))))))))))))))) from rfl]
    simp (discharger := decide) only [ptsToUninit_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hSplit]
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
  dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux, smNewL1, protoSignalMsgNew_l1]
  rw [sepConj_emp]
  exact pure_sepConj_intro_left hab0_bnd Entails.rfl

private theorem sm_sret120_split (p : BitVec 64) :
    ptsToUninit p 120 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16 ∗
       ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 4 ∗
       ptsToUninit (p + 108#64) 4 ∗ ptsToUninit (p + 112#64) 1 ∗ ptsToUninit (p + 113#64) 7) := by
  rw [show (120 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + (16 + (8 + (8 + (4 + (4 + (1 + 7))))))))))))) from rfl]
  simp (discharger := decide) only [ptsToUninit_add, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem sm_pack_result_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr serPtr ctOutPtr pqOutPtr addrOutPtr addrOutLen addrW1 : BitVec 64)
    (ver : BitVec 8) (macKey : BitVec 256) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg contentBs pad7 : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hcontent : contentBs = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs)
    (hctLen63 : ct.length < 2 ^ 63) (hpqLen63 : pqMsg.length < 2 ^ 63)
    (hserLen63 : contentBs.length + 8 < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (contentBs.length + 8) ≤ 2 ^ 64)
    (hct0 : ct.length = 0 → ctOutPtr = 1#64)
    (hctNz : ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpq0 : pqMsg.length = 0 → pqOutPtr = 1#64)
    (hpqNz : pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (ha0 : serializedAddrs = none → addrOutPtr = 0#64)
    (haSome : ∀ ab_, serializedAddrs = some ab_ →
      ab_.length = 36 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64 ∧ addrOutPtr = addrW1 ∧ addrOutLen = 36#64) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
     (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
     ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
     ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
     (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
     ptsToU64 (sretPtr + 40#64) .full serPtr ∗
     ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (contentBs.length + 8)) ∗
     ptsTo serPtr .full (contentBs ++ computeMac F localIk remoteIk macKey contentBs) ∗
     m.Block serPtr (contentBs.length + 8) ∗
     ptsTo (sretPtr + 56#64) .full srk.bytes.toList ∗
     ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
     ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
     optAddrBufOwn m.Block addrW1 serializedAddrs ∗
     ptsToU32 (sretPtr + 104#64) .full counter ∗
     ptsToU32 (sretPtr + 108#64) .full prevCounter ∗
     ptsToU8 (sretPtr + 112#64) .full ver ∗
     ptsTo (sretPtr + 113#64) .full pad7) ⊢
    SignalMessageResultOwn m.Block sretPtr .full
      (.ok (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
        localIk remoteIk pqMsg, serializedAddrs)) := by
  have hnew_eq : SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
      localIk remoteIk pqMsg =
      { messageVersion := ver, senderRatchetKey := srk, counter := counter,
        previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
        addresses := serializedAddrs,
        serialized := contentBs ++ computeMac F localIk remoteIk macKey contentBs } := by
    unfold SignalMessage.new; rw [← hcontent]
  rw [hnew_eq]
  dsimp only [SignalMessageResultOwn, SignalMessageOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
  have hpq_own : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length)) ⊢
      RustVecU8Own m.Block sretPtr .full pqMsg := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
    refine Entails.trans ?_ (sepExists_intro _ pqOutPtr)
    by_cases hp0 : pqMsg.length = 0
    · have hpq1 := hpq0 hp0
      refine pure_sepConj_intro_left ⟨by omega, by omega, by omega, by rw [hpq1]; decide, by rw [hpq1, hp0]; decide⟩ ?_
      simp only [hp0, ↓reduceIte]; sep_perm
    · obtain ⟨hne, hbd⟩ := hpqNz hp0
      refine pure_sepConj_intro_left ⟨by omega, by omega, by omega, hne, hbd⟩ ?_
      simp only [hp0, Nat.sub_self, AtomSep.ptsToUninit_zero, ↓reduceIte]; sep_perm
  have hct_own : (ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
      (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length)) ⊢
      RustBoxSliceOwn m.Block (sretPtr + 0x18#64) .full ct := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ ctOutPtr)
    rw [show (sretPtr + 0x18#64) + 8#64 = sretPtr + 32#64 by bv_solve,
        show (0x18#64 : BitVec 64) = 24#64 from rfl]
    by_cases hc0 : ct.length = 0
    · have hct1 := hct0 hc0
      refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by rw [hct1]; decide, by rw [hct1, hc0]; decide⟩ ?_
      simp only [hc0, ↓reduceIte]; sep_perm
    · obtain ⟨hne, hbd⟩ := hctNz hc0
      refine pure_sepConj_intro_left ⟨by bv_omega, by omega, hne, hbd⟩ ?_
      simp only [hc0, ↓reduceIte]; sep_perm
  have hser_len : (contentBs ++ computeMac F localIk remoteIk macKey contentBs).length = contentBs.length + 8 := by
    rw [List.length_append, computeMac_len8]
  have hser_own : (ptsToU64 (sretPtr + 40#64) .full serPtr ∗
      ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (contentBs.length + 8)) ∗
      ptsTo serPtr .full (contentBs ++ computeMac F localIk remoteIk macKey contentBs) ∗
      m.Block serPtr (contentBs.length + 8)) ⊢
      RustBoxSliceOwn m.Block (sretPtr + 0x28#64) .full (contentBs ++ computeMac F localIk remoteIk macKey contentBs) := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ serPtr)
    rw [hser_len, show (sretPtr + 0x28#64) + 8#64 = sretPtr + 48#64 by bv_solve,
        show (0x28#64 : BitVec 64) = 40#64 from rfl]
    refine pure_sepConj_intro_left ⟨by bv_omega, hserLen63, hserNe, hserBd⟩ ?_
    simp only [show contentBs.length + 8 ≠ 0 by omega, ↓reduceIte]; sep_perm
  have hsrk_own : ptsTo (sretPtr + 56#64) .full srk.bytes.toList ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full srk := by
    unfold PublicKeyAt
    rw [show (0x38#64 : BitVec 64) = 56#64 from rfl]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  have haddr_own : (ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
      ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
      optAddrBufOwn m.Block addrW1 serializedAddrs) ⊢
      OptBoxSliceOwn m.Block (sretPtr + 0x58#64) .full serializedAddrs := by
    rw [show (0x58#64 : BitVec 64) = 88#64 from rfl]
    cases ha : serializedAddrs with
    | none =>
      dsimp only [OptBoxSliceOwn, optAddrBufOwn]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addrOutLen))
      rw [ha0 ha, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by bv_solve]
      refine pure_sepConj_intro_left ⟨by bv_omega, AtomSep.Pure.leBytes64_length _⟩ ?_
      unfold ptsToU64; sep_perm
    | some ab_ =>
      dsimp only [OptBoxSliceOwn, RustBoxSliceOwn, optAddrBufOwn]
      obtain ⟨hlen36, hne, hbd, hptr, h36⟩ := haSome ab_ ha
      refine Entails.trans ?_ (sepExists_intro _ addrOutPtr)
      rw [hptr, h36, hlen36, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by bv_solve]
      refine pure_sepConj_intro_left ⟨by bv_omega, by decide, hne, hbd⟩ ?_
      simp only [show (36 : Nat) ≠ 0 by decide, ↓reduceIte]; sep_perm
  refine Entails.trans ?_ (sepConj_mono hpq_own (sepConj_mono hct_own
    (sepConj_mono hser_own (sepConj_mono hsrk_own (sepConj_mono haddr_own Entails.rfl)))))
  rw [show (0x68#64 : BitVec 64) = 104#64 from rfl, show (0x6c#64 : BitVec 64) = 108#64 from rfl,
      show (0x70#64 : BitVec 64) = 112#64 from rfl, show (0x71#64 : BitVec 64) = 113#64 from rfl]
  sep_perm

private theorem sm_new_stage5_b66 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hExt : Arm64ExtSoundAtSp onExit ctx (smNewExt F m) (smNewStackOf m)
      (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab) .sysv)
    (srkPtr sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr ctOutPtr pqOutPtr addrOutPtr addrOutLen addrW1 : BitVec 64)
    (dqSrk : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg contentBs : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (cap paFin saFin : Nat) (RestStack R : SepProp)
    (hcap_eq : cap = contentBs.length + 8)
    (hcontent : contentBs = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hctLen63 : ct.length < 2 ^ 63) (hpqLen63 : pqMsg.length < 2 ^ 63) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hrkNe : rkPtr ≠ 0#64)
    (hctTmpNe : ct.length ≠ 0 → ctTmpPtr ≠ 0#64)
    (hpqTmpNe : pqMsg.length ≠ 0 → pqTmpPtr ≠ 0#64)
    (hct0 : ct.length = 0 → ctOutPtr = 1#64)
    (hctNz : ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpq0 : pqMsg.length = 0 → pqOutPtr = 1#64)
    (hpqNz : pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (ha0 : serializedAddrs = none → addrOutPtr = 0#64)
    (haSome : ∀ ab_, serializedAddrs = some ab_ →
      ab_.length = 36 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64 ∧ addrOutPtr = addrW1 ∧ addrOutLen = 36#64)
    (hReclaim : (ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
      ptsToU64 (ab 0 + 40#64) .full srkPtr ∗ ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
      ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
      ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
      RestStack) ⊢ |==> midAllocaRes arm64V4Arch.logic smNewL1.allocas ab)
    (hRet : (|==> (midAllocaRes arm64V4Arch.logic smNewL1.allocas ab ∗
      SignalMessageResultOwn m.Block sretPtr .full
        (.ok (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
          localIk remoteIk pqMsg, serializedAddrs)) ∗
      PublicKeyAt srkPtr dqSrk srk ∗ m.Heap paFin saFin ∗ R)) ⊢ post [])
    (hTail : (SignalMessageResultOwn m.Block sretPtr .full
        (.ok (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
          localIk remoteIk pqMsg, serializedAddrs)) ∗
      PublicKeyAt srkPtr dqSrk srk ∗ m.Heap paFin saFin ∗ R) ⊢ tailPost []) :
    (ptsToUninit sretPtr 120 ∗ PublicKeyAt srkPtr dqSrk srk ∗
     ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
     (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
     (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
     (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
     (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
     ptsTo serPtr .full (contentBs ++ computeMac F localIk remoteIk macKey contentBs) ∗
     m.Block serPtr cap ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗
     ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
     ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToU64 (ab 0 + 40#64) .full srkPtr ∗ ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
     ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
     ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
     RestStack ∗ m.Heap paFin saFin ∗ R) ⊢
    smWpBlk (ctx := ctx) F m ab post tailPost 66
      [.int .w64 addrOutPtr, .int .w64 (BitVec.ofNat 64 ct.length),
       .int .w64 addrOutLen, .int .w64 pqOutPtr, .int .w64 sretPtr,
       .int .w64 ctOutPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
       .int .w64 33#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 serPtr] := by
  have hsrk_len : srk.serialize.length = 33 := by simp [PublicKey.serialize]
  have hsrk32 : srk.bytes.toList.length = 32 := by simp
  -- Open sretPtr 120B and PublicKeyAt srkPtr
  rw [sm_sret120_split sretPtr]
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt srkPtr dqSrk srk ∗ _) ?_
  unfold PublicKeyAt
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hSrkBnd => ?_
  rw [ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  -- Enter B66, materialize pad7 (7B uninit at sretPtr + 113), and demote rkPtr/ctTmpPtr/pqTmpPtr to uninit via ElimBupd
  prog_enter
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 113#64) 7 ∗ _) ?_
  refine @AtomSep.IPM.ElimUninit.elim_uninit SepProp _ _ inferInstance (sretPtr + 113#64) 7 _ fun pad7 hpad7 => ?_
  change (ptsTo (sretPtr + 113#64) .full pad7 ∗ _) ⊢ _
  have hRkUn : ptsTo rkPtr .full srk.serialize ⊢ |==> ptsToUninit rkPtr 33 := by
    simpa [hsrk_len] using ptsTo_uninit_of_full rkPtr srk.serialize
  have hCtUn : (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ⊢
      |==> (if ct.length = 0 then emp else ptsToUninit ctTmpPtr ct.length ∗ m.Block ctTmpPtr ct.length) := by
    by_cases hc : ct.length = 0
    · simp only [hc, ↓reduceIte]; exact AtomSep.bupd_intro _
    · simp only [hc, ↓reduceIte]
      exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ctTmpPtr ct)) (AtomSep.bupd_frame_r _ _)
  have hPqUn : (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ⊢
      |==> (if pqMsg.length = 0 then emp else ptsToUninit pqTmpPtr pqMsg.length ∗ m.Block pqTmpPtr pqMsg.length) := by
    by_cases hp : pqMsg.length = 0
    · simp only [hp, ↓reduceIte]; exact AtomSep.bupd_intro _
    · simp only [hp, ↓reduceIte]
      exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full pqTmpPtr pqMsg)) (AtomSep.bupd_frame_r _ _)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo rkPtr .full srk.serialize ∗
     (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
     (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_sep_mono hRkUn (bupd_sep_mono hCtUn hPqUn))) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd SepProp _ _ inferInstance)
  prog_steps_block
  -- Reconstruct PublicKeyAt srkPtr & pack SignalMessageResultOwn
  have hSrkBack : (ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
      ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16)) ⊢
      PublicKeyAt srkPtr dqSrk srk := by
    unfold PublicKeyAt; rw [ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
    exact pure_sepConj_intro_left hSrkBnd Entails.rfl
  have hSrkOut : (ptsTo (sretPtr + 56#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE srk.bytes.toList 0))) ∗
      ptsTo (sretPtr + 72#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE srk.bytes.toList 16)))) ⊢
      ptsTo (sretPtr + 56#64) .full srk.bytes.toList := by
    dsimp only [Val.encodeLE, Val.as128]
    rw [ptsTo_split32_2Q (sretPtr + 56#64) .full srk.bytes.toList hsrk32,
        show (sretPtr + 56#64) + 16#64 = sretPtr + 72#64 by bv_solve]
    unfold ptsToU128; exact Entails.rfl
  have hVerTrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (ver.zeroExtend 64))) = ver := by
    bv_solve
  have hPack := sm_pack_result_own F m sretPtr serPtr ctOutPtr pqOutPtr addrOutPtr addrOutLen addrW1
    ver macKey serializedAddrs srk counter prevCounter ct pqMsg contentBs pad7 localIk remoteIk
    hsret120 hpad7 hcontent hctLen63 hpqLen63 (by omega) hserNe (by omega) hct0 hctNz hpq0 hpqNz ha0 haSome
  rw [hcap_eq]
  simp only [hVerTrunc]
  refine Entails.trans (by
    dsimp only [ptsToU64, ptsToU32, ptsToU8, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢
      (ptsTo (sretPtr + 56#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE srk.bytes.toList 0))) ∗
       ptsTo (sretPtr + 72#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE srk.bytes.toList 16)))) ∗
      (ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
       ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSrkOut (sepConj_mono_left _ hSrkBack)) ?_
  refine Entails.trans (by
    dsimp only [ptsToU64, ptsToU32, ptsToU8, Val.encodeLE, Val.as64]
    sep_perm : _ ⊢
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
       ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
       (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
       ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
       ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
       (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
       ptsToU64 (sretPtr + 40#64) .full serPtr ∗
       ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (contentBs.length + 8)) ∗
       ptsTo serPtr .full (contentBs ++ computeMac F localIk remoteIk macKey contentBs) ∗
       m.Block serPtr (contentBs.length + 8) ∗
       ptsTo (sretPtr + 56#64) .full srk.bytes.toList ∗
       ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
       ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
       optAddrBufOwn m.Block addrW1 serializedAddrs ∗
       ptsToU32 (sretPtr + 104#64) .full counter ∗
       ptsToU32 (sretPtr + 108#64) .full prevCounter ∗
       ptsToU8 (sretPtr + 112#64) .full ver ∗
       ptsTo (sretPtr + 113#64) .full pad7) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPack) ?_
  -- B67: dealloc rkPtr (33B)
  prog_enter; prog_steps_block
  refine sm_step_dealloc hExt rkPtr 33#64 1#64 33 paFin saFin rfl hrkNe
    (by sep_cancel; exact Entails.rfl) ?_
  prog_steps_block
  -- Shared suffix after B70's load (before B70's condBr 73 / 71)
  have hAtB70 :
      (SignalMessageResultOwn m.Block sretPtr .full
        (.ok (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
          localIk remoteIk pqMsg, serializedAddrs)) ∗
       PublicKeyAt srkPtr dqSrk srk ∗
       (if pqMsg.length = 0 then emp else ptsToUninit pqTmpPtr pqMsg.length ∗ m.Block pqTmpPtr pqMsg.length) ∗
       ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
       ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
       ptsToU64 (ab 0 + 40#64) .full srkPtr ∗ ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
       ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
       ptsToU64 (ab 0 + 96#64) .full (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
       RestStack ∗ m.Heap paFin saFin ∗ R) ⊢
      (if ((if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) + 1#64 == 0#64) = true then
        smWpBlk (ctx := ctx) F m ab post tailPost 73 []
       else
        smWpBlk (ctx := ctx) F m ab post tailPost 71
          [.int .w64 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length),
           .int .w64 pqTmpPtr]) := by
    by_cases hp0 : pqMsg.length = 0
    · simp only [hp0, ↓reduceIte]
      have hNiche : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
      simp only [hNiche, ↓reduceIte]
      -- B73: Term.ret []
      prog_enter
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, ProofLib.V4.envGet]
      refine Entails.trans ?_ (Entails.trans (AtomSep.bupd_frame_r _ _) hRet)
      refine Entails.trans ?_ (sepConj_mono_left _ hReclaim)
      simp only [hp0, ↓reduceIte]; dsimp only [ptsToU64, ptsToU32, Val.encodeLE]; sep_perm
    · simp only [hp0, ↓reduceIte]
      have hPqAdd1 : (BitVec.ofNat 64 pqMsg.length + 1#64 == 0#64) = false := by
        rw [bv64_add_ofNat pqMsg.length 1 (by omega), beq_eq_false_iff_ne]
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat] at ht; change (pqMsg.length + 1) % 2 ^ 64 = 0 at ht; omega
      simp only [hPqAdd1, Bool.false_eq_true, ↓reduceIte]
      -- B71 → B72: Term.tailCall 12 1 [pqTmpPtr, pqMsg.length, 1#64]
      prog_enter; prog_steps_block
      prog_enter; prog_steps_block
      have hCall12 : (smNewMachEnv ctx F m ab).calls 12 1
          (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca smNewL1.allocas ab
            (deallocV4Spec m pqTmpPtr pqMsg.length paFin saFin)) := by
        dsimp only [smNewMachEnv]; rw [ite_eq_left rfl]
        exact ⟨rfl, pqTmpPtr, pqMsg.length, paFin, saFin, rfl⟩
      let Frame72 :=
        SignalMessageResultOwn m.Block sretPtr .full
          (.ok (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
            localIk remoteIk pqMsg, serializedAddrs)) ∗
        PublicKeyAt srkPtr dqSrk srk ∗ R
      have hArgs72 : envGetList [.int .w64 1#64, .int .w32 1#32, .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 pqTmpPtr] [3, 2, 0] =
          [.int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 1#64] := rfl
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := arm64V4Arch)
        (F := Frame72) hCall12 ?_ (fun rets => by
          change (_ ∗ Frame72) ⊢ tailPost rets
          rw [hArgs72]
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca,
            deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
          refine matchGprList_0_elim (Q := tailPost) ?_
          refine Entails.trans ?_ hTail
          dsimp only [Frame72]; sep_perm)
      change _ ⊢ (_ ∗ Frame72)
      rw [hArgs72]
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca,
        deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      have hRecBupd : (ptsToU64 (ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (ab 0 + 24#64) .full pqTmpPtr ∗
          ptsToU32 (ab 0 + 32#64) .full counter ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
          ptsToU64 (ab 0 + 40#64) .full srkPtr ∗ ptsToU64 (ab 0 + 72#64) .full ctTmpPtr ∗
          ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
          ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 pqMsg.length) ∗ RestStack) ⊢
          |==> ProofLib.Arm64.V4.allocaRes smNewL1.allocas ab := by
        rw [← ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
        simpa [hp0] using hReclaim
      refine Entails.trans ?_ (sepConj_mono (sepConj_mono hRecBupd
        (pure_sepConj_intro_left ⟨rfl, hpqTmpNe hp0⟩ Entails.rfl)) Entails.rfl)
      dsimp only [Frame72, ptsToU64, ptsToU32, Val.encodeLE]; sep_perm
  -- B68 (already entered by B67's prog_steps_block): if ct.length == 0 → B70, else B69 → B70
  by_cases hc0 : ct.length = 0
  · have hctZ : (BitVec.ofNat 64 ct.length == 0#64) = true := by rw [hc0]; rfl
    rw [hctZ]; simp only [hc0, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans ?_ hAtB70
    dsimp only [ptsToU64, ptsToU32, Val.encodeLE]; sep_perm
  · have hctNZ : (BitVec.ofNat 64 ct.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hc0 ht
    simp only [hc0, hctNZ, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine sm_step_dealloc hExt ctTmpPtr (BitVec.ofNat 64 ct.length) 1#64 ct.length paFin saFin rfl (hctTmpNe hc0)
      (by sep_cancel; exact Entails.rfl) ?_
    prog_steps_block
    refine Entails.trans ?_ hAtB70
    dsimp only [ptsToU64, ptsToU32, Val.encodeLE]; sep_perm

private theorem signal_message_new_core_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : ValidOtrAddrOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) := by
  let stackArgsBytes :=
    leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
    leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
    leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
  let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
    counter prevCounter ct localIk remoteIk pqMsg
  let v4Spec : BitVec 64 → V4CallSpec SepProp := fun sp0 =>
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 x8, .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
           .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] =>
          ⌜x0 = ver.zeroExtend 64 ∧ x1 = macKeyPtr ∧ x2 = 32#64 ∧
            x3 = localAddrOptPtr ∧ x4 = remoteAddrPtr ∧ x5 = srkPtr ∧
            x6.truncate 32 = counter ∧ x7.truncate 32 = prevCounter ∧ x8 = sretPtr ∧
            sp0.toNat + 0x30 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
            ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧ pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
            ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
            signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail ∧
            smNewSlotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 120 ∗ ptsTo sp0 .full stackArgsBytes ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
          addrOwn ∗ m.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [] =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAfter ∧
              slotsAvail - smNewSlotsNeed ≤ slotsAfter⌝ ∗
            SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, serializedAddrs)) ∗
            ptsTo sp0 .full stackArgsBytes ∗
            ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ PublicKeyAt srkPtr dqSrk srk ∗
            ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
            IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
            addrOwn ∗ m.Heap physAfter slotsAfter
        | _ => ⌜False⌝ }
  have hStackEq : smNewHints.frameSize + smNewMcs m = smNewStackNeed m := by
    dsimp only [smNewHints, protoSignalMsgNew_hints, smNewMcs, smNewStackNeed]; omega
  have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp (spec := v4Spec)
    (smNew_lowerSound F m hpl hcodecs hrt hm) ?_
  · refine AbiCallOk.conseq (by rw [hStackEq]; exact Nat.le_refl _) ?_ ?_ hAbi
    · intro rb; exact Entails.rfl
    · intro rb _; exact Entails.rfl
  · intro sp0 args ab hLay
    dsimp only [v4Spec]
    split
    · rename_i x8 x0 x1 x2 x3 x4 x5 x6 x7
      have hExt := smNewExt_sound F m wire prost hpl rt hcore hcrypto hcodecs hrt hm
        hsha256 hmemcpy hmemset (frameChunksCallerSp smNewHints.frameSize smNewHints.chunks ab)
      have hsp0 : ab 0 + 416#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0
      have hsp8 : ab 0 + 424#64 = sp0 + 8#64 := hLay.ab0_add_eq_sp0_add 8
      have hsp16 : ab 0 + 432#64 = sp0 + 16#64 := hLay.ab0_add_eq_sp0_add 16
      have hsp24 : ab 0 + 440#64 = sp0 + 24#64 := hLay.ab0_add_eq_sp0_add 24
      have hsp32 : ab 0 + 448#64 = sp0 + 32#64 := hLay.ab0_add_eq_sp0_add 32
      have hsp40 : ab 0 + 456#64 = sp0 + 40#64 := hLay.ab0_add_eq_sp0_add 40
      refine Entails.trans (sepConj_mono_right _ (ProofLib.Arm64.V5.allocaRes_extract_bounds _ _)) ?_
      rw [← ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
      ipm enter as [[pure hpre, [hSret, [hStk, [hMac, [hSrk, [hCt, [hLik, [hRik, [hPq, [hAddr, hHeap]]]]]]]]]], [pure hAbBnd, hAlloca]]
      ipm exit
      have hab0_bnd : (ab 0).toNat + 320 ≤ 2 ^ 64 := hAbBnd 0 { size := 320, align := 16 } rfl
      have h104_bnd : (ab 0 + 104#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rcases hpre with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx6, hx7, rfl,
        hsp_bnd, hmac_bnd, hct_bnd, hpq_bnd, hsret_al, hsret_bnd, hlen_max, hphys, hslots⟩
      have hBudgets := sm_new_budgets_ok ct.length pqMsg.length (ct.length + pqMsg.length + 256)
        physAvail slotsAvail serializedAddrs.isSome (Nat.le_refl _) hphys hslots
      have hsrk_len : srk.serialize.length = 33 := by simp [PublicKey.serialize]
      -- Continuation from B9 (after Stage 1 completes, with addr104Res)
      let paA := if serializedAddrs.isSome then physAvail - mallocPhysCost 36 else physAvail
      let saA := if serializedAddrs.isSome then slotsAvail - mallocSlotsCost 36 else slotsAvail
      have hStage2_5 : ∀ (addr104Res : SepProp) (rkPtr ctTmpPtr pqTmpPtr : BitVec 64) (paD saD : Nat),
          (∀ (R Q : SepProp), AtomSep.IPM.ElimUninit Q →
            (∀ (addrW0 addrW1 addrW2 : BitVec 64),
              (serializedAddrs = none → addrW0 = vecNoneNicheWord) →
              (∀ bs, serializedAddrs = some bs →
                bs.length = 36 ∧ addrW0 = 36#64 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64 ∧ addrW2 = 36#64) →
              (ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
               ptsToU64 (ab 0 + 120#64) .full addrW2 ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗ R) ⊢ Q) →
            (addr104Res ∗ R) ⊢ Q) →
          rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
          (ct.length = 0 → ctTmpPtr = 1#64) →
          (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64) →
          (pqMsg.length = 0 → pqTmpPtr = ctPtr) →
          (pqMsg.length ≠ 0 → pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
          paD = (if pqMsg.length = 0 then
                  (if ct.length = 0 then paA - mallocPhysCost 33 else paA - mallocPhysCost 33 - mallocPhysCost ct.length)
                else
                  (if ct.length = 0 then paA - mallocPhysCost 33 else paA - mallocPhysCost 33 - mallocPhysCost ct.length) -
                    mallocPhysCost pqMsg.length) →
          saD = (if pqMsg.length = 0 then
                  (if ct.length = 0 then saA - mallocSlotsCost 33 else saA - mallocSlotsCost 33 - mallocSlotsCost ct.length)
                else
                  (if ct.length = 0 then saA - mallocSlotsCost 33 else saA - mallocSlotsCost 33 - mallocSlotsCost ct.length) -
                    mallocSlotsCost pqMsg.length) →
          (PublicKeyAt x5 dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
           ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
           (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
           (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
           ptsToU64 (ab 0 + 16#64) .full ctPtr ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
           m.Heap paD saD ∗
           ptsToUninit x8 120 ∗
           (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
            ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗
           ptsTo x1 dqMac (keyToBytes32 macKey) ∗
           IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
           addrOwn ∗ addr104Res ∗
           ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
           ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
           ptsToU64 (ab 0 + 64#64) .full x1 ∗ ptsToU64 (ab 0 + 72#64) .full 32#64 ∗
           ptsToUninit (ab 0 + 80#64) 4 ∗ ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 112 ∗
           ptsToUninit (ab 0 + 240#64) 24 ∗ ptsToUninit (ab 0 + 264#64) 48 ∗
           ptsToUninit (ab 0 + 312#64) 8) ⊢
          smWpBlk (ctx := ctx) F m ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic smNewL1.allocas ab ∗ (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets))
            (fun rets => |==> (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets)
            9
            [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 x5,
             .int .w64 (prevCounter.zeroExtend 64), .int .w64 (counter.zeroExtend 64),
             .int .w64 x8, .int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
             .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr,
             .int .w64 (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)] := by
        intro addr104Res rkPtr ctTmpPtr pqTmpPtr paD saD hMat104 hrk_ne hrk_bnd hctT0 hctTN hpqT0 hpqTN hpaD hsaD
        have hpaD_eq : paD = smNewPaD ct.length pqMsg.length physAvail serializedAddrs.isSome := by
          simpa [smNewPaD, smNewPaC, smNewPaB, paA] using hpaD
        have hsaD_eq : saD = smNewSaD ct.length pqMsg.length slotsAvail serializedAddrs.isSome := by
          simpa [smNewSaD, smNewSaC, smNewSaB, saA] using hsaD
        have hmax58 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
        have hIteSplit : ∀ (c : Prop) [Decidable c] (A B : SepProp),
            (if c then emp else A ∗ B) = ((if c then emp else A) ∗ (if c then emp else B)) := by
          intro c _ A B; by_cases hc : c <;> simp [hc]
        have hStk6Back :
            (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
             ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
             ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ⊢
            ptsTo sp0 .full stackArgsBytes := by
          rw [hsp0, hsp8, hsp16, hsp24, hsp32, hsp40, stackArgs6_split]; exact Entails.rfl
        -- Stage 2: B9 → B16
        refine Entails.trans (by sep_perm) (sm_new_stage2_b9 F m ab _ _ hExt x5 x8 rkPtr ctTmpPtr pqTmpPtr
          ver counter prevCounter ct pqMsg serializedAddrs paD saD addr104Res _ hab0_bnd hlen_max
          (fun c hc => by
            have hB := sm_new_budgets_ok ct.length pqMsg.length c physAvail slotsAvail serializedAddrs.isSome
              (by omega) hphys hslots
            rw [hpaD_eq]; exact hB.2.2.2.2.2.2.2.2.1)
          (fun c hc => by
            have hB := sm_new_budgets_ok ct.length pqMsg.length c physAvail slotsAvail serializedAddrs.isSome
              (by omega) hphys hslots
            rw [hsaD_eq]; exact hB.2.2.2.2.2.2.2.2.2.1)
          hMat104 ?_)
        intro addrW0 addrW1 addrW2 serPtr hdr encLen cap hA0 hA1 hHdrEq hEncEq hCapEq hEncLe hCapLe hSerNe hSerBnd
        have hCap63 : cap < 2 ^ 63 := (sm_cap_le_63 ct.length pqMsg.length cap (by omega) (by omega) hCapLe).1
        have hCapB := sm_new_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail serializedAddrs.isSome
          (by omega) hphys hslots
        have hEncForm : encLen = optBytesFieldLen (some 33) + optU32FieldLen (some counter) +
            optU32FieldLen (some prevCounter) + optBytesFieldLen (some ct.length) +
            optBytesFieldLen (if pqMsg.length = 0 then none else some pqMsg.length) +
            optBytesFieldLen (serializedAddrs.map fun _ => 36) := by
          rw [hEncEq, hHdrEq]; unfold protoWireSignalMessageEncodedLen
          by_cases h : pqMsg.length = 0 <;> cases serializedAddrs <;> simp [h]
        -- Unpack ProtoWireSignalMessageAt (ab 0 + 128) to expose OptWireVecSlotAt (ab 0 + 200)
        refine Entails.trans (by sep_perm : _ ⊢ ProtoWireSignalMessageAt (ab 0 + 128#64) .full hdr ∗ _) ?_
        unfold ProtoWireSignalMessageAt
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun _ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        -- Stage 3a: B16 → B27
        rw [hIteSplit (ct.length = 0) (ptsTo ctTmpPtr .full ct) (m.Block ctTmpPtr ct.length)]
        refine Entails.trans (by sep_perm) (sm_new_stage3a_b16 F m ab _ _ hExt serPtr x8 rkPtr ctTmpPtr pqTmpPtr
          ver srk counter prevCounter ct pqMsg encLen cap _ hCapEq hCap63 (by omega) hrk_bnd (fun h => (hctTN h).2) ?_)
        intro bs10 hBs10Eq hBs10Len
        -- Stage 3b: B27 → B39
        rw [hIteSplit (pqMsg.length = 0) (ptsTo pqTmpPtr .full pqMsg) (m.Block pqTmpPtr pqMsg.length)]
        have hHdrAddr : hdr.addresses = serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩ := by rw [hHdrEq]
        rw [hHdrAddr]
        refine Entails.trans (by sep_perm) (sm_new_stage3b_b27 F m ab _ _ hExt serPtr x8 rkPtr ctTmpPtr pqTmpPtr addrW1
          ver srk counter prevCounter ct pqMsg serializedAddrs bs10 encLen cap _ hCapEq hCap63 (by omega)
          hBs10Eq hBs10Len hEncForm (fun h => (hpqTN h).2)
          (fun bs h => ⟨(hA1 bs h).1, (hA1 bs h).2.2.1, (hA1 bs h).2.2.2.1⟩) ?_)
        intro contentBs hContentEq hContentLen
        -- Stage 4: B39 → B66
        have h264_bnd : (ab 0 + 264#64).toNat + 48 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (264#64 : BitVec 64).toNat = 264 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        refine Entails.trans (by sep_perm) (sm_new_stage4_b39 F m ab _ _ hExt
          x1 ctPtr localIkPtr remoteIkPtr pqMsgPtr serPtr x8 addrW1 dqMac dqCt dqLik dqRik dqPq
          macKey localIk remoteIk ct pqMsg contentBs serializedAddrs encLen cap
          (paD - mallocPhysCost cap) (saD - mallocSlotsCost cap) _
          hCapEq hCap63 hContentLen (by omega) (by omega) (by omega) h264_bnd hmac_bnd hct_bnd hpq_bnd
          (by rw [hpaD_eq]; exact hCapB.2.2.2.2.2.2.2.2.2.2.1)
          (by rw [hsaD_eq]; exact hCapB.2.2.2.2.2.2.2.2.2.2.2.1) ?_)
        intro ctOutPtr pqOutPtr addrOutPtr addrOutLen paFin saFin hctO0 hctON hpqO0 hpqON haO0 haON hpaF hsaF
        -- Stage 5: B66 → B73 / B72 (tailCall)
        refine Entails.trans (by sep_perm : _ ⊢
          ((if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct) ∗
           (if ct.length = 0 then emp else m.Block ctTmpPtr ct.length)) ∗
          ((if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg) ∗
           (if pqMsg.length = 0 then emp else m.Block pqTmpPtr pqMsg.length)) ∗ _) ?_
        rw [← hIteSplit (ct.length = 0) (ptsTo ctTmpPtr .full ct) (m.Block ctTmpPtr ct.length),
            ← hIteSplit (pqMsg.length = 0) (ptsTo pqTmpPtr .full pqMsg) (m.Block pqTmpPtr pqMsg.length)]
        have hpaFinBnd : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ paFin := by
          have h0 := hCapB.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hpaF, hpaD_eq]; split_ifs <;> omega
        have hsaFinBnd : slotsAvail - smNewSlotsNeed ≤ saFin := by
          have h0 := hCapB.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hsaF, hsaD_eq]; split_ifs <;> omega
        have hPostPack :
            (SignalMessageResultOwn m.Block x8 .full
              (.ok (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter ct
                localIk remoteIk pqMsg, serializedAddrs)) ∗
             PublicKeyAt x5 dqSrk srk ∗ m.Heap paFin saFin ∗
             (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
              ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
              ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗
             ptsTo x1 dqMac (keyToBytes32 macKey) ∗ ptsTo ctPtr dqCt ct ∗
             IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
             ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn) ⊢
            (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] [] := by
          dsimp only [v4Spec]
          refine Entails.trans ?_ (sepExists_intro _ paFin)
          refine Entails.trans ?_ (sepExists_intro _ saFin)
          refine pure_sepConj_intro_left ⟨hpaFinBnd, hsaFinBnd⟩ ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
             ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
             ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hStk6Back) ?_
          sep_perm
        refine Entails.trans (by sep_perm) (sm_new_stage5_b66 F m ab _ _ hExt
          x5 x8 rkPtr ctTmpPtr pqTmpPtr serPtr ctOutPtr pqOutPtr addrOutPtr addrOutLen addrW1
          dqSrk ver macKey serializedAddrs srk counter prevCounter ct pqMsg contentBs
          localIk remoteIk cap paFin saFin
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 16#64) .full ctPtr ∗
           ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
           ptsToU64 (ab 0 + 64#64) .full x1 ∗ ptsToUninit (ab 0 + 80#64) 4 ∗
           ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
           ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
           ptsToU64 (ab 0 + 120#64) .full addrW2 ∗
           OptWireVecSlotAt (ab 0 + 128#64) .full hdr.ratchetKey ∗
           OptWireVecSlotAt (ab 0 + 152#64) .full hdr.ciphertext ∗
           OptWireVecSlotAt (ab 0 + 176#64) .full hdr.pqRatchet ∗
           OptWireVecSlotAt (ab 0 + 200#64) .full (serializedAddrs.map fun _ => ⟨36, addrW1, 36⟩) ∗
           OptU32WordAt (ab 0 + 224#64) .full hdr.counter ∗
           OptU32WordAt (ab 0 + 232#64) .full hdr.previousCounter ∗
           ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (ab 0 + 248#64) .full serPtr ∗
           ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 contentBs.length) ∗
           ptsToU64 (ab 0 + 264#64) .full resultOkNeg2Word ∗
           ptsTo (ab 0 + 272#64) .full (computeMac F localIk remoteIk macKey contentBs) ∗
           ptsToUninit (ab 0 + 280#64) 32 ∗ ptsToUninit (ab 0 + 312#64) 8)
          ((ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
            ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗
           ptsTo x1 dqMac (keyToBytes32 macKey) ∗ ptsTo ctPtr dqCt ct ∗
           IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
           ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn)
          (by omega) hContentEq hsret_bnd (by omega) (by omega) hCap63 hSerNe hSerBnd
          hrk_ne (fun h => (hctTN h).1) (fun h => (hpqTN h).1)
          hctO0 hctON hpqO0 hpqON haO0
          (fun ab_ h => ⟨(hA1 ab_ h).1, (hA1 ab_ h).2.2.1, (hA1 ab_ h).2.2.2.1, (haON ab_ h).1, (haON ab_ h).2⟩)
          (by
            refine Entails.trans ?_ (sm_reclaim_stack_320 ab rkPtr ctPtr pqTmpPtr x5 localIkPtr remoteIkPtr x1
              ctTmpPtr pqMsgPtr (if pqMsg.length = 0 then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)
              addrW2 (BitVec.ofNat 64 cap) serPtr (BitVec.ofNat 64 contentBs.length)
              counter prevCounter (BitVec.truncate 32 (ver.zeroExtend 64))
              (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) hdr
              (computeMac F localIk remoteIk macKey contentBs) hab0_bnd (computeMac_len8 _ _ _ _ _))
            rw [hHdrAddr]; sep_perm)
          (AtomSep.bupd_mono (sepConj_mono_right _ hPostPack))
          (Entails.trans hPostPack (AtomSep.bupd_intro _)))
      -- Helper: given addr104Res (either initialized or with uninit tail) + rkPtr, dispatch through sm_new_stage1_b2_b8
      have hDispatchB2B7 : ∀ (addr104Res : SepProp) (rkPtr : BitVec 64),
          (∀ (R Q : SepProp), AtomSep.IPM.ElimUninit Q →
            (∀ (addrW0 addrW1 addrW2 : BitVec 64),
              (serializedAddrs = none → addrW0 = vecNoneNicheWord) →
              (∀ bs, serializedAddrs = some bs →
                bs.length = 36 ∧ addrW0 = 36#64 ∧ addrW1 ≠ 0#64 ∧ addrW1.toNat + 36 ≤ 2 ^ 64 ∧ addrW2 = 36#64) →
              (ptsToU128 (ab 0 + 104#64) .full (addrW0.zeroExtend 128 ||| (addrW1.zeroExtend 128 <<< 64)) ∗
               ptsToU64 (ab 0 + 120#64) .full addrW2 ∗ optAddrBufOwn m.Block addrW1 serializedAddrs ∗ R) ⊢ Q) →
            (addr104Res ∗ R) ⊢ Q) →
          rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
          (PublicKeyAt x5 dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
           ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
           ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗
           m.Heap (paA - mallocPhysCost 33) (saA - mallocSlotsCost 33) ∗
           ptsToUninit x8 120 ∗
           (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
            ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗
           ptsTo x1 dqMac (keyToBytes32 macKey) ∗
           IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
           addrOwn ∗ addr104Res ∗
           ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
           ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗
           ptsToU64 (ab 0 + 64#64) .full x1 ∗ ptsToU64 (ab 0 + 72#64) .full 32#64 ∗
           ptsToUninit (ab 0 + 80#64) 4 ∗ ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 112 ∗
           ptsToUninit (ab 0 + 240#64) 24 ∗ ptsToUninit (ab 0 + 264#64) 48 ∗
           ptsToUninit (ab 0 + 312#64) 8) ⊢
          (if (BitVec.ofNat 64 ct.length == 0#64) then
            smWpBlk (ctx := ctx) F m ab
              (fun rets => |==> (midAllocaRes arm64V4Arch.logic smNewL1.allocas ab ∗ (v4Spec sp0).post
                [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
                 .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets))
              (fun rets => |==> (v4Spec sp0).post
                [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
                 .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets)
              7
              [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 x5,
               .int .w64 (prevCounter.zeroExtend 64), .int .w64 (counter.zeroExtend 64),
               .int .w64 x8, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
               .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr]
          else
            smWpBlk (ctx := ctx) F m ab
              (fun rets => |==> (midAllocaRes arm64V4Arch.logic smNewL1.allocas ab ∗ (v4Spec sp0).post
                [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
                 .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets))
              (fun rets => |==> (v4Spec sp0).post
                [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
                 .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets)
              2
              [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 x5,
               .int .w64 (prevCounter.zeroExtend 64), .int .w64 (counter.zeroExtend 64),
               .int .w64 x8, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
               .int .w64 (ab 0 + 320#64), .int .w64 33#64, .int .w64 rkPtr]) := by
        intro addr104Res rkPtr hMat104 hrk_ne hrk_bnd
        exact sm_new_stage1_b2_b8 F m ab _ _ hExt x5 ctPtr pqMsgPtr dqSrk dqCt dqPq srk ct pqMsg
          (prevCounter.zeroExtend 64) (counter.zeroExtend 64) x8 paA saA hct_bnd hpq_bnd
          (by omega) (by omega) hBudgets.2.2.2.2.1 hBudgets.2.2.2.2.2.1
          (by simpa [smNewPaC, smNewPaB, paA] using hBudgets.2.2.2.2.2.2.1)
          (by simpa [smNewSaC, smNewSaB, saA] using hBudgets.2.2.2.2.2.2.2.1) _
          (fun rk' ctTmp pqTmp paD saD hrk' hrkb' hct0 hctN hpq0 hpqN hpaD hsaD =>
            hStage2_5 addr104Res rk' ctTmp pqTmp paD saD hMat104 hrk' hrkb' hct0 hctN hpq0 hpqN hpaD hsaD)
          rkPtr hrk_ne hrk_bnd
      -- Helper for B6 (x3 = 0#64, serializedAddrs = none)
      have hDoB6 : x3 = 0#64 → serializedAddrs = none →
          (ptsToUninit x8 120 ∗
           (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
            ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗
           ptsTo x1 dqMac (keyToBytes32 macKey) ∗ PublicKeyAt x5 dqSrk srk ∗
           ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
           IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
           addrOwn ∗ m.Heap physAvail slotsAvail ∗
           ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
           ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗
           ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗ ptsToU64 (ab 0 + 64#64) .full x1 ∗
           ptsToU64 (ab 0 + 72#64) .full 32#64 ∗ ptsToUninit (ab 0 + 80#64) 4 ∗
           ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
           ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToUninit (ab 0 + 104#64) 24 ∗ ptsToUninit (ab 0 + 128#64) 112 ∗
           ptsToUninit (ab 0 + 240#64) 24 ∗ ptsToUninit (ab 0 + 264#64) 48 ∗
           ptsToUninit (ab 0 + 312#64) 8) ⊢
          smWpBlk (ctx := ctx) F m ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic smNewL1.allocas ab ∗ (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets))
            (fun rets => |==> (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets)
            6
            [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 x5,
             .int .w64 (prevCounter.zeroExtend 64), .int .w64 (counter.zeroExtend 64),
             .int .w64 x8, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
             .int .w64 (ab 0 + 320#64)] := by
        intro _ hSer
        have hpaA_eq : paA = physAvail := by simp [paA, hSer]
        have hsaA_eq : saA = slotsAvail := by simp [saA, hSer]
        have h104split : ptsToUninit (ab 0 + 104#64) 24 ⊢
            (ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 16) := by
          simpa [BitVec.add_assoc] using
            AtomSep.IPM.ptsToUninit_slice0 (Prop_ := SepProp) (base := ab 0 + 104#64) (total := 24) 8 (by decide)
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 104#64) 24 ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ h104split) ?_
        prog_enter; prog_steps_block
        refine sm_step_pkSer hExt x5 dqSrk srk paA saA rfl hBudgets.2.2.1 hBudgets.2.2.2.1
          (by rw [hpaA_eq, hsaA_eq]; sep_cancel; exact Entails.rfl) ?_
        intro rkPtr rkLen
        dsimp only [BoxSliceRegsOwn]; rw [hsrk_len]
        simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
        ipm enter as [[hSrk', [[pure hrkP, [hRkPts, hRkBlk]], [hHeap', hRest]]]]; ipm exit
        rcases hrkP with ⟨_, hrk_ne, hrk_bnd, rfl⟩
        prog_steps_block
        have hD := hDispatchB2B7
          (ptsToU64 (ab 0 + 104#64) .full vecNoneNicheWord ∗ ptsToUninit (ab 0 + 112#64) 16) rkPtr
          (fun R Q hElim hK => by
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 112#64) 16 ∗ _) ?_
            refine @AtomSep.IPM.ElimUninit.elim_uninit SepProp _ Q hElim (ab 0 + 112#64) 16 _ fun tail hTL => ?_
            change (ptsTo (ab 0 + 112#64) .full tail ∗ _) ⊢ Q
            rw [ptsTo_16_to_u64_pair (ab 0 + 112#64) tail hTL]
            refine Entails.trans ?_ (hK vecNoneNicheWord (word64OfBytesLE (tail.take 8) 0)
              (word64OfBytesLE (tail.drop 8) 0) (fun _ => rfl) (fun _ h => by simp [hSer] at h))
            dsimp only [optAddrBufOwn]; rw [hSer, ptsToU128_eq_u64_pair]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          hrk_ne hrk_bnd
        have hFlip : ∀ (b : Bool) (P Q : SepProp), (if (!b) = true then P else Q) = (if b = true then Q else P) := by
          intro b P Q; cases b <;> rfl
        rw [show (BitVec.ofNat 64 ct.length != 0#64) = !(BitVec.ofNat 64 ct.length == 0#64) from rfl, hFlip]
        refine Entails.trans ?_ hD
        dsimp only [ptsToU64, Val.encodeLE]; sep_perm
      -- Helper for B1 (x3 ≠ 0#64, with ProtocolAddressOwn pair)
      have hDoB1 : ∀ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32) (Raddr : SepProp),
          serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev →
          (ProtocolAddressOwn m.Block x3 dqL lName lDev ∗ ProtocolAddressOwn m.Block x4 dqR rName rDev ∗ Raddr ⊢ addrOwn) →
          (ptsToUninit x8 120 ∗
           (ptsToU64 (ab 0 + 416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 ct.length) ∗
            ptsToU64 (ab 0 + 432#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 440#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 448#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗
           ptsTo x1 dqMac (keyToBytes32 macKey) ∗ PublicKeyAt x5 dqSrk srk ∗
           ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
           IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
           ProtocolAddressOwn m.Block x3 dqL lName lDev ∗ ProtocolAddressOwn m.Block x4 dqR rName rDev ∗ Raddr ∗
           m.Heap physAvail slotsAvail ∗
           ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
           ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToU64 (ab 0 + 48#64) .full localIkPtr ∗
           ptsToU64 (ab 0 + 56#64) .full remoteIkPtr ∗ ptsToU64 (ab 0 + 64#64) .full x1 ∗
           ptsToU64 (ab 0 + 72#64) .full 32#64 ∗ ptsToUninit (ab 0 + 80#64) 4 ∗
           ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (ver.zeroExtend 64)) ∗
           ptsToU64 (ab 0 + 88#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToUninit (ab 0 + 104#64) 24 ∗ ptsToUninit (ab 0 + 128#64) 112 ∗
           ptsToUninit (ab 0 + 240#64) 24 ∗ ptsToUninit (ab 0 + 264#64) 48 ∗
           ptsToUninit (ab 0 + 312#64) 8) ⊢
          smWpBlk (ctx := ctx) F m ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic smNewL1.allocas ab ∗ (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets))
            (fun rets => |==> (v4Spec sp0).post
              [.int .w64 x8, .int .w64 (ver.zeroExtend 64), .int .w64 x1, .int .w64 32#64,
               .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets)
            1
            [.int .w64 x3, .int .w64 x4, .int .w64 (BitVec.ofNat 64 ct.length), .int .w64 x5,
             .int .w64 (prevCounter.zeroExtend 64), .int .w64 (counter.zeroExtend 64),
             .int .w64 x8, .int .w64 ctPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
             .int .w64 (ab 0 + 320#64)] := by
        intro dqL dqR lName rName lDev rDev Raddr hSer hPackAddr
        prog_enter; prog_steps_block
        refine sm_step_serAddr hExt (ab 0 + 104#64) x3 x4 dqL dqR lName rName lDev rDev physAvail slotsAvail
          rfl h104_bnd hBudgets.1 hBudgets.2.1 (by sep_cancel; exact Entails.rfl) ?_
        rw [← hSer]
        prog_steps_block
        cases hSerEq : serializedAddrs with
        | none =>
          dsimp only [SerializeAddressesPost]
          have hpaA_eq : paA = physAvail := by simp [paA, hSerEq]
          have hsaA_eq : saA = slotsAvail := by simp [saA, hSerEq]
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ tail : List (BitVec 8),
              ⌜(ab 0 + 104#64).toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
              ptsToU64 (ab 0 + 104#64) .full vecNoneNicheWord ∗
              ptsTo (ab 0 + 104#64 + 8#64) .full tail ∗
              m.Heap physAvail slotsAvail) ∗ _) ?_
          rw [AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun tail => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hT => ?_
          refine sm_step_pkSer hExt x5 dqSrk srk paA saA rfl hBudgets.2.2.1 hBudgets.2.2.2.1
            (by rw [hpaA_eq, hsaA_eq]; sep_cancel; exact Entails.rfl) ?_
          intro rkPtr rkLen
          dsimp only [BoxSliceRegsOwn]; rw [hsrk_len]
          simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
          ipm enter as [[hSrk', [[pure hrkP, [hRkPts, hRkBlk]], [hHeap', hRest2]]]]; ipm exit
          rcases hrkP with ⟨_, hrk_ne, hrk_bnd, rfl⟩
          prog_steps_block
          rw [ptsTo_16_to_u64_pair (ab 0 + 104#64 + 8#64) tail hT.2]
          have hD := hDispatchB2B7
            (ptsToU128 (ab 0 + 104#64) .full (vecNoneNicheWord.zeroExtend 128 |||
              ((word64OfBytesLE (tail.take 8) 0).zeroExtend 128 <<< 64)) ∗
             ptsToU64 (ab 0 + 120#64) .full (word64OfBytesLE (tail.drop 8) 0) ∗
             optAddrBufOwn m.Block (word64OfBytesLE (tail.take 8) 0) serializedAddrs) rkPtr
            (fun R Q _ hK => Entails.trans (by sep_perm)
              (hK vecNoneNicheWord (word64OfBytesLE (tail.take 8) 0) (word64OfBytesLE (tail.drop 8) 0)
                (fun _ => rfl) (fun _ h => by simp [hSerEq] at h)))
            hrk_ne hrk_bnd
          refine Entails.trans ?_ hD
          dsimp only [optAddrBufOwn]; rw [hSerEq]
          rw [ptsToU128_eq_u64_pair]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hA := hPackAddr
          refine Entails.trans (by sep_perm : _ ⊢
            (ProtocolAddressOwn m.Block x3 dqL lName lDev ∗
             ProtocolAddressOwn m.Block x4 dqR rName rDev ∗ Raddr) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hA) ?_; sep_perm
        | some addrBs =>
          dsimp only [SerializeAddressesPost]
          have hpaA_eq : paA = physAvail - mallocPhysCost 36 := by simp [paA, hSerEq]
          have hsaA_eq : saA = slotsAvail - mallocSlotsCost 36 := by simp [saA, hSerEq]
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ addrBufPtr : BitVec 64,
              ⌜(ab 0 + 104#64).toNat + 24 ≤ 2 ^ 64 ∧ addrBs.length = 36 ∧
                addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 104#64) .full 36#64 ∗
              ptsToU64 (ab 0 + 104#64 + 8#64) .full addrBufPtr ∗
              ptsToU64 (ab 0 + 104#64 + 16#64) .full 36#64 ∗
              ptsTo addrBufPtr .full addrBs ∗
              m.Block addrBufPtr 36 ∗
              m.Heap (physAvail - mallocPhysCost 36) (slotsAvail - mallocSlotsCost 36)) ∗ _) ?_
          rw [AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun addrBufPtr => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, hABsLen, hAPtrNe, hAPtrBnd⟩ => ?_
          refine sm_step_pkSer hExt x5 dqSrk srk paA saA rfl hBudgets.2.2.1 hBudgets.2.2.2.1
            (by rw [hpaA_eq, hsaA_eq]; sep_cancel; exact Entails.rfl) ?_
          intro rkPtr rkLen
          dsimp only [BoxSliceRegsOwn]; rw [hsrk_len]
          simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
          ipm enter as [[hSrk', [[pure hrkP, [hRkPts, hRkBlk]], [hHeap', hRest2]]]]; ipm exit
          rcases hrkP with ⟨_, hrk_ne, hrk_bnd, rfl⟩
          prog_steps_block
          have hD := hDispatchB2B7
            (ptsToU128 (ab 0 + 104#64) .full ((36#64 : BitVec 64).zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) ∗
             ptsToU64 (ab 0 + 120#64) .full 36#64 ∗
             optAddrBufOwn m.Block addrBufPtr serializedAddrs) rkPtr
            (fun R Q _ hK => Entails.trans (by sep_perm)
              (hK 36#64 addrBufPtr 36#64 (fun h => by simp [hSerEq] at h)
                (fun bs h => by rw [hSerEq] at h; cases h; exact ⟨hABsLen, rfl, hAPtrNe, hAPtrBnd, rfl⟩)))
            hrk_ne hrk_bnd
          refine Entails.trans ?_ hD
          dsimp only [optAddrBufOwn]; rw [hSerEq]
          rw [ptsToU128_eq_u64_pair]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hA := hPackAddr
          refine Entails.trans (by sep_perm : _ ⊢
            (ProtocolAddressOwn m.Block x3 dqL lName lDev ∗
             ProtocolAddressOwn m.Block x4 dqR rName rDev ∗ Raddr) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hA) ?_; sep_perm
      -- Dispatch on ValidOtrAddrOwn
      conv_lhs => rw [stackArgs6_split, ← hsp40, ← hsp32, ← hsp24, ← hsp16, ← hsp8, ← hsp0]
      prog_alloca_split (ab 0) into [8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 4, 4, 8, 8, 24, 112, 24, 48, 8]
      prog_enter
      prog_steps_block
      rw [hx6, hx7]
      rcases haddr with ⟨hx3z, hSer, rfl⟩ | ⟨hx3nz, dqL, dqR, lName, rName, lDev, rDev, hSer, rfl⟩ | rfl
      · simp only [hx3z, beq_self_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (hDoB6 hx3z hSer)
        dsimp only [ptsToU64, ptsToU32, Val.encodeLE, Val.as64]; sep_perm
      · have hne : (x3 == 0#64) = false := beq_false_of_ne hx3nz
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (hDoB1 dqL dqR lName rName lDev rDev emp hSer (by rw [sepConj_emp]; exact Entails.rfl))
        dsimp only [ptsToU64, ptsToU32, Val.encodeLE, Val.as64]; sep_perm
      · by_cases hx3z : x3 = 0#64
        · have hx3eq : (x3 == 0#64) = true := by simp [hx3z]
          simp only [hx3eq, ↓reduceIte]
          conv_lhs => dsimp only [OtrAddressesOwn]; simp only [hx3z, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜serializedAddrs = none⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hSer => ?_
          refine Entails.trans ?_ (hDoB6 hx3z hSer)
          dsimp only [OtrAddressesOwn, ptsToU64, ptsToU32, Val.encodeLE, Val.as64]
          simp only [hx3z, ↓reduceIte]
          refine Entails.trans (pure_sepConj_intro_left hSer Entails.rfl) ?_; sep_perm
        · have hne : (x3 == 0#64) = false := beq_false_of_ne hx3z
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          conv_lhs => dsimp only [OtrAddressesOwn]; simp only [hx3z, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
              ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev⌝ ∗
              ProtocolAddressOwn m.Block x3 dqL lName lDev ∗
              ProtocolAddressOwn m.Block x4 dqR rName rDev) ∗ _) ?_
          simp only [AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun dqL => sepExists_elim fun dqR =>
            sepExists_elim fun lName => sepExists_elim fun rName =>
            sepExists_elim fun lDev => sepExists_elim fun rDev => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hSer => ?_
          refine Entails.trans ?_ (hDoB1 dqL dqR lName rName lDev rDev emp hSer ?_)
          · dsimp only [ptsToU64, ptsToU32, Val.encodeLE, Val.as64]; sep_perm
          · dsimp only [OtrAddressesOwn]; simp only [hx3z, ↓reduceIte]
            refine Entails.trans ?_ (sepExists_intro _ dqL)
            refine Entails.trans ?_ (sepExists_intro _ dqR)
            refine Entails.trans ?_ (sepExists_intro _ lName)
            refine Entails.trans ?_ (sepExists_intro _ rName)
            refine Entails.trans ?_ (sepExists_intro _ lDev)
            refine Entails.trans ?_ (sepExists_intro _ rDev)
            refine pure_sepConj_intro_left hSer ?_; sep_perm
    · exact pure_sepConj_elim_left False.elim

/-- `P032`: `SignalMessage::new` satisfies `signalMessageNewCallSpec` (`0-sorry`). -/
theorem signal_message_new_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) :=
  signal_message_new_core_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey _ serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail (Or.inr (Or.inr rfl))
    hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset

/-- Symbol-addressed `P032` `SignalMessage::new` contract at `pl.symAddr signalMessageNewSym` (`0-sorry`). -/
theorem signal_message_new_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) := by
  rw [show pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id from hpl.sym_42]
  exact signal_message_new_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail hpl rt hcore hcrypto hcodecs
    hrt hm hsha256 hmemcpy hmemset

/-- Symbol-addressed `P032` `SignalMessage::new` contract preserving concrete `addrOwn` without
existential forgetting. -/
theorem signal_message_new_valid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
      (localAddrOptPtr ≠ 0#64 ∧ ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
        serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗ ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) := by
  rw [show pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id from hpl.sym_42]
  exact signal_message_new_core_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail (Or.imp id Or.inl haddr)
    hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
