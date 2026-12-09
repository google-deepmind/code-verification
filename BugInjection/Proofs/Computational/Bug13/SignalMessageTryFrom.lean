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
public import VerifiedLibraries.RustStd
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug13Witness
import LibsignalBinary.Proofs.Protocol.SessionClone0
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto

/-!
# Mutated `SignalMessage::try_from` & `proto::wire::SignalMessage::encode` for `Synthetic/Bug13`

Proves the layout-generic `0-sorry` `AbiCallOk` contracts for the two mutated/newly-emitted code
atoms compiled under `synthetic-signal-msg-canonical-mac`:
1. `bug13_proto_sm_encode_ok`: fast-path pre-reserved `Vec<u8>` contract for
   `proto::wire::SignalMessage::encode::<Vec<u8>>` (`bug13ProtoSmEncodeAtom`) when all 6 fields
   are `some` and non-empty.
2. `bug13_signal_message_try_from_ok`: straight-line canonical-input contract for
   `SignalMessage::try_from` (`bug13SmTryFromAtom`) on `Bug13CanonicalInput bs`, matching
   `bug13SignalMessageTryFrom bs` (`serialized` canonicalized with `(((v & 0xF) << 4) | 4)`).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded StackBelow regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  affine_elim emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro bupd_mono bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustDeallocSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (
  PublicKey ProtoSignalMessage SignalMessage SignalProtocolError
  currentVersion preKyberVersion macLength computeMac serializeContent
)
open CryptoVerification.LibsignalProtoCodec (
  WireType protoSignalCodec encodeBytesField encodeUint32Field encodeKey decodeVarint
  mergeBytes mergeField decodeLoop emptyProtoSignalMessage
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord SpeRuntimeVal SignalProtocolErrorValOwn
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn VecU8CapOwn bytesMergeStepPhys prostBytesMergeSubStack
  prostInt32MergeSpec prostInt32MergeSpec_frameX16 prostInt32MergeSpec_frameX30
  prostBytesMergeVecSpec prostBytesMergeVecSpec_frameX16 prostBytesMergeVecSpec_frameX30
  prostEncodeVarintCapSpec prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds varintLen_eq_encodeVarint_length optU32FieldLen optBytesFieldLen
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWireSignalMessageHdr ProtoWireSignalMessageAt protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec wireSignalMessageEncodedLenSpec_frameX16
  wireSignalMessageEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  protoWireSignalMessageEncodedLen_eq spqrProto_encodeVarint_length
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  vecIntoBoxedSliceBudgetSpec vecIntoBoxedSliceBudgetSpec_frameX16
  vecIntoBoxedSliceBudgetSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smStepPhys smStepSlots smPostPhys smPostSlots
  smTryFromPhysNeed smTryFromSlotsNeed smSubStackNeed smTryFromStackNeed
  reallocPhysCost_le_stepPhys reallocSlotsCost_le_36
  mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSym
  publicKeyDeserializeSpec publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSpeValSpec dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
  reaches_forget_ptsTo reaches_mat_uninit
)
open BugInjection.Proofs.Computational.Tier1b.Bug13Witness (
  bug13SignalMessageTryFrom bug13WireBody bug13SmCanon bug13SpkPubFast
  bug13Ctext bug13PqMsg bug13Addrs bug13AddrsLit
  bug13IdAPubFast bug13IdBPubFast bug13Mk
)

abbrev bug13SmTryFromAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev bug13ProtoSmEncodeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto4wire13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message6encodeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEB9Atom

abbrev mutEncLenWireSmAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId

abbrev mutEncodeVarintAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutBytesMergeAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutInt32MergeAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutDropGlueSpeAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId

abbrev mutIntoBoxedSliceAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutCst8Offa8Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst8_offa8Atom

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  wireSignalMessageEncodedLenSpec_frameX16 wireSignalMessageEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostBytesMergeVecSpec_frameX16 prostBytesMergeVecSpec_frameX30
  prostInt32MergeSpec_frameX16 prostInt32MergeSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30

/-! ## 1. `Bug13CanonicalInput` & Pure Codec Facts -/

/-- Canonical 6-field `SignalMessage` wire body with single-byte lengths and counters (`< 128`),
valid version byte (`0x30 ≤ b0 ≤ 0x4f`), valid `PublicKey`, and 8-byte MAC suffix. -/
@[expose] def Bug13CanonicalInput (bs : List (BitVec 8)) : Prop :=
  ∃ (verByte cByte pByte : BitVec 8) (rkBs ctBs pqBs adBs mac8 : List (BitVec 8))
    (pk : PublicKey),
    0x30 ≤ verByte.toNat ∧ verByte.toNat ≤ 0x4f ∧
    cByte.toNat < 128 ∧ pByte.toNat < 128 ∧
    0 < rkBs.length ∧ rkBs.length < 128 ∧
    0 < ctBs.length ∧ ctBs.length < 128 ∧
    0 < pqBs.length ∧ pqBs.length < 128 ∧
    0 < adBs.length ∧ adBs.length < 128 ∧
    PublicKey.deserialize rkBs = .ok pk ∧
    mac8.length = 8 ∧
    bs = verByte :: (
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
      [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs ++
      mac8)

private theorem encodeVarint_lt128 {n : Nat} (hn : n < 128) :
    CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n) =
      [BitVec.ofNat 8 n] := by
  have hlt : (BitVec.ofNat 64 n).toNat < 128 := by
    rw [BitVec.toNat_ofNat]
    omega
  unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
    CryptoVerification.LibsignalProtoCodec.encodeVarintAux
  simp only [hlt, ↓reduceIte, List.cons.injEq, and_true]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem encodeVarint_u8_lt128 {b : BitVec 8} (hb : b.toNat < 128) :
    CryptoVerification.LibsignalProtoCodec.encodeVarint (b.zeroExtend 64) = [b] := by
  have h1 : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend]
  have h2 : BitVec.ofNat 8 b.toNat = b := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [h1, encodeVarint_lt128 hb, h2]

private theorem encodeBytesField_lt128 (tag : Nat) (tagByte : BitVec 8)
    (htag : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [tagByte])
    {bs : List (BitVec 8)} (hbs : bs.length < 128) :
    encodeBytesField tag (some bs) = [tagByte, BitVec.ofNat 8 bs.length] ++ bs := by
  unfold encodeBytesField
  dsimp only
  rw [htag, encodeVarint_lt128 hbs]
  rfl

private theorem encodeUint32Field_lt128 (tag : Nat) (tagByte : BitVec 8)
    (htag : CryptoVerification.LibsignalProtoCodec.encodeKey tag .varint = [tagByte])
    {b : BitVec 8} (hb : b.toNat < 128) :
    encodeUint32Field tag (some (b.zeroExtend 32)) = [tagByte, b] := by
  unfold encodeUint32Field
  dsimp only
  have hz : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend]
  rw [htag, hz, encodeVarint_u8_lt128 hb]
  rfl

private theorem protoSignalCodec_encode_canon
    {cByte pByte : BitVec 8} {rkBs ctBs pqBs adBs : List (BitVec 8)}
    (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrk : rkBs.length < 128) (hct : ctBs.length < 128)
    (hpq : pqBs.length < 128) (had : adBs.length < 128) :
    protoSignalCodec.encode
      { ratchetKey := some rkBs
        counter := some (cByte.zeroExtend 32)
        previousCounter := some (pByte.zeroExtend 32)
        ciphertext := some ctBs
        pqRatchet := some pqBs
        addresses := some adBs } =
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
      [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs := by
  unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
  dsimp only
  rw [encodeBytesField_lt128 1 0x0a#8 rfl hrk,
      encodeUint32Field_lt128 2 0x10#8 rfl hc,
      encodeUint32Field_lt128 3 0x18#8 rfl hp,
      encodeBytesField_lt128 4 0x22#8 rfl hct,
      encodeBytesField_lt128 5 0x2a#8 rfl hpq,
      encodeBytesField_lt128 6 0x32#8 rfl had]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem bug13WireBody_canonical : Bug13CanonicalInput bug13WireBody := by
  have hrk_len : (⟨bug13SpkPubFast⟩ : PublicKey).serialize.length = 33 := by
    simp [PublicKey.serialize]
  have hrk_des : PublicKey.deserialize (⟨bug13SpkPubFast⟩ : PublicKey).serialize =
      .ok ⟨bug13SpkPubFast⟩ := by
    unfold PublicKey.serialize PublicKey.deserialize
    simp only [CryptoGames.LibsignalSession.djbType, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  have hct_len : bug13Ctext.length = 16 := by
    dsimp only [bug13Ctext, CryptoGames.LibsignalSession.aesCbcEncrypt,
      BugInjection.Proofs.Computational.Tier1b.Bug13Witness.bug13Plaintext]
    have h1 : ∀ b : CryptoGames.CBC.Block, (CryptoGames.CBC.blockToBytesLE b).length = 16 := fun _ => by
      simp [CryptoGames.CBC.blockToBytesLE]
    have h2 := ((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoVerification.SignalSession.realCrypto.E 1).enc
      (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList_length
    rw [List.length_flatMap]
    have hmap : (((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoVerification.SignalSession.realCrypto.E 1).enc
        (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList.map
        fun b => (CryptoGames.CBC.blockToBytesLE b).length) = [16] := by
      cases hxs : ((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoVerification.SignalSession.realCrypto.E 1).enc
          (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList with
      | nil => rw [hxs] at h2; cases h2
      | cons a tl =>
        rw [hxs] at h2
        cases tl with
        | nil => simp [h1]
        | cons _ _ => simp [CryptoGames.CBC.nBlocks] at h2
    rw [hmap]; rfl
  have haddrs : bug13Addrs = some bug13AddrsLit := by
    unfold bug13Addrs CryptoVerification.E2E.serializedPartyAddresses
    have hA : CryptoVerification.LibsignalTripleRatchetRepr.utf8
        (CryptoVerification.E2E.partyAddressName .A) =
        Arm64.Process.bytesOfString (CryptoVerification.SignalSession.partyAddress .A).name :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
        (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair
          LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress .A)
    have hB : CryptoVerification.LibsignalTripleRatchetRepr.utf8
        (CryptoVerification.E2E.partyAddressName .B) =
        Arm64.Process.bytesOfString (CryptoVerification.SignalSession.partyAddress .B).name :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
        (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair
          LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress .B)
    rw [hA, hB]
    unfold CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
    rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
    decide
  set macBs := computeMac CryptoVerification.SignalSession.realCrypto.F
    ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
    (0x44#8 :: protoSignalCodec.encode
      { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
        counter := some 0#32
        previousCounter := some 0#32
        ciphertext := some bug13Ctext
        pqRatchet := some bug13PqMsg
        addresses := bug13Addrs })
  refine ⟨0x4f#8, 0#8, 0#8, (⟨bug13SpkPubFast⟩ : PublicKey).serialize,
    bug13Ctext, bug13PqMsg, bug13AddrsLit, macBs, ⟨bug13SpkPubFast⟩,
    by decide, by decide, by decide, by decide,
    by omega, by omega,
    by rw [hct_len]; decide, by rw [hct_len]; decide,
    by decide, by decide, by decide, by decide,
    hrk_des, CryptoGames.LibsignalSM.Proofs.Correctness.computeMac_length _ _ _ _ _, ?_⟩
  change 0x4f#8 :: (protoSignalCodec.encode
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some bug13Ctext
      pqRatchet := some bug13PqMsg
      addresses := bug13Addrs } ++ macBs) = _
  rw [haddrs]
  have henc := protoSignalCodec_encode_canon (cByte := 0#8) (pByte := 0#8)
    (rkBs := (⟨bug13SpkPubFast⟩ : PublicKey).serialize)
    (ctBs := bug13Ctext) (pqBs := bug13PqMsg) (adBs := bug13AddrsLit)
    (by decide) (by decide) (by omega) (by rw [hct_len]; decide)
    (by decide) (by decide)
  change 0x4f#8 :: (protoSignalCodec.encode
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      counter := some ((0#8 : BitVec 8).zeroExtend 32)
      previousCounter := some ((0#8 : BitVec 8).zeroExtend 32)
      ciphertext := some bug13Ctext
      pqRatchet := some bug13PqMsg
      addresses := some bug13AddrsLit } ++ macBs) = _
  rw [henc]

/-! ## 2. Fast-Path Pre-Reserved Contract for `bug13ProtoSmEncodeAtom` -/

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  bv_omega

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
  AtomSep.readSlice_zero_full (by simp)

private theorem bv64_add_bound {p : BitVec 64} {off n cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64) (h : off + n ≤ cap) :
    (p + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have := Nat.mod_le (p.toNat + off) (2 ^ 64)
  omega

private theorem cap_cmn1_ne_true {c : Nat} (hc : c < 2 ^ 63) :
    (BitVec.ofNat 64 c + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem ofNat64_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  omega

private theorem nat_xor_pow_sub_one : ∀ (k n : Nat), n < 2 ^ k → n ^^^ (2 ^ k - 1) = 2 ^ k - 1 - n
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | k + 1, n, hn => by
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
    have ih := nat_xor_pow_sub_one k (n / 2) hdiv
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h1 : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [hpow]; omega
      rw [h1]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hs : (2 ^ (k + 1) - 1 - n) % 2 = 1 := by rw [hpow]; omega
        simp [hm, hs]
      · have hs : (2 ^ (k + 1) - 1 - n) % 2 = 0 := by rw [hpow]; omega
        simp [hm, hs]
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 by rw [hpow]; omega,
          show (2 ^ (k + 1) - 1 - n) / 2 = 2 ^ k - 1 - n / 2 by rw [hpow]; omega,
          ← Nat.testBit_xor, ih]

private theorem xor_max_isize_ge {initLen encLen cap : Nat}
    (hfit : initLen + encLen ≤ cap) (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 encLen ≤ BitVec.ofNat 64 initLen ^^^ 0x7fffffffffffffff#64 := by
  have h1 : (BitVec.ofNat 64 initLen ^^^ 0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 - initLen := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide]
    exact nat_xor_pow_sub_one 63 initLen (by omega)
  rw [BitVec.le_def, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem zeroExtend64_trunc32_zeroExtend64 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) =
      BitVec.zeroExtend 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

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

/-- Wire header with all 6 fields populated (`some`, non-empty byte slices). -/
@[expose] def bug13WireHdr (rkCap : Nat) (rkBuf : BitVec 64) (rkLen : Nat)
    (ctCap : Nat) (ctBuf : BitVec 64) (ctLen : Nat)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqLen : Nat)
    (adCap : Nat) (adBuf : BitVec 64) (adLen : Nat)
    (ctr prevCtr : BitVec 32) : ProtoWireSignalMessageHdr where
  ratchetKey := some ⟨rkCap, rkBuf, rkLen⟩
  ciphertext := some ⟨ctCap, ctBuf, ctLen⟩
  pqRatchet := some ⟨pqCap, pqBuf, pqLen⟩
  addresses := some ⟨adCap, adBuf, adLen⟩
  counter := some ctr
  previousCounter := some prevCtr

/-- Straight-line pre-reserved `proto::wire::SignalMessage::encode::<Vec<u8>>` specification
when all 6 fields are `some` with non-empty byte slices and `initBs.length + encLen ≤ cap`. -/
@[expose] def bug13ProtoSmEncodeSpec
    (sretPtr msgPtr vecPtr bufPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (dqRk dqCt dqPq dqAd : Dfrac) (rkBs ctBs pqBs adBs : List (BitVec 8))
    (ctr prevCtr : BitVec 32) (cap : Nat) (initBs : List (BitVec 8)) : AbiSpec :=
  let hdr := bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
    pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr
  let pm : ProtoSignalMessage :=
    { ratchetKey := some rkBs, counter := some ctr, previousCounter := some prevCtr,
      ciphertext := some ctBs, pqRatchet := some pqBs, addresses := some adBs }
  { stackNeed := 128
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
        sretPtr.toNat + 8 ≤ 2 ^ 64 ∧
        0 < rkBs.length ∧ rkBs.length < 2 ^ 63 ∧ rkBuf.toNat + rkBs.length ≤ 2 ^ 64 ∧
        0 < ctBs.length ∧ ctBs.length < 2 ^ 63 ∧ ctBuf.toNat + ctBs.length ≤ 2 ^ 64 ∧
        0 < pqBs.length ∧ pqBs.length < 2 ^ 63 ∧ pqBuf.toNat + pqBs.length ≤ 2 ^ 64 ∧
        0 < adBs.length ∧ adBs.length < 2 ^ 63 ∧ adBuf.toNat + adBs.length ≤ 2 ^ 64 ∧
        initBs.length + protoWireSignalMessageEncodedLen hdr ≤ cap⌝ ∗
      ptsToUninit sretPtr 8 ∗
      ProtoWireSignalMessageAt msgPtr dqMsg hdr ∗
      ptsTo rkBuf dqRk rkBs ∗ ptsTo ctBuf dqCt ctBs ∗
      ptsTo pqBuf dqPq pqBs ∗ ptsTo adBuf dqAd adBs ∗
      VecU8CapOwn vecPtr bufPtr cap initBs
    post := fun _ _ =>
      ptsToU64 sretPtr .full 0#64 ∗
      ProtoWireSignalMessageAt msgPtr dqMsg hdr ∗
      ptsTo rkBuf dqRk rkBs ∗ ptsTo ctBuf dqCt ctBs ∗
      ptsTo pqBuf dqPq pqBs ∗ ptsTo adBuf dqAd adBs ∗
      VecU8CapOwn vecPtr bufPtr cap (initBs ++ protoSignalCodec.encode pm) }

#derive_abi_frames bug13ProtoSmEncodeSpec

attribute [local simp] bug13ProtoSmEncodeSpec_frameX16 bug13ProtoSmEncodeSpec_frameX30

private theorem protoSignalCodec_encode_6fields
    (rkBs ctBs pqBs adBs : List (BitVec 8)) (ctr prevCtr : BitVec 32) :
    protoSignalCodec.encode
      { ratchetKey := some rkBs, counter := some ctr, previousCounter := some prevCtr,
        ciphertext := some ctBs, pqRatchet := some pqBs, addresses := some adBs } =
      ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 rkBs.length) ++ rkBs) ++
      ([0x10#8] ++ encodeVarint (ctr.zeroExtend 64)) ++
      ([0x18#8] ++ encodeVarint (prevCtr.zeroExtend 64)) ++
      ([0x22#8] ++ encodeVarint (BitVec.ofNat 64 ctBs.length) ++ ctBs) ++
      ([0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqBs.length) ++ pqBs) ++
      ([0x32#8] ++ encodeVarint (BitVec.ofNat 64 adBs.length) ++ adBs) := by
  unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
  dsimp only
  rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) rfl rkBs,
      encodeUint32Field_eq_spqr (tag := 2) (tagByte := 0x10#8) rfl ctr,
      encodeUint32Field_eq_spqr (tag := 3) (tagByte := 0x18#8) rfl prevCtr,
      encodeBytesField_eq_spqr (tag := 4) (tagByte := 0x22#8) rfl ctBs,
      encodeBytesField_eq_spqr (tag := 5) (tagByte := 0x2a#8) rfl pqBs,
      encodeBytesField_eq_spqr (tag := 6) (tagByte := 0x32#8) rfl adBs]

private theorem elim_pure6 {P1 P2 P3 P4 P5 P6 : Prop} {A1 A2 A3 A4 A5 A6 R : SepProp}
    (h : P1 → P2 → P3 → P4 → P5 → P6 → (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6) ⊢ R) :
    ((⌜P1⌝ ∗ A1) ∗ (⌜P2⌝ ∗ A2) ∗ (⌜P3⌝ ∗ A3) ∗ (⌜P4⌝ ∗ A4) ∗ (⌜P5⌝ ∗ A5) ∗ (⌜P6⌝ ∗ A6)) ⊢ R := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜P1⌝ ∗ ⌜P2⌝ ∗ ⌜P3⌝ ∗ ⌜P4⌝ ∗ ⌜P5⌝ ∗ ⌜P6⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6)) ?_
  exact pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 =>
    pure_sepConj_elim_left fun h3 => pure_sepConj_elim_left fun h4 =>
    pure_sepConj_elim_left fun h5 => pure_sepConj_elim_left fun h6 => h h1 h2 h3 h4 h5 h6

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- `0-sorry` straight-line contract for `bug13ProtoSmEncodeAtom` on pre-reserved `Vec<u8>`. -/
theorem bug13_proto_sm_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr msgPtr vecPtr bufPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (dqRk dqCt dqPq dqAd : Dfrac) (rkBs ctBs pqBs adBs : List (BitVec 8))
    (ctr prevCtr : BitVec 32) (cap : Nat) (initBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bug13ProtoSmEncodeAtom pl)
    (hno_ven : ∀ off, pl.veneerAt bug13ProtoSmEncodeAtom.id off = none)
    (henclen : ∀ ptr dq msg,
      AbiCallOk onExit (pl.atomAddr mutEncLenWireSmAtomId) ctx
        (wireSignalMessageEncodedLenSpec ptr dq msg))
    (hvarint : ∀ val vPtr bPtr c bs,
      AbiCallOk onExit (pl.atomAddr mutEncodeVarintAtomId) ctx
        (prostEncodeVarintCapSpec val vPtr bPtr c bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr bug13ProtoSmEncodeAtom.id) ctx
      (bug13ProtoSmEncodeSpec sretPtr msgPtr vecPtr bufPtr dqMsg
        rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf dqRk dqCt dqPq dqAd
        rkBs ctBs pqBs adBs ctr prevCtr cap initBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [bug13ProtoSmEncodeSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret8, hrkPos, hrk63, hrkBnd,
    hctPos, hct63, hctBnd, hpqPos, hpq63, hpqBnd, hadPos, had63, hadBnd, hfit⟩
  let hdr := bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
    pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr
  let encLen := protoWireSignalMessageEncodedLen hdr
  change initBs.length + encLen ≤ cap at hfit
  let v1 := encodeVarint (BitVec.ofNat 64 rkBs.length)
  let v2 := encodeVarint (ctr.zeroExtend 64)
  let v3 := encodeVarint (prevCtr.zeroExtend 64)
  let v4 := encodeVarint (BitVec.ofNat 64 ctBs.length)
  let v5 := encodeVarint (BitVec.ofNat 64 pqBs.length)
  let v6 := encodeVarint (BitVec.ofNat 64 adBs.length)
  have hv1 : v1.length = varintLen (BitVec.ofNat 64 rkBs.length) := spqrProto_encodeVarint_length _
  have hv2 : v2.length = varintLen (ctr.zeroExtend 64) := spqrProto_encodeVarint_length _
  have hv3 : v3.length = varintLen (prevCtr.zeroExtend 64) := spqrProto_encodeVarint_length _
  have hv4 : v4.length = varintLen (BitVec.ofNat 64 ctBs.length) := spqrProto_encodeVarint_length _
  have hv5 : v5.length = varintLen (BitVec.ofNat 64 pqBs.length) := spqrProto_encodeVarint_length _
  have hv6 : v6.length = varintLen (BitVec.ofNat 64 adBs.length) := spqrProto_encodeVarint_length _
  have henc_sum : encLen =
      (1 + v1.length + rkBs.length) + (1 + v2.length) + (1 + v3.length) +
      (1 + v4.length + ctBs.length) + (1 + v5.length + pqBs.length) +
      (1 + v6.length + adBs.length) := by
    dsimp only [encLen, hdr, bug13WireHdr, protoWireSignalMessageEncodedLen,
      optBytesFieldLen, optU32FieldLen, Option.map]
    rw [hv1, hv2, hv3, hv4, hv5, hv6]
  have hvec_peek : VecU8CapOwn vecPtr bufPtr cap initBs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ initBs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      VecU8CapOwn vecPtr bufPtr cap initBs := by
    unfold VecU8CapOwn
    exact pure_sepConj_elim_left fun hp =>
      pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
  sep_rw [hvec_peek]
  sym_open_inv as ⟨hvecBnd, hinitLe, hcapPos, hcap63, hbufNe, hbufBnd⟩
  have hcap64 : cap < 2 ^ 64 := by omega
  have hmsg_peek : ProtoWireSignalMessageAt msgPtr dqMsg hdr ⊢
      ⌜msgPtr.toNat + 0x70 ≤ 2 ^ 64 ∧ rkCap < 2 ^ 63 ∧ ctCap < 2 ^ 63 ∧
        pqCap < 2 ^ 63 ∧ adCap < 2 ^ 63⌝ ∗
      ProtoWireSignalMessageAt msgPtr dqMsg hdr := by
    unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt
    dsimp only [hdr, bug13WireHdr]
    refine pure_sepConj_elim_left fun hmp =>
      elim_pure6 fun ⟨hrk24, hrkC, hrkL⟩ ⟨hct24, hctC, hctL⟩ ⟨hpq24, hpqC, hpqL⟩
        ⟨had24, hadC, hadL⟩ hctr8 hprev8 => ?_
    refine pure_sepConj_intro_left ⟨hmp, hrkC, hctC, hpqC, hadC⟩ ?_
    refine pure_sepConj_intro_left hmp ?_
    exact sepConj_mono (pure_sepConj_intro_left ⟨hrk24, hrkC, hrkL⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨hct24, hctC, hctL⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨hpq24, hpqC, hpqL⟩ Entails.rfl)
          (sepConj_mono (pure_sepConj_intro_left ⟨had24, hadC, hadL⟩ Entails.rfl)
            (sepConj_mono (pure_sepConj_intro_left hctr8 Entails.rfl)
              (pure_sepConj_intro_left hprev8 Entails.rfl)))))
  sep_rw [hmsg_peek]
  sym_open_inv as ⟨hmsgBnd, hrkC63, hctC63, hpqC63, hadC63⟩
  have hven24 := hno_ven 0x24
  have hven90 := hno_ven 0x90
  have hvenBC := hno_ven 0xbc
  have hvenFC := hno_ven 0xfc
  have hven154 := hno_ven 0x154
  have hven194 := hno_ven 0x194
  have hven1C0 := hno_ven 0x1c0
  have hven208 := hno_ven 0x208
  have hven234 := hno_ven 0x234
  have hven27C := hno_ven 0x27c
  have hven2A8 := hno_ven 0x2a8
  -- Allocate 64-byte stack frame & step prologue to `bl encoded_len` (`0x24`).
  sym_stack_alloc 64
  stack_frame split (rb0.sp - 64#64) [16, 16, 16, 16]
  sym_steps
  have henc_lt64 : protoWireSignalMessageEncodedLen hdr < 2 ^ 64 := by
    change encLen < 2 ^ 64; omega
  sym_call (henclen msgPtr dqMsg hdr)
  have hsimd := simdCsEq_step (simdCsEq_refl rb0) hcs
  sym_open_inv as ⟨hx0_enc⟩
  rw [hx0_enc]
  -- Unfold `ProtoWireSignalMessageAt` for direct field reads across fields 1..6.
  have hmsg_open : ProtoWireSignalMessageAt msgPtr dqMsg hdr ⊢
      ptsToU64 msgPtr dqMsg (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (msgPtr + 8#64) dqMsg rkBuf ∗
      ptsToU64 (msgPtr + 16#64) dqMsg (BitVec.ofNat 64 rkBs.length) ∗
      ptsToU64 (msgPtr + 0x18#64) dqMsg (BitVec.ofNat 64 ctCap) ∗
      ptsToU64 (msgPtr + 0x20#64) dqMsg ctBuf ∗
      ptsToU64 (msgPtr + 0x28#64) dqMsg (BitVec.ofNat 64 ctBs.length) ∗
      ptsToU64 (msgPtr + 0x30#64) dqMsg (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (msgPtr + 0x38#64) dqMsg pqBuf ∗
      ptsToU64 (msgPtr + 0x40#64) dqMsg (BitVec.ofNat 64 pqBs.length) ∗
      ptsToU64 (msgPtr + 0x48#64) dqMsg (BitVec.ofNat 64 adCap) ∗
      ptsToU64 (msgPtr + 0x50#64) dqMsg adBuf ∗
      ptsToU64 (msgPtr + 0x58#64) dqMsg (BitVec.ofNat 64 adBs.length) ∗
      ptsToU32 (msgPtr + 0x60#64) dqMsg 1#32 ∗
      ptsToU32 (msgPtr + 0x64#64) dqMsg ctr ∗
      ptsToU32 (msgPtr + 0x68#64) dqMsg 1#32 ∗
      ptsToU32 (msgPtr + 0x6c#64) dqMsg prevCtr := by
    unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt
    dsimp only [hdr, bug13WireHdr]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_elim_left fun _ => elim_pure6 fun _ _ _ _ _ _ => by sep_perm
  have hmsg_close :
      (ptsToU64 msgPtr dqMsg (BitVec.ofNat 64 rkCap) ∗
       ptsToU64 (msgPtr + 8#64) dqMsg rkBuf ∗
       ptsToU64 (msgPtr + 16#64) dqMsg (BitVec.ofNat 64 rkBs.length) ∗
       ptsToU64 (msgPtr + 0x18#64) dqMsg (BitVec.ofNat 64 ctCap) ∗
       ptsToU64 (msgPtr + 0x20#64) dqMsg ctBuf ∗
       ptsToU64 (msgPtr + 0x28#64) dqMsg (BitVec.ofNat 64 ctBs.length) ∗
       ptsToU64 (msgPtr + 0x30#64) dqMsg (BitVec.ofNat 64 pqCap) ∗
       ptsToU64 (msgPtr + 0x38#64) dqMsg pqBuf ∗
       ptsToU64 (msgPtr + 0x40#64) dqMsg (BitVec.ofNat 64 pqBs.length) ∗
       ptsToU64 (msgPtr + 0x48#64) dqMsg (BitVec.ofNat 64 adCap) ∗
       ptsToU64 (msgPtr + 0x50#64) dqMsg adBuf ∗
       ptsToU64 (msgPtr + 0x58#64) dqMsg (BitVec.ofNat 64 adBs.length) ∗
       ptsToU32 (msgPtr + 0x60#64) dqMsg 1#32 ∗
       ptsToU32 (msgPtr + 0x64#64) dqMsg ctr ∗
       ptsToU32 (msgPtr + 0x68#64) dqMsg 1#32 ∗
       ptsToU32 (msgPtr + 0x6c#64) dqMsg prevCtr) ⊢
      ProtoWireSignalMessageAt msgPtr dqMsg hdr := by
    unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt
    dsimp only [hdr, bug13WireHdr]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left hmsgBnd ?_
    have h0 : msgPtr.toNat + 24 ≤ 2 ^ 64 := by omega
    have h18 : (msgPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h30 : (msgPtr + 0x30#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h48 : (msgPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h60 : (msgPtr + 0x60#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
    have h68 : (msgPtr + 0x68#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
    refine Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨h0, hrkC63, hrk63⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨h18, hctC63, hct63⟩ Entails.rfl)
          (sepConj_mono (pure_sepConj_intro_left ⟨h30, hpqC63, hpq63⟩ Entails.rfl)
            (sepConj_mono (pure_sepConj_intro_left ⟨h48, hadC63, had63⟩ Entails.rfl)
              (sepConj_mono (pure_sepConj_intro_left h60 Entails.rfl)
                (pure_sepConj_intro_left h68 Entails.rfl))))))
  sep_rw [hmsg_open]
  -- Field 1 (`0x28..0xc8`): `b.ls 0x58`, `cmn rkCap #1`, `cmp cap len`, push `0x0a`, varint, memcpy.
  sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap initBs (by rw [henc_sum] at hfit; omega)]
  sym_open_inv as ⟨_, _, _, _⟩
  sym_steps
  sym_branch hls
  · -- `b.ls 0x58` TAKEN!
    sym_steps
    sym_branch hrk_none
    · exfalso; rw [cap_cmn1_ne_true hrkC63] at hrk_none; cases hrk_none
    · sym_steps
      sym_branch h1_eq
      · exfalso
        have := cap_ne_len_of_lt (len := initBs.length) (cap := cap)
          (by rw [henc_sum] at hfit; omega) hcap64
        simp [h1_eq] at this
      · sym_steps
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 from rfl,
            bv64_add_ofNat initBs.length 1]
        sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap initBs 0x0a#8 hvecBnd
          (by rw [henc_sum] at hfit; omega) hcap63 hbufNe hbufBnd]
        have hv1_fit : initBs.length + 1 + (encodeVarint (BitVec.ofNat 64 rkBs.length)).length ≤ cap := by
          change initBs.length + 1 + v1.length ≤ cap; rw [henc_sum] at hfit; omega
        sym_call (hvarint (BitVec.ofNat 64 rkBs.length) vecPtr bufPtr cap (initBs ++ [0x0a#8]))
        have hsimd := simdCsEq_step' hsimd hcs
        let b1a := (initBs ++ [0x0a#8]) ++ v1
        sep_rw [vecU8CapOwn_open_copy vecPtr bufPtr cap rkBs.length b1a
          (by simp only [b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_steps
        simp only [readSlice_zero_leBytes64_pair, AtomSep.word64OfBytesLE_append_leBytes64_zero,
          AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
        sym_branch h1_hi
        · exfalso
          try simp only [decide_eq_true_eq] at h1_hi
          exact cap_sub_len_not_lt (used := b1a.length) (n := rkBs.length) (cap := cap)
            (by simp only [b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
            hcap64 (by simpa [b1a] using h1_hi)
        · sym_branch h1_z
          · exfalso; exact ofNat64_ne_zero hrkPos (by omega) (beq_iff_eq.mp h1_z)
          · sym_steps
            have hdst1 : (bufPtr + BitVec.ofNat 64 b1a.length).toNat + (BitVec.ofNat 64 rkBs.length).toNat ≤ 2 ^ 64 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact bv64_add_bound hbufBnd (by omega)
                (by simp only [b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
            have hsrc1 : rkBuf.toNat + (BitVec.ofNat 64 rkBs.length).toNat ≤ 2 ^ 64 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hrkBnd
            sym_call (hmemcpy dqRk rkBs)
            sym_open_inv as ⟨_⟩
            have hsimd := simdCsEq_step' hsimd hcs
            sym_steps to 0xc8
            rw [bv64_add_ofNat b1a.length rkBs.length]
            sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b1a rkBs hvecBnd
              (by simp only [b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
              hcapPos hcap63 hbufNe hbufBnd]
            let b1 := b1a ++ rkBs
            rw [show b1a.length + rkBs.length = b1.length by simp [b1]]
            -- Field 2 (`0xc8..0x100`): counter (`0x10`).
            sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap b1
              (by simp only [b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
            sym_open_inv as ⟨_, _, _, _⟩
            sym_steps
            sym_branch h2_eq
            · exfalso
              have := cap_ne_len_of_lt (len := b1.length) (cap := cap)
                (by simp only [b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega) hcap64
              simp [h2_eq] at this
            · sym_steps
              rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)) = 0x10#8 from rfl,
                  bv64_add_ofNat b1.length 1]
              try rw [zeroExtend64_trunc32_zeroExtend64]
              sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap b1 0x10#8 hvecBnd
                (by simp only [b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                hcap63 hbufNe hbufBnd]
              have hv2_fit : b1.length + 1 + (encodeVarint (ctr.zeroExtend 64)).length ≤ cap := by
                change b1.length + 1 + v2.length ≤ cap
                simp only [b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega
              sym_call (hvarint (ctr.zeroExtend 64) vecPtr bufPtr cap (b1 ++ [0x10#8]))
              have hsimd := simdCsEq_step' hsimd hcs
              let b2 := (b1 ++ [0x10#8]) ++ v2
              -- Field 3 (`0x100..0x158`): previousCounter (`0x18`).
              sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap b2
                (by simp only [b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
              sym_open_inv as ⟨_, _, _, _⟩
              sym_steps
              sym_branch h3_eq
              · exfalso
                have := cap_ne_len_of_lt (len := b2.length) (cap := cap)
                  (by simp only [b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega) hcap64
                simp [h3_eq] at this
              · sym_steps
                rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)) = 0x18#8 from rfl,
                    bv64_add_ofNat b2.length 1]
                try rw [zeroExtend64_trunc32_zeroExtend64]
                sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap b2 0x18#8 hvecBnd
                  (by simp only [b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                  hcap63 hbufNe hbufBnd]
                have hv3_fit : b2.length + 1 + (encodeVarint (prevCtr.zeroExtend 64)).length ≤ cap := by
                  change b2.length + 1 + v3.length ≤ cap
                  simp only [b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega
                sym_call (hvarint (prevCtr.zeroExtend 64) vecPtr bufPtr cap (b2 ++ [0x18#8]))
                have hsimd := simdCsEq_step' hsimd hcs
                let b3 := (b2 ++ [0x18#8]) ++ v3
                -- Field 4 (`0x158..0x1cc`): ciphertext (`0x22`).
                sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap b3
                  (by simp only [b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
                sym_open_inv as ⟨_, _, _, _⟩
                sym_steps
                sym_branch hct_none
                · exfalso; rw [cap_cmn1_ne_true hctC63] at hct_none; cases hct_none
                · sym_steps
                  sym_branch h4_eq
                  · exfalso
                    have := cap_ne_len_of_lt (len := b3.length) (cap := cap)
                      (by simp only [b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega) hcap64
                    simp [h4_eq] at this
                  · sym_steps
                    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 34#64)) = 0x22#8 from rfl,
                        bv64_add_ofNat b3.length 1]
                    sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap b3 0x22#8 hvecBnd
                      (by simp only [b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                      hcap63 hbufNe hbufBnd]
                    have hv4_fit : b3.length + 1 + (encodeVarint (BitVec.ofNat 64 ctBs.length)).length ≤ cap := by
                      change b3.length + 1 + v4.length ≤ cap
                      simp only [b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega
                    sym_call (hvarint (BitVec.ofNat 64 ctBs.length) vecPtr bufPtr cap (b3 ++ [0x22#8]))
                    have hsimd := simdCsEq_step' hsimd hcs
                    let b4a := (b3 ++ [0x22#8]) ++ v4
                    sep_rw [vecU8CapOwn_open_copy vecPtr bufPtr cap ctBs.length b4a
                      (by simp only [b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
                    sym_open_inv as ⟨_, _, _, _⟩
                    sym_steps
                    simp only [readSlice_zero_leBytes64_pair, AtomSep.word64OfBytesLE_append_leBytes64_zero,
                      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
                    sym_branch h4_hi
                    · exfalso
                      try simp only [decide_eq_true_eq] at h4_hi
                      exact cap_sub_len_not_lt (used := b4a.length) (n := ctBs.length) (cap := cap)
                        (by simp only [b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                        hcap64 (by simpa [b4a] using h4_hi)
                    · sym_branch h4_z
                      · exfalso; exact ofNat64_ne_zero hctPos (by omega) (beq_iff_eq.mp h4_z)
                      · sym_steps
                        have hdst4 : (bufPtr + BitVec.ofNat 64 b4a.length).toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          exact bv64_add_bound hbufBnd (by omega)
                            (by simp only [b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                        have hsrc4 : ctBuf.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hctBnd
                        sym_call (hmemcpy dqCt ctBs)
                        sym_open_inv as ⟨_⟩
                        have hsimd := simdCsEq_step' hsimd hcs
                        sym_steps to 0x1cc
                        rw [bv64_add_ofNat b4a.length ctBs.length]
                        sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b4a ctBs hvecBnd
                          (by simp only [b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                          hcapPos hcap63 hbufNe hbufBnd]
                        let b4 := b4a ++ ctBs
                        -- Field 5 (`0x1cc..0x240`): pqRatchet (`0x2a`).
                        sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap b4
                          (by simp only [b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
                        sym_open_inv as ⟨_, _, _, _⟩
                        sym_steps
                        sym_branch hpq_none
                        · exfalso; rw [cap_cmn1_ne_true hpqC63] at hpq_none; cases hpq_none
                        · sym_steps
                          sym_branch h5_eq
                          · exfalso
                            have := cap_ne_len_of_lt (len := b4.length) (cap := cap)
                              (by simp only [b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega) hcap64
                            simp [h5_eq] at this
                          · sym_steps
                            rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 42#64)) = 0x2a#8 from rfl,
                                bv64_add_ofNat b4.length 1]
                            sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap b4 0x2a#8 hvecBnd
                              (by simp only [b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                              hcap63 hbufNe hbufBnd]
                            have hv5_fit : b4.length + 1 + (encodeVarint (BitVec.ofNat 64 pqBs.length)).length ≤ cap := by
                              change b4.length + 1 + v5.length ≤ cap
                              simp only [b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega
                            sym_call (hvarint (BitVec.ofNat 64 pqBs.length) vecPtr bufPtr cap (b4 ++ [0x2a#8]))
                            have hsimd := simdCsEq_step' hsimd hcs
                            let b5a := (b4 ++ [0x2a#8]) ++ v5
                            sep_rw [vecU8CapOwn_open_copy vecPtr bufPtr cap pqBs.length b5a
                              (by simp only [b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
                            sym_open_inv as ⟨_, _, _, _⟩
                            sym_steps
                            simp only [readSlice_zero_leBytes64_pair, AtomSep.word64OfBytesLE_append_leBytes64_zero,
                              AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
                            sym_branch h5_hi
                            · exfalso
                              try simp only [decide_eq_true_eq] at h5_hi
                              exact cap_sub_len_not_lt (used := b5a.length) (n := pqBs.length) (cap := cap)
                                (by simp only [b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                hcap64 (by simpa [b5a] using h5_hi)
                            · sym_branch h5_z
                              · exfalso; exact ofNat64_ne_zero hpqPos (by omega) (beq_iff_eq.mp h5_z)
                              · sym_steps
                                have hdst5 : (bufPtr + BitVec.ofNat 64 b5a.length).toNat + (BitVec.ofNat 64 pqBs.length).toNat ≤ 2 ^ 64 := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                  exact bv64_add_bound hbufBnd (by omega)
                                    (by simp only [b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                have hsrc5 : pqBuf.toNat + (BitVec.ofNat 64 pqBs.length).toNat ≤ 2 ^ 64 := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hpqBnd
                                sym_call (hmemcpy dqPq pqBs)
                                sym_open_inv as ⟨_⟩
                                have hsimd := simdCsEq_step' hsimd hcs
                                sym_steps to 0x240
                                rw [bv64_add_ofNat b5a.length pqBs.length]
                                sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b5a pqBs hvecBnd
                                  (by simp only [b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                  hcapPos hcap63 hbufNe hbufBnd]
                                let b5 := b5a ++ pqBs
                                -- Field 6 (`0x240..0x2b4`): addresses (`0x32`).
                                sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap b5
                                  (by simp only [b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
                                sym_open_inv as ⟨_, _, _, _⟩
                                sym_steps
                                sym_branch had_none
                                · exfalso; rw [cap_cmn1_ne_true hadC63] at had_none; cases had_none
                                · sym_steps
                                  sym_branch h6_eq
                                  · exfalso
                                    have := cap_ne_len_of_lt (len := b5.length) (cap := cap)
                                      (by simp only [b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega) hcap64
                                    simp [h6_eq] at this
                                  · sym_steps
                                    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 50#64)) = 0x32#8 from rfl,
                                        bv64_add_ofNat b5.length 1]
                                    sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap b5 0x32#8 hvecBnd
                                      (by simp only [b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                      hcap63 hbufNe hbufBnd]
                                    have hv6_fit : b5.length + 1 + (encodeVarint (BitVec.ofNat 64 adBs.length)).length ≤ cap := by
                                      change b5.length + 1 + v6.length ≤ cap
                                      simp only [b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega
                                    sym_call (hvarint (BitVec.ofNat 64 adBs.length) vecPtr bufPtr cap (b5 ++ [0x32#8]))
                                    have hsimd := simdCsEq_step' hsimd hcs
                                    let b6a := (b5 ++ [0x32#8]) ++ v6
                                    sep_rw [vecU8CapOwn_open_copy vecPtr bufPtr cap adBs.length b6a
                                      (by simp only [b6a, b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)]
                                    sym_open_inv as ⟨_, _, _, _⟩
                                    sym_steps
                                    simp only [readSlice_zero_leBytes64_pair, AtomSep.word64OfBytesLE_append_leBytes64_zero,
                                      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
                                    sym_branch h6_hi
                                    · exfalso
                                      try simp only [decide_eq_true_eq] at h6_hi
                                      exact cap_sub_len_not_lt (used := b6a.length) (n := adBs.length) (cap := cap)
                                        (by simp only [b6a, b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                        hcap64 (by simpa [b6a] using h6_hi)
                                    · sym_branch h6_z
                                      · exfalso; exact ofNat64_ne_zero hadPos (by omega) (beq_iff_eq.mp h6_z)
                                      · sym_steps
                                        have hdst6 : (bufPtr + BitVec.ofNat 64 b6a.length).toNat + (BitVec.ofNat 64 adBs.length).toNat ≤ 2 ^ 64 := by
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                          exact bv64_add_bound hbufBnd (by omega)
                                            (by simp only [b6a, b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                        have hsrc6 : adBuf.toNat + (BitVec.ofNat 64 adBs.length).toNat ≤ 2 ^ 64 := by
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hadBnd
                                        sym_call (hmemcpy dqAd adBs)
                                        sym_open_inv as ⟨_⟩
                                        have hsimd := simdCsEq_step' hsimd hcs
                                        sym_steps
                                        rw [bv64_add_ofNat b6a.length adBs.length]
                                        sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b6a adBs hvecBnd
                                          (by simp only [b6a, b5, b5a, b4, b4a, b3, b2, b1, b1a, List.length_append, List.length_singleton]; rw [henc_sum] at hfit; omega)
                                          hcapPos hcap63 hbufNe hbufBnd]
                                        sep_rw [hmsg_close]
                                        stack_frame join (rb0.sp - 64#64)
                                        sym_stack_free
                                        have hsimd_end := simdCsEq_v8_15 hsimd
                                        rcases hsimd_end with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
                                        sym_ret
                                        refine Entails.trans ?_ (bupd_intro _)
                                        have hfinal : b6a ++ adBs = initBs ++ protoSignalCodec.encode
                                            { ratchetKey := some rkBs, counter := some ctr,
                                              previousCounter := some prevCtr, ciphertext := some ctBs,
                                              pqRatchet := some pqBs, addresses := some adBs } := by
                                          rw [protoSignalCodec_encode_6fields]
                                          simp only [b6a, b5, b5a, b4, b4a, b3, b2, b1, b1a,
                                            v1, v2, v3, v4, v5, v6, List.append_assoc]
                                        rw [hfinal]; sep_perm
  · -- `b.ls 0x58` NOT taken: impossible since `encLen ≤ 2^63 - 1 - initBs.length`!
    exfalso
    try simp only [decide_eq_false_iff_not] at hls
    exact hls (xor_max_isize_ge hfit hcap63)

/-! ## 3. Canonical-Input `SignalMessage::try_from` Contract (`bug13SmTryFromAtom`) -/

/-- Bundled external callee contracts for `bug13SmTryFromAtom` (layout-generic, decoupled from
`ProtocolCodecsCoreCtx` so it transfers cleanly across `Hooks v2`). -/
structure Bug13TryFromEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded bug13SmTryFromAtom pl
  hcodeEnc : ctx ⊢ CodeAtomLoaded bug13ProtoSmEncodeAtom pl
  hroA8 : ctx ⊢ RODataAtomLoaded mutCst8Offa8Atom pl
  hno_ven : ∀ off, pl.veneerAt bug13SmTryFromAtom.id off = none
  hno_venEnc : ∀ off, pl.veneerAt bug13ProtoSmEncodeAtom.id off = none
  henclen : ∀ ptr dq msg,
    AbiCallOk onExit (pl.atomAddr mutEncLenWireSmAtomId) ctx
      (wireSignalMessageEncodedLenSpec ptr dq msg)
  hvarint : ∀ val vPtr bPtr c bs,
    AbiCallOk onExit (pl.atomAddr mutEncodeVarintAtomId) ctx
      (prostEncodeVarintCapSpec val vPtr bPtr c bs)
  hmemcpy : ∀ dq srcBs,
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hbytesMerge : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa,
    AbiCallOk onExit (pl.atomAddr mutBytesMergeAtomId) ctx
      (prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa)
  hint32Merge : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa,
    AbiCallOk onExit (pl.atomAddr mutInt32MergeAtomId) ctx
      (prostInt32MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        pa sa m.mallocStackNeed)
  hnoAllocShim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
  hdropSpe : ∀ selfPtr rv pa sa,
    AbiCallOk onExit (pl.atomAddr mutDropGlueSpeAtomId) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed)
  hpkDeser : ∀ sretPtr slicePtr dq bs,
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs)
  hintoBoxed : ∀ selfPtr bs pa sa,
    AbiCallOk onExit (pl.atomAddr mutIntoBoxedSliceAtomId) ctx
      (vecIntoBoxedSliceBudgetSpec m.Heap m.Block selfPtr bs pa sa
        (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed)))
  hdealloc : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)

private theorem mergeBytes_lt128 {xs rest : List (BitVec 8)} (hxs : xs.length < 128) :
    mergeBytes .lengthDelimited (BitVec.ofNat 8 xs.length :: (xs ++ rest)) = some (xs, rest) := by
  have hb7 : (BitVec.ofNat 8 xs.length).getLsbD 7 = false := by
    rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.testBit_lt_two_pow (by omega)]
  have hdv := LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.decodeVarint_cons_bit7_false
    (xs ++ rest) hb7
  have hse : (BitVec.ofNat 8 xs.length).signExtend 64 = BitVec.ofNat 64 xs.length := by
    rw [LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.signExtend64_of_bit7_false hb7,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.bytePayload_eq_mod,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 8),
        Nat.mod_eq_of_lt hxs]
  unfold mergeBytes
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, hse]
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [htn, List.length_append, show ¬ (xs.length + rest.length < xs.length) by omega,
    ↓reduceIte, List.take_left, List.drop_left]

private theorem mergeVarintField_lt128 {b : BitVec 8} {rest : List (BitVec 8)} (hb : b.toNat < 128) :
    LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField .varint (b :: rest) =
      some (b.zeroExtend 64, rest) := by
  have hb7 : b.getLsbD 7 = false := by
    rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]
  have hdv := LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.decodeVarint_cons_bit7_false rest hb7
  have hse : b.signExtend 64 = b.zeroExtend 64 := by
    rw [LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.signExtend64_of_bit7_false hb7,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.bytePayload_eq_mod,
        Nat.mod_eq_of_lt hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend]
  unfold LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField
  simp only [beq_self_eq_true, ↓reduceIte, hdv, hse]

private theorem bug13Canonical_tryFrom_ok
    {verByte cByte pByte : BitVec 8} {rkBs ctBs pqBs adBs mac8 : List (BitVec 8)}
    {pk : PublicKey}
    (hvLo : 0x30 ≤ verByte.toNat) (hvHi : verByte.toNat ≤ 0x4f)
    (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrk : rkBs.length < 128) (hct : ctBs.length < 128)
    (hpq : pqBs.length < 128) (had : adBs.length < 128)
    (hpk : PublicKey.deserialize rkBs = .ok pk) (hmac : mac8.length = 8) :
    let protoBs :=
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
      [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
    let bs := verByte :: (protoBs ++ mac8)
    let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
    bug13SignalMessageTryFrom bs = .ok
      { messageVersion := verByte >>> 4
        senderRatchetKey := pk
        counter := cByte.zeroExtend 32
        previousCounter := pByte.zeroExtend 32
        ciphertext := ctBs
        pqRatchet := pqBs
        addresses := some adBs
        serialized := canonVer :: (protoBs ++ mac8) } := by
  intro protoBs bs canonVer
  let pm : ProtoSignalMessage :=
    { ratchetKey := some rkBs
      counter := some (cByte.zeroExtend 32)
      previousCounter := some (pByte.zeroExtend 32)
      ciphertext := some ctBs
      pqRatchet := some pqBs
      addresses := some adBs }
  have henc : protoSignalCodec.encode pm = protoBs :=
    protoSignalCodec_encode_canon hc hp hrk hct hpq had
  have hdec : protoSignalCodec.decode protoBs = some pm := by
    rw [← henc]
    exact CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip pm fun v hv => by
      rcases hv with h | h | h | h <;> dsimp [pm] at h <;> injection h with h <;> subst h <;> omega
  have hlen : bs.length = 1 + protoBs.length + 8 := by
    simp [bs, hmac]; omega
  have hv_eq : (bs.headD 0) >>> 4 = verByte >>> 4 := rfl
  have hv_ge : ¬ (verByte >>> 4 < preKyberVersion) := by
    change ¬ ((verByte >>> 4).toNat < 3)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hv_le : ¬ (currentVersion < verByte >>> 4) := by
    change ¬ (4 < (verByte >>> 4).toNat)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have htake : (bs.take (bs.length - macLength)).drop 1 = protoBs := by
    rw [hlen, show macLength = 8 from rfl, show 1 + protoBs.length + 8 - 8 = protoBs.length + 1 by omega]
    dsimp only [bs]
    rw [List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left]
  have hdrop : bs.drop (bs.length - macLength) = mac8 := by
    rw [hlen, show macLength = 8 from rfl, show 1 + protoBs.length + 8 - 8 = protoBs.length + 1 by omega]
    dsimp only [bs]
    rw [List.drop_succ_cons, List.drop_left]
  unfold bug13SignalMessageTryFrom
  simp only [show ¬ (bs.length < macLength + 1) by simp [hlen, macLength], ↓reduceIte,
    hv_eq, hv_ge, hv_le, htake, hdec, henc, hdrop, pm, hpk, List.cons_append,
    Option.getD_some, bind, Except.bind, pure, Except.pure]
  rfl

private theorem canonVer_hw_eq {verByte : BitVec 8}
    (hvHi : verByte.toNat ≤ 0x4f) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte &&& 481036337264#64)) |||
            17179869188#64))) =
      (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) := by
  unfold currentVersion
  revert verByte hvHi
  decide

private theorem list_len32_ex : ∀ {bs : List (BitVec 8)}, bs.length = 32 →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: [], _ =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem simd9To15_refl (rb : MachineRegs) :
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem simd9To15_step {r0 r1 r1' r2 : MachineRegs}
    (h1 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq r0 r1)
    (h2 : CalleeSavedPreserved r1' r2)
    (h9 : r1'.simd.v9 = r1.simd.v9 := by rfl) (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl)
    (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl) (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl)
    (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl) (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl)
    (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq r0 r2 := by
  obtain ⟨e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨by rw [d9, h9, e9], by rw [d10, h10, e10], by rw [d11, h11, e11],
         by rw [d12, h12, e12], by rw [d13, h13, e13], by rw [d14, h14, e14],
         by rw [d15, h15, e15]⟩

private theorem smTryFromStackNeed_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    592 ≤ smTryFromStackNeed m ∧
    128 ≤ smTryFromStackNeed m - 592 ∧
    m.mallocStackNeed ≤ smTryFromStackNeed m - 592 ∧
    m.freeStackNeed ≤ smTryFromStackNeed m - 592 ∧
    32 + m.freeStackNeed ≤ smTryFromStackNeed m - 592 ∧
    32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ smTryFromStackNeed m - 592 ∧
    192 + m.mallocStackNeed ≤ smTryFromStackNeed m - 592 ∧
    224 + prostBytesMergeSubStack m ≤ smTryFromStackNeed m - 592 := by
  unfold smTryFromStackNeed smSubStackNeed prostBytesMergeSubStack
  have hm1 : Nat.max m.reallocStackNeed m.freeStackNeed ≤ m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) ≤
      m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm3 : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm4 : Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤
      64 + m.freeStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  omega

private theorem bytesMergeStepPhys_mono {a b : Nat} (h : a ≤ b) :
    bytesMergeStepPhys a ≤ bytesMergeStepPhys b := by
  have hps : Arm64.Obj.pageSize = 4096 := rfl
  unfold bytesMergeStepPhys Arm64.Process.pageAlignUp
  rw [hps]
  have h1 : (a + 20 + 4096 - 1) / 4096 ≤ (b + 20 + 4096 - 1) / 4096 :=
    Nat.div_le_div_right (by omega)
  have h2 : (a + 20 + 4096 - 1) / 4096 * 4096 ≤ (b + 20 + 4096 - 1) / 4096 * 4096 :=
    Nat.mul_le_mul_right 4096 h1
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_right h2 16384) (Nat.le_max_right _ _)⟩

/-- Tight heap-page budget for canonical 6-field `Bug13` `SignalMessage::try_from`
(`12 * bytesMergeStepPhys (max 72 (2 * bsLen))`, well below `TRY_FROM_POOL_PHYS`). -/
@[expose] def bug13TryFromPhysNeed (bsLen : Nat) : Nat :=
  12 * bytesMergeStepPhys (Nat.max 72 (2 * bsLen))

/-- Tight VMA-slot budget for canonical 6-field `Bug13` `SignalMessage::try_from` (`428 ≤ 512`). -/
@[expose] def bug13TryFromSlotsNeed : Nat := 512

theorem bug13TryFromPhysNeed_le_of_canonical {bs : List (BitVec 8)}
    (h : Bug13CanonicalInput bs) :
    bug13TryFromPhysNeed bs.length ≤ 67108864 := by
  obtain ⟨_, _, _, rkBs, ctBs, pqBs, adBs, mac8, _, _, _, _, _,
    _, hrk, _, hct, _, hpq, _, had, _, hmac, hbs⟩ := h
  have hlen : bs.length ≤ 600 := by
    rw [hbs]; simp only [List.length_cons, List.length_append, List.length_nil, hmac]; omega
  have hm : bytesMergeStepPhys (Nat.max 72 (2 * bs.length)) ≤ bytesMergeStepPhys 1200 :=
    bytesMergeStepPhys_mono (Nat.max_le.mpr ⟨by omega, by omega⟩)
  have h1200 : 12 * bytesMergeStepPhys 1200 ≤ 67108864 := by decide
  unfold bug13TryFromPhysNeed; omega

private theorem bug13_phys_slots_budget {bsLen k1 k2 k3 k4 rkLen ctLen adLen : Nat}
    (_hbs25 : 25 ≤ bsLen) (hk1 : k1 ≤ bsLen) (hk2 : k2 ≤ bsLen)
    (hk3 : k3 ≤ bsLen) (hk4 : k4 ≤ bsLen)
    (_hrk : rkLen ≤ bsLen) (hct : ctLen ≤ bsLen) (had : adLen ≤ bsLen) :
    2 * bytesMergeStepPhys (Nat.max 72 (2 * k1)) +
    2 * bytesMergeStepPhys (Nat.max 72 (2 * k2)) +
    2 * bytesMergeStepPhys (Nat.max 72 (2 * k3)) +
    2 * bytesMergeStepPhys (Nat.max 72 (2 * k4)) +
    mallocPhysCost bsLen +
    reallocPhysCost ctLen + reallocPhysCost adLen + reallocPhysCost bsLen ≤
      bug13TryFromPhysNeed bsLen ∧
    72 + 72 + 72 + 72 + mallocSlotsCost bsLen +
    reallocSlotsCost ctLen + reallocSlotsCost adLen + reallocSlotsCost bsLen ≤
      bug13TryFromSlotsNeed := by
  have hm1 : bytesMergeStepPhys (Nat.max 72 (2 * k1)) ≤
      bytesMergeStepPhys (Nat.max 72 (2 * bsLen)) :=
    bytesMergeStepPhys_mono
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩)
  have hm2 : bytesMergeStepPhys (Nat.max 72 (2 * k2)) ≤
      bytesMergeStepPhys (Nat.max 72 (2 * bsLen)) :=
    bytesMergeStepPhys_mono
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩)
  have hm3 : bytesMergeStepPhys (Nat.max 72 (2 * k3)) ≤
      bytesMergeStepPhys (Nat.max 72 (2 * bsLen)) :=
    bytesMergeStepPhys_mono
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩)
  have hm4 : bytesMergeStepPhys (Nat.max 72 (2 * k4)) ≤
      bytesMergeStepPhys (Nat.max 72 (2 * bsLen)) :=
    bytesMergeStepPhys_mono
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩)
  have hmalP : mallocPhysCost bsLen ≤ bytesMergeStepPhys bsLen :=
    mallocPhysCost_le_stepPhys (Nat.le_refl bsLen)
  have hreCt := reallocPhysCost_le_stepPhys hct
  have hreAd := reallocPhysCost_le_stepPhys had
  have hreBs := reallocPhysCost_le_stepPhys (Nat.le_refl bsLen)
  have hbm_le : bytesMergeStepPhys bsLen ≤ bytesMergeStepPhys (Nat.max 72 (2 * bsLen)) :=
    bytesMergeStepPhys_mono (Nat.le_trans (by omega) (Nat.le_max_right 72 (2 * bsLen)))
  have hmalS := mallocSlotsCost_le_32 bsLen
  have hsCt := reallocSlotsCost_le_36 ctLen
  have hsAd := reallocSlotsCost_le_36 adLen
  have hsBs := reallocSlotsCost_le_36 bsLen
  unfold bug13TryFromPhysNeed bug13TryFromSlotsNeed
  constructor <;> omega

private theorem optVec_empty_pack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
     ptsToU64 (p + 16#64) .full 0#64) ⊢
    RustVecU8Own block p .full [] := by
  have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  rw [h1]
  have hsp : ptsTo p .full (leBytes64 0#64 ++ leBytes64 1#64) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length]
  rw [hsp]
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine pure_sepConj_intro_left ⟨hp, by decide, by decide, by decide, by decide⟩ ?_
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  sep_perm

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

private theorem rustVec_unpack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hpos : 0 < bs.length) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun ⟨hp, hle, hc63, hnz, hbnd⟩ => ?_
  have hcPos : 0 < cap := by omega
  have hcNe : cap ≠ 0 := by omega
  simp only [hcNe, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hp, hle, hcPos, hc63, hnz, hbnd, by omega⟩ (by sep_perm)

private theorem spe_copy2_pack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (payload40 : List (BitVec 8)) (hpl : payload40.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + 2#64) ∗ ptsTo (p + 8#64) .full payload40) ⊢
      SignalProtocolErrorValOwn block p .full (.copy 2 payload40) := by
  unfold SignalProtocolErrorValOwn
  exact pure_sepConj_intro_left ⟨hp48, by decide, hpl⟩ Entails.rfl

private theorem pack_bug13_sret (block : BitVec 64 → Nat → SepProp)
    (sretPtr pqBuf ctBoxPtr canBoxPtr adBoxPtr : BitVec 64)
    (pqCap : Nat) (pqBs ctBs adBs canonBs pad7 : List (BitVec 8))
    (pk : PublicKey) (ctr prevCtr : BitVec 32) (ver : BitVec 8)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hpqPos : 0 < pqBs.length) (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (ctLenW canLenW adLenW : BitVec 64)
    (sm : SignalMessage)
    (hsm_ver : sm.messageVersion = ver) (hsm_pk : sm.senderRatchetKey = pk)
    (hsm_ctr : sm.counter = ctr) (hsm_prev : sm.previousCounter = prevCtr)
    (hsm_ct : sm.ciphertext = ctBs) (hsm_pq : sm.pqRatchet = pqBs)
    (hsm_ser : sm.serialized = canonBs) (hsm_ad : sm.addresses = some adBs) :
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
     ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 ctBoxPtr) ∗
     ptsTo (sretPtr + 0x20#64) .full (leBytes64 ctLenW ++ leBytes64 canBoxPtr) ∗
     ptsTo (sretPtr + 0x30#64) .full (leBytes64 canLenW) ∗
     ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ∗
     ptsTo (sretPtr + 0x58#64) .full (leBytes64 adBoxPtr ++ leBytes64 adLenW) ∗
     ptsTo (sretPtr + 0x68#64) .full (leBytes32 ctr ++ leBytes32 prevCtr) ∗
     ptsTo (sretPtr + 0x70#64) .full [ver] ∗
     ptsTo (sretPtr + 0x71#64) .full pad7 ∗
     ptsTo pqBuf .full pqBs ∗
     ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
     block pqBuf pqCap ∗
     LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block ctBoxPtr ctLenW ctBs ∗
     LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block canBoxPtr canLenW canonBs ∗
     LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block adBoxPtr adLenW adBs) ⊢
    SignalMessageOwn block sretPtr .full sm sm.addresses := by
  have ha : ∀ k1 k2 : BitVec 64, (sretPtr + k1) + k2 = sretPtr + (k1 + k2) :=
    fun _ _ => BitVec.add_assoc _ _ _
  simp only [ptsToU64_pair_split, ptsToU32_pair_split, ha,
    show (0x10#64 + 8#64 : BitVec 64) = 0x18#64 from rfl,
    show (0x20#64 + 8#64 : BitVec 64) = 0x28#64 from rfl,
    show (0x58#64 + 8#64 : BitVec 64) = 0x60#64 from rfl,
    show (0x68#64 + 4#64 : BitVec 64) = 0x6c#64 from rfl]
  unfold SignalMessageOwn
  rw [hsm_ver, hsm_pk, hsm_ctr, hsm_prev, hsm_ct, hsm_pq, hsm_ser, hsm_ad]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
  have h0 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have h18 : (sretPtr + 0x18#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have h28 : (sretPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have h38 : (sretPtr + 0x38#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h58 : (sretPtr + 0x58#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hvec_pq :
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗
       ptsToU64 (sretPtr + 8#64) .full pqBuf ∗
       ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 pqBs.length) ∗
       ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       block pqBuf pqCap) ⊢
      RustVecU8Own block sretPtr .full pqBs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    refine pure_sepConj_intro_left ⟨h0, hpqLe, hpq63, hpqNe, hpqBnd⟩ ?_
    simp only [show pqCap ≠ 0 by omega, ↓reduceIte]; sep_perm
  have hbox_ct :
      (ptsToU64 (sretPtr + 0x18#64) .full ctBoxPtr ∗
       ptsToU64 (sretPtr + 0x20#64) .full ctLenW ∗
       LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block ctBoxPtr ctLenW ctBs) ⊢
      RustBoxSliceOwn block (sretPtr + 0x18#64) .full ctBs := by
    have h := LibsignalBinary.Proofs.Protocol.AllocGrow.rustBoxSliceOwn_of_ret
      (block := block) (hdrPtr := sretPtr + 0x18#64) (retPtr := ctBoxPtr) (retLen := ctLenW) (bs := ctBs) h18
    rw [ha] at h
    exact Entails.trans (by sep_perm) h
  have hbox_ser :
      (ptsToU64 (sretPtr + 0x28#64) .full canBoxPtr ∗
       ptsToU64 (sretPtr + 0x30#64) .full canLenW ∗
       LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block canBoxPtr canLenW canonBs) ⊢
      RustBoxSliceOwn block (sretPtr + 0x28#64) .full canonBs := by
    have h := LibsignalBinary.Proofs.Protocol.AllocGrow.rustBoxSliceOwn_of_ret
      (block := block) (hdrPtr := sretPtr + 0x28#64) (retPtr := canBoxPtr) (retLen := canLenW) (bs := canonBs) h28
    rw [ha] at h
    exact Entails.trans (by sep_perm) h
  have hpk : ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full pk :=
    pure_sepConj_intro_left h38 Entails.rfl
  have hbox_ad :
      (ptsToU64 (sretPtr + 0x58#64) .full adBoxPtr ∗
       ptsToU64 (sretPtr + 0x60#64) .full adLenW ∗
       LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block adBoxPtr adLenW adBs) ⊢
      OptBoxSliceOwn block (sretPtr + 0x58#64) .full (some adBs) := by
    unfold OptBoxSliceOwn
    have h := LibsignalBinary.Proofs.Protocol.AllocGrow.rustBoxSliceOwn_of_ret
      (block := block) (hdrPtr := sretPtr + 0x58#64) (retPtr := adBoxPtr) (retLen := adLenW) (bs := adBs) h58
    rw [ha] at h
    exact Entails.trans (by sep_perm) h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗
          ptsToU64 (sretPtr + 8#64) .full pqBuf ∗
          ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 pqBs.length) ∗
          ptsTo pqBuf .full pqBs ∗
          ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
          block pqBuf pqCap) ∗
        (ptsToU64 (sretPtr + 0x18#64) .full ctBoxPtr ∗
          ptsToU64 (sretPtr + 0x20#64) .full ctLenW ∗
          LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block ctBoxPtr ctLenW ctBs) ∗
        (ptsToU64 (sretPtr + 0x28#64) .full canBoxPtr ∗
          ptsToU64 (sretPtr + 0x30#64) .full canLenW ∗
          LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block canBoxPtr canLenW canonBs) ∗
        ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ∗
        (ptsToU64 (sretPtr + 0x58#64) .full adBoxPtr ∗
          ptsToU64 (sretPtr + 0x60#64) .full adLenW ∗
          LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block adBoxPtr adLenW adBs) ∗
        (ptsToU32 (sretPtr + 0x68#64) .full ctr ∗
          ptsToU32 (sretPtr + 0x6c#64) .full prevCtr ∗
          ptsToU8 (sretPtr + 0x70#64) .full ver ∗
          ptsTo (sretPtr + 0x71#64) .full pad7)) ?_
  exact sepConj_mono hvec_pq (sepConj_mono hbox_ct (sepConj_mono hbox_ser
    (sepConj_mono hpk (sepConj_mono hbox_ad Entails.rfl))))

/-- `Bug13` `SignalMessage::try_from` `AbiSpec` on `Bug13CanonicalInput bs`, returning
`bug13SignalMessageTryFrom bs` (`rfl`-aligned with `Cli`'s `signalMessageTryFromSpec`). -/
@[expose] def bug13SignalMessageTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ 2097152 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match bug13SignalMessageTryFrom bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames bug13SignalMessageTryFromSpec

private theorem bug13_reclaim_frame {rb0 : MachineRegs} {reqStack : Nat}
    (h592 : 592 ≤ reqStack) (hreq : reqStack ≤ rb0.sp.toNat) :
    let fb := rb0.sp - 0x250#64
    (StackBelow fb (reqStack - 592) ∗
     ptsToUninit fb 0x40 ∗
     ptsToUninit (fb + 0x40#64) 0x70 ∗
     ptsToUninit (fb + 0xb0#64) 0x18 ∗
     ptsToUninit (fb + 0xc8#64) 0x18 ∗
     ptsToUninit (fb + 0xe0#64) 0x20 ∗
     ptsToUninit (fb + 0x100#64) 0x18 ∗
     ptsToUninit (fb + 0x118#64) 0x10 ∗
     ptsToUninit (fb + 0x128#64) 0x70 ∗
     ptsToUninit (fb + 0x198#64) 0x08 ∗
     ptsToUninit (fb + 0x1a0#64) 0x40 ∗
     ptsToUninit (fb + 0x1e0#64) 8 ∗
     ptsToUninit (fb + 0x1e8#64) 8 ∗
     ptsToUninit (fb + 0x1f0#64) 16 ∗
     ptsToUninit (fb + 0x200#64) 16 ∗
     ptsToUninit (fb + 0x210#64) 16 ∗
     ptsToUninit (fb + 0x220#64) 16 ∗
     ptsToUninit (fb + 0x230#64) 16 ∗
     ptsToUninit (fb + 0x240#64) 16) ⊢
    StackBelow rb0.sp reqStack := by
  intro fb
  have hjoin :
      (ptsToUninit fb 0x40 ∗ ptsToUninit (fb + 0x40#64) 0x70 ∗
       ptsToUninit (fb + 0xb0#64) 0x18 ∗ ptsToUninit (fb + 0xc8#64) 0x18 ∗
       ptsToUninit (fb + 0xe0#64) 0x20 ∗ ptsToUninit (fb + 0x100#64) 0x18 ∗
       ptsToUninit (fb + 0x118#64) 0x10 ∗ ptsToUninit (fb + 0x128#64) 0x70 ∗
       ptsToUninit (fb + 0x198#64) 0x08 ∗ ptsToUninit (fb + 0x1a0#64) 0x40 ∗
       ptsToUninit (fb + 0x1e0#64) 8 ∗ ptsToUninit (fb + 0x1e8#64) 8 ∗
       ptsToUninit (fb + 0x1f0#64) 16 ∗ ptsToUninit (fb + 0x200#64) 16 ∗
       ptsToUninit (fb + 0x210#64) 16 ∗ ptsToUninit (fb + 0x220#64) 16 ∗
       ptsToUninit (fb + 0x230#64) 16 ∗ ptsToUninit (fb + 0x240#64) 16) =
      ptsToUninit fb 592 := by
    rw [show (592 : Nat) = 0x40 + (0x70 + (0x18 + (0x18 + (0x20 + (0x18 + (0x10 + (0x70 +
          (0x08 + (0x40 + (8 + (8 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))))))) from rfl]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  rw [hjoin]
  have hsb := AtomSep.stackBelow_free_uninit (sp := rb0.sp) (rem := reqStack - 592) (frame := 592)
    (by omega)
  rw [show (reqStack - 592) + 592 = reqStack by omega] at hsb
  rw [← hsb]
  exact Entails.rfl

private theorem uninit_of_hdr70 (p : BitVec 64)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (rkLen ctLen pqLen adLen : Nat) (ctr prevCtr : BitVec 32) :
    ProtoWireSignalMessageAt p .full
      (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctLen pqCap pqBuf pqLen adCap adBuf adLen
        ctr prevCtr) ⊢ |==> ptsToUninit p 0x70 := by
  unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt bug13WireHdr
  dsimp only
  refine pure_sepConj_elim_left fun _ => elim_pure6 fun _ _ _ _ _ _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hf64 := fun (q : BitVec 64) (w : BitVec 64) => ptsTo_uninit_of_full q (leBytes64 w)
  have hf32 := fun (q : BitVec 64) (w : BitVec 32) => ptsTo_uninit_of_full q (leBytes32 w)
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length] at hf64 hf32
  have hjoin :
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 0x18#64) 8 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 8 ∗
       ptsToUninit (p + 0x30#64) 8 ∗ ptsToUninit (p + 0x38#64) 8 ∗ ptsToUninit (p + 0x40#64) 8 ∗
       ptsToUninit (p + 0x48#64) 8 ∗ ptsToUninit (p + 0x50#64) 8 ∗ ptsToUninit (p + 0x58#64) 8 ∗
       ptsToUninit (p + 0x60#64) 4 ∗ ptsToUninit (p + 0x64#64) 4 ∗
       ptsToUninit (p + 0x68#64) 4 ∗ ptsToUninit (p + 0x6c#64) 4) = ptsToUninit p 0x70 := by
    rw [show (0x70 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 +
          (4 + (4 + (4 + 4)))))))))))))) from rfl]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rkLen) ∗
    ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 ctCap) ∗ ptsToU64 (p + 0x20#64) .full ctBuf ∗
    ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 ctLen) ∗
    ptsToU64 (p + 0x30#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (p + 0x38#64) .full pqBuf ∗
    ptsToU64 (p + 0x40#64) .full (BitVec.ofNat 64 pqLen) ∗
    ptsToU64 (p + 0x48#64) .full (BitVec.ofNat 64 adCap) ∗ ptsToU64 (p + 0x50#64) .full adBuf ∗
    ptsToU64 (p + 0x58#64) .full (BitVec.ofNat 64 adLen) ∗
    ptsToU32 (p + 0x60#64) .full 1#32 ∗ ptsToU32 (p + 0x64#64) .full ctr ∗
    ptsToU32 (p + 0x68#64) .full 1#32 ∗ ptsToU32 (p + 0x6c#64) .full prevCtr) ?_
  refine Entails.trans (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _)
    (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _)
    (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _)
    (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _) (sepConj_mono (hf64 _ _)
    (sepConj_mono (hf32 _ _) (sepConj_mono (hf32 _ _) (sepConj_mono (hf32 _ _) (hf32 _ _)))))))))))))))) ?_
  rw [← hjoin]
  iterate 15 (refine Entails.trans ?_ (AtomSep.bupd_sepConj _ _); refine sepConj_mono Entails.rfl ?_)
  exact Entails.rfl

private theorem vecU8CapOwn_to_rustVec {block : BitVec 64 → Nat → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ block bufPtr cap) ⊢
      RustVecU8Own block vecPtr .full bs := by
  unfold VecU8CapOwn RustVecU8Own
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv, hle, hpos, hc63, hnz, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hv, hle, hc63, hnz, hbnd⟩ ?_
  simp only [show cap ≠ 0 by omega, ↓reduceIte]
  sep_perm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
/-- Stage 3 (`0x5a0..0x820 -> 0x758..0x760 -> 0x474..0x494`): scatter-copies `PublicKey`, runs
`drop_glue_spe` × 2 on dummy `.copy 2`, converts `ct`/`ad`/`canonical` to boxed slices, packs
`SignalMessageOwn` into `sretPtr`, frees `rkBuf`, reclaims the `0x250`-byte stack frame, and returns. -/
private theorem stage3_pack_and_return {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 rb3 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr canBuf rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (dqSlice : Dfrac) (verByte : BitVec 8)
    (rkCap ctCap pqCap adCap : Nat)
    (rkBs ctBs pqBs adBs bs canonBs : List (BitVec 8))
    (pk : PublicKey) (ctr prevCtr : BitVec 32)
    (pa3 sa3 physAvail slotsAvail : Nat) (sm : SignalMessage)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp3 : rb3.sp = rb0.sp - 0x250#64)
    (hx29 : rb3.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : rb3.x19 = sretPtr)
    (hx21 : rb3.x21 = speTagBaseWord + 2#64)
    (hx22 : rb3.x22 = BitVec.ofNat 64 adCap)
    (hx23 : rb3.x23 = BitVec.ofNat 64 pqCap)
    (hx24 : rb3.x24 = verByte.zeroExtend 64)
    (hx26 : rb3.x26 = BitVec.ofNat 64 rkCap)
    (hx28 : rb3.x28 = BitVec.ofNat 64 ctCap)
    (hsimd3 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb3)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs_len : canonBs.length = bs.length) (hbs_pos : 0 < bs.length) (hbs_max : bs.length ≤ 2097152)
    (hrkPos : 0 < rkBs.length) (hrkLe : rkBs.length ≤ rkCap) (hrk63 : rkCap < 2 ^ 63)
    (hrkNe : rkBuf ≠ 0#64) (_hrkBnd : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hctPos : 0 < ctBs.length) (hctLe : ctBs.length ≤ ctCap) (hct63 : ctCap < 2 ^ 63)
    (hctNe : ctBuf ≠ 0#64) (hctBnd : ctBuf.toNat + ctCap ≤ 2 ^ 64) (hctMax : ctBs.length ≤ MAX_MALLOC_REQ)
    (hpqPos : 0 < pqBs.length) (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hadPos : 0 < adBs.length) (hadLe : adBs.length ≤ adCap) (had63 : adCap < 2 ^ 63)
    (hadNe : adBuf ≠ 0#64) (hadBnd : adBuf.toNat + adCap ≤ 2 ^ 64) (hadMax : adBs.length ≤ MAX_MALLOC_REQ)
    (hpa_bud : vecIntoBoxedPhysCost ctBs + vecIntoBoxedPhysCost adBs + vecIntoBoxedPhysCost canonBs ≤ pa3)
    (hsa_bud : vecIntoBoxedSlotsCost ctBs + vecIntoBoxedSlotsCost adBs + vecIntoBoxedSlotsCost canonBs ≤ sa3)
    (hpa_fin : physAvail - bug13TryFromPhysNeed bs.length ≤
      pa3 - vecIntoBoxedPhysCost ctBs - vecIntoBoxedPhysCost adBs - vecIntoBoxedPhysCost canonBs)
    (hsa_fin : slotsAvail - bug13TryFromSlotsNeed ≤
      sa3 - vecIntoBoxedSlotsCost ctBs - vecIntoBoxedSlotsCost adBs - vecIntoBoxedSlotsCost canonBs)
    (hsm_ver : sm.messageVersion = verByte >>> 4)
    (hsm_pk : sm.senderRatchetKey = pk)
    (hsm_ctr : sm.counter = ctr) (hsm_prev : sm.previousCounter = prevCtr)
    (hsm_ct : sm.ciphertext = ctBs) (hsm_pq : sm.pqRatchet = pqBs)
    (hsm_ser : sm.serialized = canonBs) (hsm_ad : sm.addresses = some adBs) :
    let fb := rb0.sp - 0x250#64
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x5a0#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToUninit fb 0x28 ∗
       ptsTo (fb + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 rkBuf) ∗
       ptsToU64 (fb + 0x38#64) .full adBuf ∗
       ProtoWireSignalMessageAt (fb + 0x40#64) .full
         (bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
           pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr) ∗
       ptsToUninit (fb + 0xb0#64) 0x18 ∗
       VecU8CapOwn (fb + 0xc8#64) canBuf bs.length canonBs ∗ m.Block canBuf bs.length ∗
       ptsToUninit (fb + 0xe0#64) 0x20 ∗
       ptsToUninit (fb + 0x100#64) 0x18 ∗
       ptsToUninit (fb + 0x118#64) 0x10 ∗
       CurvePubKeyResultOwn (fb + 0x128#64) .full (.ok pk) ∗
       ptsToUninit (fb + 0x150#64) 0x48 ∗
       ptsToUninit (fb + 0x198#64) 0x08 ∗
       ptsToUninit (fb + 0x1a0#64) 0x40 ∗
       ptsToU64 (fb + 0x1e0#64) .full (rb0.simd.v8.truncate 64) ∗
       ptsToU64 (fb + 0x1e8#64) .full pqBuf ∗
       ptsTo (fb + 0x1f0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x200#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x210#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x220#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x230#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x240#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗
       ptsTo slicePtr dqSlice bs ∗
       ptsTo rkBuf .full rkBs ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length) ∗ m.Block rkBuf rkCap ∗
       ptsTo ctBuf .full ctBs ∗ ptsToUninit (ctBuf + BitVec.ofNat 64 ctBs.length) (ctCap - ctBs.length) ∗ m.Block ctBuf ctCap ∗
       ptsTo pqBuf .full pqBs ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗ m.Block pqBuf pqCap ∗
       ptsTo adBuf .full adBs ∗ ptsToUninit (adBuf + BitVec.ofNat 64 adBs.length) (adCap - adBs.length) ∗ m.Block adBuf adCap ∗
       m.Heap pa3 sa3)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ pa sa : Nat,
          ⌜physAvail - bug13TryFromPhysNeed bs.length ≤ pa ∧
            slotsAvail - bug13TryFromSlotsNeed ≤ sa⌝ ∗
          SignalMessageOwn m.Block sretPtr .full sm sm.addresses ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) := by
  intro fb
  have hcode := env.hcode
  have hst := smTryFromStackNeed_bounds m
  have hsp0_align : rb0.sp.toNat % 16 = 0 := hsp0.1
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp only [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp only [fb]; bv_omega
  have hrb3_eq : rb3 = { rb3 with
      x19 := sretPtr, x21 := speTagBaseWord + 2#64, x22 := BitVec.ofNat 64 adCap,
      x23 := BitVec.ofNat 64 pqCap, x24 := verByte.zeroExtend 64,
      x26 := BitVec.ofNat 64 rkCap, x28 := BitVec.ofNat 64 ctCap,
      x29 := fb + 0x1f0#64, sp := fb } := by
    cases rb3; dsimp only at hx19 hx21 hx22 hx23 hx24 hx26 hx28 hx29 hsp3
    rw [hx19, hx21, hx22, hx23, hx24, hx26, hx28, hx29, hsp3]
  rw [hrb3_eq] at hsimd3 ⊢
  have hven5FC := env.hno_ven 0x5fc
  have hven624 := env.hno_ven 0x624
  have hven63C := env.hno_ven 0x63c
  have hven67C := env.hno_ven 0x67c
  have hven7A0 := env.hno_ven 0x7a0
  have hven75C := env.hno_ven 0x75c
  -- Unpack `CurvePubKeyResultOwn (fb + 0x128) .full (.ok pk)` and expand `pk.bytes.toList`.
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
  sym_open_inv as ⟨pkPad7, _, hpkPad7, _⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
          b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hpk_eq⟩ :=
    list_len32_ex pk.bytes.toList_length
  rw [hpk_eq]
  -- Split `fb + 0x128..0x158` (48 B) at `fb + 0x130` so `stur x21, [fb + 0x128]` cleanly overwrites the first 8 B!
  have h150_split : ptsToUninit (fb + 0x150#64) 0x48 =
      (ptsToUninit (fb + 0x150#64) 8 ∗ ptsToUninit (fb + 0x158#64) 0x40) := by
    rw [show (0x48 : Nat) = 8 + 0x40 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  rw [h150_split]
  refine reaches_mat_uninit (fb + 0x150#64) 8 (by sep_cancel; exact Entails.rfl) fun spePad8 hspePad8 => ?_
  have hpk_repack :
      (ptsToU8 (fb + 0x128#64) .full 0#8 ∗
       ptsTo (fb + 0x128#64 + 1#64) .full
         [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
          b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ∗
       ptsTo (fb + 0x128#64 + 33#64) .full pkPad7 ∗
       ptsTo (fb + 0x150#64) .full spePad8) ⊢
      ptsTo (fb + 0x128#64) .full [0#8, b0, b1, b2, b3, b4, b5, b6] ∗
      ptsTo (fb + 0x130#64) .full
        ([b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
          b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ pkPad7 ++ spePad8) := by
    have hlo : ptsTo (fb + 0x128#64 + 1#64) .full
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
        (ptsTo (fb + 0x129#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
         ptsTo (fb + 0x130#64) .full
           [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
            b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
      have h := ptsTo_append (addr := fb + 0x129#64) (dq := .full)
        (bs1 := [b0, b1, b2, b3, b4, b5, b6])
        (bs2 := [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
                 b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append,
        Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have h8 : (ptsToU8 (fb + 0x128#64) .full 0#8 ∗
        ptsTo (fb + 0x129#64) .full [b0, b1, b2, b3, b4, b5, b6]) =
        ptsTo (fb + 0x128#64) .full [0#8, b0, b1, b2, b3, b4, b5, b6] := by
      have h := ptsTo_append (addr := fb + 0x128#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := [b0, b1, b2, b3, b4, b5, b6]) (by simp)
      simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at h
      exact h.symm
    have h40 : (ptsTo (fb + 0x130#64) .full
          [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
           b23, b24, b25, b26, b27, b28, b29, b30, b31] ∗
        ptsTo (fb + 0x128#64 + 33#64) .full pkPad7 ∗
        ptsTo (fb + 0x150#64) .full spePad8) =
        ptsTo (fb + 0x130#64) .full
          ([b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
            b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ pkPad7 ++ spePad8) := by
      have h1 := ptsTo_append (addr := fb + 0x130#64) (dq := .full)
        (bs1 := [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
                 b23, b24, b25, b26, b27, b28, b29, b30, b31])
        (bs2 := pkPad7) (by simp [hpkPad7])
      have h2 := ptsTo_append (addr := fb + 0x130#64) (dq := .full)
        (bs1 := [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
                 b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ pkPad7)
        (bs2 := spePad8) (by simp [hpkPad7, hspePad8])
      simp only [List.length_append, List.length_cons, List.length_nil, hpkPad7, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
      rw [show fb + 0x128#64 + 33#64 = fb + 329#64 by bv_omega, ← sepConj_assoc, ← h1, ← h2]
    rw [hlo]; refine Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq h8) (Entails.of_eq h40))
  sep_rw [hpk_repack]
  -- Prepare spill slots at `fb + 0x00..0x28` and `fb + 0xe0..0x100`.
  have hsp0_split : ptsToUninit fb 0x28 =
      (ptsToUninit fb 8 ∗ ptsToUninit (fb + 8#64) 8 ∗ ptsToUninit (fb + 0x10#64) 4 ∗
       ptsToUninit (fb + 0x14#64) 4 ∗ ptsToUninit (fb + 0x18#64) 8 ∗
       ptsToUninit (fb + 0x20#64) 4 ∗ ptsToUninit (fb + 0x24#64) 4) := by
    rw [show (0x28 : Nat) = 8 + (8 + (4 + (4 + (8 + (4 + 4))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  have he0_split : ptsToUninit (fb + 0xe0#64) 0x20 =
      (ptsToUninit (fb + 0xe0#64) 8 ∗ ptsToUninit (fb + 0xe8#64) 1 ∗
       ptsToUninit (fb + 0xe9#64) 7 ∗ ptsToUninit (fb + 0xf0#64) 4 ∗
       ptsToUninit (fb + 0xf4#64) 2 ∗ ptsToUninit (fb + 0xf6#64) 2 ∗
       ptsToUninit (fb + 0xf8#64) 4 ∗ ptsToUninit (fb + 0xfc#64) 3 ∗
       ptsToUninit (fb + 0xff#64) 1) := by
    rw [show (0x20 : Nat) = 8 + (1 + (7 + (4 + (2 + (2 + (4 + (3 + 1))))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  rw [hsp0_split, he0_split]
  -- Expose `[fb + 0x60..0x70]`, `[fb + 0x90..0xa0]`, `[fb + 0xa0..0xb0]` from `ProtoWireSignalMessageAt (fb + 0x40)`!
  have hhdr_split :
      ProtoWireSignalMessageAt (fb + 0x40#64) .full
        (bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
          pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr) ⊢
      ptsToU64 (fb + 0x40#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (fb + 0x48#64) .full rkBuf ∗
      ptsToU64 (fb + 0x50#64) .full (BitVec.ofNat 64 rkBs.length) ∗
      ptsToU64 (fb + 0x58#64) .full (BitVec.ofNat 64 ctCap) ∗
      ptsTo (fb + 0x60#64) .full (leBytes64 ctBuf ++ leBytes64 (BitVec.ofNat 64 ctBs.length)) ∗
      ptsToU64 (fb + 0x70#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (fb + 0x78#64) .full pqBuf ∗
      ptsToU64 (fb + 0x80#64) .full (BitVec.ofNat 64 pqBs.length) ∗
      ptsToU64 (fb + 0x88#64) .full (BitVec.ofNat 64 adCap) ∗
      ptsTo (fb + 0x90#64) .full (leBytes64 adBuf ++ leBytes64 (BitVec.ofNat 64 adBs.length)) ∗
      ptsTo (fb + 0xa0#64) .full (leBytes32 1#32 ++ leBytes32 ctr) ∗
      ptsTo (fb + 0xa8#64) .full (leBytes32 1#32 ++ leBytes32 prevCtr) := by
    unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt bug13WireHdr
    dsimp only
    refine pure_sepConj_elim_left fun _ => elim_pure6 fun _ _ _ _ _ _ => ?_
    simp only [ptsToU64_pair_split, ptsToU32_pair_split, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  sep_rw [hhdr_split]
  -- Step `0x5a0 .. 0x5c0`: `str w8, [sp, #0xf8]` writes `[b0, b1, b2, b3]`, then prepare `[fb+0xfb]` (4 B) for `stur w9, [x11, #3]`!
  sym_steps to 0x5c0
  have hf8_val : leBytes32
      (word32OfBytesLE (AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4) 0) = [b0, b1, b2, b3] := by
    rw [show AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] from rfl,
        AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]
    rfl
  rw [hf8_val]
  have hf8_split : ptsTo (fb + 0xf8#64) .full [b0, b1, b2, b3] ⊢
      |==> (ptsTo (fb + 0xf8#64) .full [b0, b1, b2] ∗ ptsToUninit (fb + 0xfb#64) 1) := by
    have h1 := ptsTo_append (addr := fb + 0xf8#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3]) (by simp)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append,
      BitVec.add_assoc, BitVec.reduceAdd] at h1
    rw [h1]
    have hf := ptsTo_uninit_of_full (fb + 0xfb#64) [b3]
    simp only [List.length_singleton] at hf
    exact Entails.trans (sepConj_mono_right _ hf) (bupd_frame_l _ _)
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ ptsTo (fb + 0xf8#64) .full [b0, b1, b2, b3] ∗ _)
      (Entails.trans (sepConj_mono_left _ hf8_split) (bupd_frame_r _ _))) ?_
  have hfb_join : (ptsToUninit (fb + 0xfb#64) 1 ∗ ptsToUninit (fb + 0xfc#64) 3) =
      ptsToUninit (fb + 0xfb#64) 4 := by
    rw [show (4 : Nat) = 1 + 3 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hfb_join]
  -- Step `0x5c0 .. 0x5fc` (`bl drop_glue_spe` #2)!
  sym_steps to 0x5fc
  -- Merge `[fb+0xf8]` (3 B) + `[fb+0xfb]` (4 B) into `ptsTo (fb + 0xf8) .full [b0..b6]`!
  have hfb_val : leBytes32 (word32OfBytesLE [b3, b4, b5, b6] 0) = [b3, b4, b5, b6] := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]
    rfl
  rw [hfb_val]
  have hf8_rejoin : (ptsTo (fb + 0xf8#64) .full [b0, b1, b2] ∗
      ptsTo (fb + 0xfb#64) .full [b3, b4, b5, b6]) =
      ptsTo (fb + 0xf8#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
    have h := ptsTo_append (addr := fb + 0xf8#64) (dq := .full)
      (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append,
      BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h.symm
  sep_rw [Entails.of_eq hf8_rejoin]
  let pl40_2 :=
    [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
     b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ pkPad7 ++ spePad8
  have hpl40_2 : pl40_2.length = 40 := by simp [pl40_2, hpkPad7, hspePad8]
  sep_rw [spe_copy2_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega) pl40_2 hpl40_2]
  sym_call (env.hdropSpe (fb + 0x128#64) (.copy 2 pl40_2) pa3 sa3)
  have hsimd3 := simd9To15_step hsimd3 hcs
  -- Split `ptsToUninit (fb + 0x128) 48` into `8 + 40` and materialize 40 B for `drop_glue_spe` #3!
  have h128_48 : ptsToUninit (fb + 0x128#64) 48 =
      (ptsToUninit (fb + 0x128#64) 8 ∗ ptsToUninit (fb + 0x130#64) 40) := by
    rw [show (48 : Nat) = 8 + 40 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  rw [h128_48]
  refine reaches_mat_uninit (fb + 0x130#64) 40 (by sep_cancel; exact Entails.rfl) fun pl40_3 hpl40_3 => ?_
  -- Also split `[fb + 0x38]` (`adBuf`, 8 B) into `4 + 4` since `str w8, [sp, #0x38]` writes 4 B!
  have h38_uninit : ptsToU64 (fb + 0x38#64) .full adBuf ⊢ |==> (ptsToUninit (fb + 0x38#64) 4 ∗ ptsToUninit (fb + 0x3c#64) 4) := by
    have h := ptsTo_uninit_of_full (fb + 0x38#64) (leBytes64 adBuf)
    simp only [AtomSep.Pure.leBytes64_length] at h
    refine Entails.trans h (bupd_mono ?_)
    rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ ptsToU64 (fb + 0x38#64) .full adBuf ∗ _)
      (Entails.trans (sepConj_mono_left _ h38_uninit) (bupd_frame_r _ _))) ?_
  -- Step `0x600 .. 0x624` (`bl drop_glue_spe` #3)!
  sym_steps
  sym_branch hct_m1
  · exfalso; rw [cap_cmn1_ne_true hct63] at hct_m1; cases hct_m1
  · sym_steps
    sep_rw [spe_copy2_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega) pl40_3 hpl40_3]
    sym_call (env.hdropSpe (fb + 0x128#64) (.copy 2 pl40_3) pa3 sa3)
    have hsimd3 := simd9To15_step hsimd3 hcs
    -- Split `ptsToUninit (fb + 0x100) 24` into `8 + 16` for `into_boxed_slice(ct)` at `0x63c`!
    have h100_24 : ptsToUninit (fb + 0x100#64) 24 =
        (ptsToUninit (fb + 0x100#64) 8 ∗ ptsToUninit (fb + 0x108#64) 16) := by
      rw [show (24 : Nat) = 8 + 16 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    rw [h100_24]
    sym_steps
    rw [AtomSep.Pure.leBytes128_append]
    -- Pack `RustVecU8Own m.Block (fb + 0x100) .full ctBs`!
    have hct_vec :
        (ptsTo (fb + 0x100#64) .full (leBytes64 (BitVec.ofNat 64 ctCap)) ∗
         ptsTo (fb + 0x108#64) .full (leBytes64 ctBuf ++ leBytes64 (BitVec.ofNat 64 ctBs.length)) ∗
         ptsTo ctBuf .full ctBs ∗
         ptsToUninit (ctBuf + BitVec.ofNat 64 ctBs.length) (ctCap - ctBs.length) ∗
         m.Block ctBuf ctCap) ⊢
        RustVecU8Own m.Block (fb + 0x100#64) .full ctBs := by
      rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ ctCap)
      refine Entails.trans ?_ (sepExists_intro _ ctBuf)
      refine pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, hctLe, hct63, hctNe, hctBnd⟩ ?_
      simp only [show ctCap ≠ 0 by omega, ↓reduceIte]; sep_perm
    sep_rw [hct_vec]
    sym_call (env.hintoBoxed (fb + 0x100#64) ctBs pa3 sa3)
    have hsimd3 := simd9To15_step hsimd3 hcs
    sym_open_inv as ⟨pa4, sa4, hpa4, hsa4⟩
    set ctBoxPtr := rb_ret.x0
    set ctBoxLen := rb_ret.x1
    -- Split `ptsToUninit (fb + 0x128) 48` into `8 + 16 + 24` for `into_boxed_slice(ad)` at `0x67c`!
    have h128_ad : ptsToUninit (fb + 0x128#64) 48 =
        (ptsToUninit (fb + 0x128#64) 8 ∗ ptsToUninit (fb + 0x130#64) 16 ∗
         ptsToUninit (fb + 0x140#64) 24) := by
      rw [show (48 : Nat) = 8 + (16 + 24) by decide,
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [h128_ad]
    -- Also split `ptsTo (fb + 0x28) .full (pqLen ++ rkBuf)` into two `ptsToU64`s so `ldr x8, [sp, #0x28]` & `ldr x0, [sp, #0x30]` work directly!
    rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps
    sym_branch had_m1
    · exfalso; rw [cap_cmn1_ne_true had63] at had_m1; cases had_m1
    · sym_steps
      rw [AtomSep.Pure.leBytes128_append]
      -- Pack `RustVecU8Own m.Block (fb + 0x128) .full adBs`!
      have had_vec :
          (ptsTo (fb + 0x128#64) .full (leBytes64 (BitVec.ofNat 64 adCap)) ∗
           ptsTo (fb + 0x130#64) .full (leBytes64 adBuf ++ leBytes64 (BitVec.ofNat 64 adBs.length)) ∗
           ptsTo adBuf .full adBs ∗
           ptsToUninit (adBuf + BitVec.ofNat 64 adBs.length) (adCap - adBs.length) ∗
           m.Block adBuf adCap) ⊢
          RustVecU8Own m.Block (fb + 0x128#64) .full adBs := by
        rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ adCap)
        refine Entails.trans ?_ (sepExists_intro _ adBuf)
        refine pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, hadLe, had63, hadNe, hadBnd⟩ ?_
        simp only [show adCap ≠ 0 by omega, ↓reduceIte]; sep_perm
      sep_rw [had_vec]
      sym_call (env.hintoBoxed (fb + 0x128#64) adBs pa4 sa4)
      have hsimd3 := simd9To15_step hsimd3 hcs
      sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
      set adBoxPtr := rb_ret.x0
      set adBoxLen := rb_ret.x1
      -- Step `0x680..0x7a0` (`into_boxed_slice(canonical)` at `0x7a0`)!
      sep_rw [vecU8CapOwn_to_rustVec (block := m.Block) (vecPtr := fb + 0xc8#64)
        (bufPtr := canBuf) (cap := bs.length) (bs := canonBs)]
      sym_steps
      have hcan_max : canonBs.length ≤ MAX_MALLOC_REQ := by
        rw [hbs_len]; unfold MAX_MALLOC_REQ; omega
      sym_call (env.hintoBoxed (fb + 0xc8#64) canonBs pa5 sa5)
      have hsimd3 := simd9To15_step hsimd3 hcs
      sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
      set canBoxPtr := rb_ret.x0
      set canBoxLen := rb_ret.x1
      -- Split `ptsToUninit sretPtr 120` into exact pieces for `0x7a4..0x814`!
      have hsret_split : ptsToUninit sretPtr 120 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗
           ptsToUninit (sretPtr + 0x20#64) 16 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗
           ptsToUninit (sretPtr + 0x38#64) 4 ∗ ptsToUninit (sretPtr + 0x3c#64) 3 ∗
           ptsToUninit (sretPtr + 0x3f#64) 1 ∗ ptsToUninit (sretPtr + 0x40#64) 1 ∗
           ptsToUninit (sretPtr + 0x41#64) 4 ∗ ptsToUninit (sretPtr + 0x45#64) 2 ∗
           ptsToUninit (sretPtr + 0x47#64) 8 ∗ ptsToUninit (sretPtr + 0x4f#64) 8 ∗
           ptsToUninit (sretPtr + 0x57#64) 1 ∗
           ptsToUninit (sretPtr + 0x58#64) 16 ∗
           ptsToUninit (sretPtr + 0x68#64) 8 ∗
           ptsToUninit (sretPtr + 0x70#64) 1 ∗
           ptsToUninit (sretPtr + 0x71#64) 7) := by
        rw [show (120 : Nat) = 16 + (16 + (16 + (8 + (4 + (3 + (1 + (1 + (4 + (2 + (8 + (8 + (1 +
              (16 + (8 + (1 + 7))))))))))))))) by decide]
        repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
        rfl
      rw [hsret_split]
      refine reaches_mat_uninit (sretPtr + 0x71#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
      -- Step `0x7a4 .. 0x7c0`, split overlapping `[sretPtr + 0x38]` (`4 -> 3 + 1`), then step `0x7c0 .. 0x814`!
      sym_steps to 0x7c0
      rw [hf8_val]
      have hs38_split : ptsTo (sretPtr + 0x38#64) .full [b0, b1, b2, b3] ⊢
          |==> (ptsTo (sretPtr + 0x38#64) .full [b0, b1, b2] ∗ ptsToUninit (sretPtr + 0x3b#64) 1) := by
        have h1 := ptsTo_append (addr := sretPtr + 0x38#64) (dq := .full)
          (bs1 := [b0, b1, b2]) (bs2 := [b3]) (by simp)
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append,
          BitVec.add_assoc, BitVec.reduceAdd] at h1
        rw [h1]
        have hf := ptsTo_uninit_of_full (sretPtr + 0x3b#64) [b3]
        simp only [List.length_singleton] at hf
        exact Entails.trans (sepConj_mono_right _ hf) (bupd_frame_l _ _)
      refine Reaches.bupd_left
        (Entails.trans (by sep_perm : _ ⊢ ptsTo (sretPtr + 0x38#64) .full [b0, b1, b2, b3] ∗ _)
          (Entails.trans (sepConj_mono_left _ hs38_split) (bupd_frame_r _ _))) ?_
      have hs3b_join : (ptsToUninit (sretPtr + 0x3b#64) 1 ∗ ptsToUninit (sretPtr + 0x3c#64) 3) =
          ptsToUninit (sretPtr + 0x3b#64) 4 := by
        rw [show (4 : Nat) = 1 + 3 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      sep_rw [Entails.of_eq hs3b_join]
      sym_steps to 0x814
      -- Reduce all 9 written `PublicKey` slices back to `ptsTo (sretPtr + 0x38) .full pk.bytes.toList`!
      have hpk_sl (off len : Nat) (h : off + len ≤ 25) :
          AtomSep.Pure.readSlice
            ([b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
               b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ pkPad7 ++ spePad8) off len =
          AtomSep.Pure.readSlice
            [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
             b23, b24, b25, b26, b27, b28, b29, b30, b31] off len := by
        rw [List.append_assoc]
        exact AtomSep.readSlice_append_left_of_le (by simp) h
      have hpk_join :
          (ptsTo (sretPtr + 0x38#64) .full [b0, b1, b2] ∗
           ptsTo (sretPtr + 0x3b#64) .full [b3, b4, b5, b6] ∗
           ptsTo (sretPtr + 0x3f#64) .full [b7] ∗
           ptsTo (sretPtr + 0x40#64) .full [b8] ∗
           ptsTo (sretPtr + 0x41#64) .full [b9, b10, b11, b12] ∗
           ptsTo (sretPtr + 0x45#64) .full [b13, b14] ∗
           ptsTo (sretPtr + 0x47#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗
           ptsTo (sretPtr + 0x4f#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
           ptsTo (sretPtr + 0x57#64) .full [b31]) ⊢
          ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList := by
        rw [hpk_eq]
        have hstep := fun (off : BitVec 64) (xs ys : List (BitVec 8)) (h : xs.length + ys.length < 2 ^ 64) =>
          ptsTo_append (addr := sretPtr + off) (dq := .full) (bs1 := xs) (bs2 := ys) (Nat.le_of_lt h)
        have h8 := hstep 0x4f#64 [b23, b24, b25, b26, b27, b28, b29, b30] [b31] (by simp)
        have h7 := hstep 0x47#64 [b15, b16, b17, b18, b19, b20, b21, b22]
          [b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        have h6 := hstep 0x45#64 [b13, b14]
          [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        have h5 := hstep 0x41#64 [b9, b10, b11, b12]
          [b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        have h4 := hstep 0x40#64 [b8]
          [b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        have h3 := hstep 0x3f#64 [b7]
          [b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        have h2 := hstep 0x3b#64 [b3, b4, b5, b6]
          [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        have h1 := hstep 0x38#64 [b0, b1, b2]
          [b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (by simp)
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.cons_append, List.nil_append,
          BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8
        rw [h1, h2, h3, h4, h5, h6, h7, h8]
        exact Entails.rfl
      -- Pack `SignalMessageOwn m.Block sretPtr .full sm sm.addresses`!
      have hpq_ne_m1 : (BitVec.ofNat 64 pqCap + 1#64 != 0#64) = true := by
        have h : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
        simp [h]
      have hpq_eq_m1 : (BitVec.ofNat 64 pqCap + 1#64 == 0#64) = false := cap_cmn1_ne_true hpq63
      have hver_trunc :
          BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte >>> 4))) =
            verByte >>> 4 := by
        bv_omega
      have hprev_cond : (BitVec.truncate 32 (1#64 : BitVec 64) != BitVec.truncate 32 (0#64 : BitVec 64)) = true := rfl
      have hprev_trunc : BitVec.truncate 32 (BitVec.zeroExtend 64 prevCtr) = prevCtr := by bv_omega
      have h16_trunc : ∀ x : BitVec 16, BitVec.truncate 16 (BitVec.zeroExtend 64 x) = x := fun _ => by bv_omega
      have h8_trunc : ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x := fun _ => by bv_omega
      simp only [hpk_sl 0 1 (by decide), hpk_sl 1 1 (by decide), hpk_sl 2 4 (by decide),
        hpk_sl 6 2 (by decide), hpk_sl 8 16 (by decide), hpk_sl 24 1 (by decide)]
      rw [show AtomSep.Pure.readSlice [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] 0 1 = [b7] from rfl,
          show AtomSep.Pure.readSlice [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] 1 1 = [b8] from rfl,
          show AtomSep.Pure.readSlice [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] 2 4 = [b9, b10, b11, b12] from rfl,
          show AtomSep.Pure.readSlice [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] 6 2 = [b13, b14] from rfl,
          show AtomSep.Pure.readSlice [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] 8 16 =
            [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] from rfl,
          show AtomSep.Pure.readSlice [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] 24 1 = [b31] from rfl]
      simp only [hpq_ne_m1, hpq_eq_m1, Bool.false_eq_true, hprev_cond, ↓reduceIte,
        hver_trunc, hprev_trunc, h16_trunc, h8_trunc, List.getD_cons_zero]
      rw [show leBytes32 (word32OfBytesLE [b3, b4, b5, b6] 0) = [b3, b4, b5, b6] by
            rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]; rfl,
          show leBytes32 (word32OfBytesLE [b9, b10, b11, b12] 0) = [b9, b10, b11, b12] by
            rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]; rfl,
          show leBytes16 (word16OfBytesLE [b13, b14] 0) = [b13, b14] by
            rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by simp)]; rfl,
          show leBytes64 (word64OfBytesLE
              [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] 0) =
              [b15, b16, b17, b18, b19, b20, b21, b22] by
            rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp)]; rfl,
          show leBytes64 (word64OfBytesLE
              [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] 8) =
              [b23, b24, b25, b26, b27, b28, b29, b30] by
            rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp)]; rfl]
      sep_rw [hpk_join]
      sep_rw [pack_bug13_sret m.Block sretPtr pqBuf ctBoxPtr canBoxPtr adBoxPtr pqCap
        pqBs ctBs adBs canonBs pad7 pk ctr prevCtr (verByte >>> 4)
        hsret120 hpad7 hpqPos hpqLe hpq63 hpqNe hpqBnd ctBoxLen canBoxLen adBoxLen
        sm hsm_ver hsm_pk hsm_ctr hsm_prev hsm_ct hsm_pq hsm_ser hsm_ad]
      -- Step `0x814`: `cbz x26, 0x474` (NOT taken since `rkCap ≥ rkBs.length > 0`), jump to `0x758`, call `___rust_dealloc`!
      sym_branch hrk_z
      · exfalso; exact ofNat64_ne_zero (by omega) (by omega) (beq_iff_eq.mp hrk_z)
      · sym_steps
        -- Forget `rkBs` to `ptsToUninit rkBuf rkCap` for `___rust_dealloc`!
        have hrk_uninit :
            (ptsTo rkBuf .full rkBs ∗
             ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length)) ⊢
            |==> ptsToUninit rkBuf rkCap := by
          refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rkBuf rkBs))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          conv_rhs => rw [show rkCap = rkBs.length + (rkCap - rkBs.length) by omega,
                          ptsToUninit_add (by omega)]
          exact Entails.rfl
        refine Reaches.bupd_left
          (Entails.trans (by sep_perm : _ ⊢ (ptsTo rkBuf .full rkBs ∗
              ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length)) ∗ _)
            (Entails.trans (sepConj_mono_left _ hrk_uninit) (bupd_frame_r _ _))) ?_
        sym_call (env.hdealloc rkBuf rkCap pa6 sa6)
        have hsimd3 := simd9To15_step hsimd3 hcs
        -- Step `0x760 -> 0x474 .. 0x494` (restore all callee-saved regs + `d8`, `add sp #0x250`, `ret`)!
        sym_steps to 0x494
        -- Demote every initialized stack slot back to `ptsToUninit` and reclaim `StackBelow rb0.sp reqStack`!
        refine reaches_forget_ptsTo (fb + 8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x14#64) 4 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x18#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x24#64) 4 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x28#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x38#64) 4 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x40#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x48#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x50#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x58#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x60#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x68#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x70#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x78#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x80#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x88#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x90#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xa0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xa8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xe0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xe8#64) 1 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xf0#64) 4 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xf4#64) 2 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0xf8#64) 7 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x1e0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x1e8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x1f0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x200#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x210#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x220#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x230#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (fb + 0x240#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
        have hjoin_0 :
            (ptsToUninit fb 8 ∗ ptsToUninit (fb + 8#64) 8 ∗ ptsToUninit (fb + 0x10#64) 4 ∗
             ptsToUninit (fb + 0x14#64) 4 ∗ ptsToUninit (fb + 0x18#64) 8 ∗
             ptsToUninit (fb + 0x20#64) 4 ∗ ptsToUninit (fb + 0x24#64) 4 ∗
             ptsToUninit (fb + 0x28#64) 16 ∗
             ptsToUninit (fb + 0x38#64) 4 ∗ ptsToUninit (fb + 0x3c#64) 4) =
            ptsToUninit fb 0x40 := by
          conv_rhs =>
            rw [show (0x40 : Nat) = 8 + (8 + (4 + (4 + (8 + (4 + (4 + (16 + (4 + 4)))))))) by decide]
            repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
          rfl
        have hjoin_40 :
            (ptsToUninit (fb + 0x40#64) 8 ∗ ptsToUninit (fb + 0x48#64) 8 ∗
             ptsToUninit (fb + 0x50#64) 8 ∗ ptsToUninit (fb + 0x58#64) 8 ∗
             ptsToUninit (fb + 0x60#64) 8 ∗ ptsToUninit (fb + 0x68#64) 8 ∗
             ptsToUninit (fb + 0x70#64) 8 ∗
             ptsToUninit (fb + 0x78#64) 8 ∗ ptsToUninit (fb + 0x80#64) 8 ∗
             ptsToUninit (fb + 0x88#64) 8 ∗ ptsToUninit (fb + 0x90#64) 16 ∗
             ptsToUninit (fb + 0xa0#64) 8 ∗ ptsToUninit (fb + 0xa8#64) 8) =
            ptsToUninit (fb + 0x40#64) 0x70 := by
          conv_rhs =>
            rw [show (0x70 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + (8 + 8))))))))))) by decide]
            repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
          rfl
        have hjoin_128 :
            (ptsToUninit (fb + 0x128#64) 24 ∗ ptsToUninit (fb + 0x140#64) 24 ∗
             ptsToUninit (fb + 0x158#64) 0x40) = ptsToUninit (fb + 0x128#64) 0x70 := by
          conv_rhs =>
            rw [show (0x70 : Nat) = 24 + (24 + 0x40) by decide,
                ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                BitVec.add_assoc, BitVec.add_assoc]
          rfl
        have he0_join :
            (ptsToUninit (fb + 0xe0#64) 8 ∗ ptsToUninit (fb + 0xe8#64) 1 ∗
             ptsToUninit (fb + 0xe9#64) 7 ∗ ptsToUninit (fb + 0xf0#64) 4 ∗
             ptsToUninit (fb + 0xf4#64) 2 ∗ ptsToUninit (fb + 0xf6#64) 2 ∗
             ptsToUninit (fb + 0xf8#64) 7 ∗ ptsToUninit (fb + 0xff#64) 1) =
            ptsToUninit (fb + 0xe0#64) 0x20 := by
          conv_rhs =>
            rw [show (0x20 : Nat) = 8 + (1 + (7 + (4 + (2 + (2 + (7 + 1)))))) by decide]
            repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
          rfl
        have hreclaim :
            (StackBelow fb (reqStack - 592) ∗
             ptsToUninit fb 0x40 ∗ ptsToUninit (fb + 0x40#64) 0x70 ∗
             ptsToUninit (fb + 0xb0#64) 0x18 ∗ ptsToUninit (fb + 0xc8#64) 0x18 ∗
             ptsToUninit (fb + 0xe0#64) 0x20 ∗ ptsToUninit (fb + 0x100#64) 0x18 ∗
             ptsToUninit (fb + 0x118#64) 0x10 ∗ ptsToUninit (fb + 0x128#64) 0x70 ∗
             ptsToUninit (fb + 0x198#64) 0x08 ∗ ptsToUninit (fb + 0x1a0#64) 0x40 ∗
             ptsToUninit (fb + 0x1e0#64) 8 ∗ ptsToUninit (fb + 0x1e8#64) 8 ∗
             ptsToUninit (fb + 0x1f0#64) 16 ∗ ptsToUninit (fb + 0x200#64) 16 ∗
             ptsToUninit (fb + 0x210#64) 16 ∗ ptsToUninit (fb + 0x220#64) 16 ∗
             ptsToUninit (fb + 0x230#64) 16 ∗ ptsToUninit (fb + 0x240#64) 16) ⊢
            StackBelow rb0.sp reqStack :=
          bug13_reclaim_frame (by omega) hsp0.2.2
        rw [← hjoin_0, ← hjoin_40, ← he0_join, ← hjoin_128] at hreclaim
        sep_rw [hreclaim]
        have hsp_back : fb + 592#64 = rb0.sp := by dsimp [fb]; bv_omega
        rcases hsimd3 with ⟨dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
        sym_ret
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ pa6)
        refine Entails.trans ?_ (sepExists_intro _ sa6)
        refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
        sep_perm

private theorem cap_cmn2_ne_true {c : Nat} (hc : c < 2 ^ 63) :
    (BitVec.ofNat 64 c + 2#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem leBytes128_word128_len16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h]

private theorem leBytes64_word64_len8 {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h]

private theorem varintLen_lt128 {n : Nat} (hn : n < 128) :
    varintLen (BitVec.ofNat 64 n) = 1 := by
  rw [varintLen_eq_encodeVarint_length]
  have hlt : BitVec.ofNat 64 n < 0x80#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  unfold CryptoVerification.LibsignalSpqrV1.encodeVarint
    CryptoVerification.LibsignalSpqrV1.encode_varint
    CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN
    CryptoVerification.LibsignalSpqrV1.encodeVarintLoop
  simp [hlt]

private theorem varintLen_u8_lt128 {b : BitVec 8} (hb : b.toNat < 128) :
    varintLen ((b.zeroExtend 32).zeroExtend 64) = 1 := by
  have heq : (b.zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  rw [heq]; exact varintLen_lt128 hb

private theorem pack_bug13_wireHdr (p : BitVec 64) (hp : p.toNat + 0x70 ≤ 2 ^ 64)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (rkLen ctLen pqLen adLen : Nat) (ctr prevCtr : BitVec 32)
    (hrkC : rkCap < 2 ^ 63) (hrkL : rkLen < 2 ^ 63)
    (hctC : ctCap < 2 ^ 63) (hctL : ctLen < 2 ^ 63)
    (hpqC : pqCap < 2 ^ 63) (hpqL : pqLen < 2 ^ 63)
    (hadC : adCap < 2 ^ 63) (hadL : adLen < 2 ^ 63) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 rkLen) ++ leBytes64 (BitVec.ofNat 64 ctCap)) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 ctBuf ++ leBytes64 (BitVec.ofNat 64 ctLen)) ∗
     ptsTo (p + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
     ptsTo (p + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 (BitVec.ofNat 64 adCap)) ∗
     ptsToU64 (p + 0x50#64) .full adBuf ∗
     ptsTo (p + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 adLen) ++ leBytes32 1#32 ++ leBytes32 ctr) ∗
     ptsTo (p + 0x68#64) .full (leBytes32 1#32 ++ leBytes32 prevCtr)) ⊢
    ProtoWireSignalMessageAt p .full
      (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctLen pqCap pqBuf pqLen adCap adBuf adLen
        ctr prevCtr) := by
  have ha : ∀ k1 k2 : BitVec 64, (p + k1) + k2 = p + (k1 + k2) :=
    fun _ _ => BitVec.add_assoc _ _ _
  have h58 : ptsTo (p + 0x58#64) .full
      (leBytes64 (BitVec.ofNat 64 adLen) ++ leBytes32 1#32 ++ leBytes32 ctr) =
      (ptsToU64 (p + 0x58#64) .full (BitVec.ofNat 64 adLen) ∗
       ptsToU32 (p + 0x60#64) .full 1#32 ∗ ptsToU32 (p + 0x64#64) .full ctr) := by
    have h1 := ptsTo_append (addr := p + 0x58#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 adLen)) (bs2 := leBytes32 1#32 ++ leBytes32 ctr)
      (by simp)
    have h2 := ptsTo_append (addr := p + 0x60#64) (dq := .full)
      (bs1 := leBytes32 1#32) (bs2 := leBytes32 ctr) (by simp)
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      ha, show (0x58#64 + 8#64 : BitVec 64) = 0x60#64 from rfl,
      show (0x60#64 + 4#64 : BitVec 64) = 0x64#64 from rfl, List.append_assoc] at h1 h2 ⊢
    rw [h1, h2]; rfl
  rw [h58]
  simp only [ptsToU64_pair_split, ptsToU32_pair_split, ha,
    show (0x10#64 + 8#64 : BitVec 64) = 0x18#64 from rfl,
    show (0x20#64 + 8#64 : BitVec 64) = 0x28#64 from rfl,
    show (0x30#64 + 8#64 : BitVec 64) = 0x38#64 from rfl,
    show (0x40#64 + 8#64 : BitVec 64) = 0x48#64 from rfl,
    show (0x68#64 + 4#64 : BitVec 64) = 0x6c#64 from rfl]
  unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt bug13WireHdr
  dsimp only
  simp only [ha, BitVec.reduceAdd]
  refine pure_sepConj_intro_left hp ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗
          ptsToU64 (p + 8#64) .full rkBuf ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rkLen)) ∗
        (ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 ctCap) ∗
          ptsToU64 (p + 0x20#64) .full ctBuf ∗
          ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 ctLen)) ∗
        (ptsToU64 (p + 0x30#64) .full (BitVec.ofNat 64 pqCap) ∗
          ptsToU64 (p + 0x38#64) .full pqBuf ∗
          ptsToU64 (p + 0x40#64) .full (BitVec.ofNat 64 pqLen)) ∗
        (ptsToU64 (p + 0x48#64) .full (BitVec.ofNat 64 adCap) ∗
          ptsToU64 (p + 0x50#64) .full adBuf ∗
          ptsToU64 (p + 0x58#64) .full (BitVec.ofNat 64 adLen)) ∗
        (ptsToU32 (p + 0x60#64) .full 1#32 ∗ ptsToU32 (p + 0x64#64) .full ctr) ∗
        (ptsToU32 (p + 0x68#64) .full 1#32 ∗ ptsToU32 (p + 0x6c#64) .full prevCtr)) ?_
  exact sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hrkC, hrkL⟩ Entails.rfl)
    (sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hctC, hctL⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hpqC, hpqL⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hadC, hadL⟩ Entails.rfl)
          (sepConj_mono (pure_sepConj_intro_left (by bv_omega) Entails.rfl)
            (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1400000 in
/-- Stage 2 (`0x3b8..0x570`): unpacks the 4 decoded `RustVecU8Own`s, populates `ProtoWireSignalMessageAt`,
allocates and populates the canonicalized `Vec<u8>` (`canonVer :: protoBs ++ mac8`) via
`bug13ProtoSmEncodeAtom`, drops dummy `SPE`, deserializes `PublicKey`, and hands off to
`stage3_pack_and_return` at `0x5a0`. -/
private theorem stage2_canonicalize_and_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 rb2 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (verByte cByte pByte : BitVec 8) (rkBs ctBs pqBs adBs mac8 : List (BitVec 8))
    (pk : PublicKey) (pa2 sa2 physAvail slotsAvail : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp2 : rb2.sp = rb0.sp - 0x250#64)
    (hx29 : rb2.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : rb2.x19 = sretPtr)
    (hx21 : rb2.x21 = slicePtr)
    (hx24 : rb2.x24 = verByte.zeroExtend 64)
    (hx27 : rb2.x27 = 0#64)
    (hsimd2 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb2)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (_hvLo : 0x30 ≤ verByte.toNat) (hvHi : verByte.toNat ≤ 0x4f)
    (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrkPos : 0 < rkBs.length) (hrk128 : rkBs.length < 128)
    (hctPos : 0 < ctBs.length) (hct128 : ctBs.length < 128)
    (hpqPos : 0 < pqBs.length) (hpq128 : pqBs.length < 128)
    (hadPos : 0 < adBs.length) (had128 : adBs.length < 128)
    (hpkDes : PublicKey.deserialize rkBs = .ok pk) (hmac8 : mac8.length = 8)
    (letProto : List (BitVec 8))
    (hproto_eq : letProto =
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
      [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs)
    (hbs_len_x20 : rb2.x20 = BitVec.ofNat 64 (verByte :: (letProto ++ mac8)).length)
    (_hsliceBnd : slicePtr.toNat + (verByte :: (letProto ++ mac8)).length ≤ 2 ^ 64)
    (hpa2_bud : mallocPhysCost (verByte :: (letProto ++ mac8)).length +
      vecIntoBoxedPhysCost ctBs + vecIntoBoxedPhysCost adBs +
      vecIntoBoxedPhysCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)) ≤ pa2)
    (hsa2_bud : mallocSlotsCost (verByte :: (letProto ++ mac8)).length +
      vecIntoBoxedSlotsCost ctBs + vecIntoBoxedSlotsCost adBs +
      vecIntoBoxedSlotsCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)) ≤ sa2)
    (hpa2_fin : physAvail - bug13TryFromPhysNeed (verByte :: (letProto ++ mac8)).length ≤
      pa2 - mallocPhysCost (verByte :: (letProto ++ mac8)).length -
        vecIntoBoxedPhysCost ctBs - vecIntoBoxedPhysCost adBs -
        vecIntoBoxedPhysCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)))
    (hsa2_fin : slotsAvail - bug13TryFromSlotsNeed ≤
      sa2 - mallocSlotsCost (verByte :: (letProto ++ mac8)).length -
        vecIntoBoxedSlotsCost ctBs - vecIntoBoxedSlotsCost adBs -
        vecIntoBoxedSlotsCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8))) :
    let fb := rb0.sp - 0x250#64
    let bs := verByte :: (letProto ++ mac8)
    let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
    let sm : SignalMessage :=
      { messageVersion := verByte >>> 4, senderRatchetKey := pk,
        counter := cByte.zeroExtend 32, previousCounter := pByte.zeroExtend 32,
        ciphertext := ctBs, pqRatchet := pqBs, addresses := some adBs,
        serialized := canonVer :: (letProto ++ mac8) }
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToUninit fb 0x40 ∗
       ptsToUninit (fb + 0x40#64) 0x70 ∗
       ptsToUninit (fb + 0xb0#64) 0x18 ∗
       ptsToUninit (fb + 0xc8#64) 0x18 ∗
       ptsToUninit (fb + 0xe0#64) 0x20 ∗
       ptsToUninit (fb + 0x100#64) 0x18 ∗
       ptsToUninit (fb + 0x118#64) 0x10 ∗
       RustVecU8Own m.Block (fb + 0x128#64) .full rkBs ∗
       RustVecU8Own m.Block (fb + 0x140#64) .full ctBs ∗
       RustVecU8Own m.Block (fb + 0x158#64) .full pqBs ∗
       RustVecU8Own m.Block (fb + 0x170#64) .full adBs ∗
       ptsToU32 (fb + 0x188#64) .full 1#32 ∗
       ptsToU32 (fb + 0x18c#64) .full (cByte.zeroExtend 32) ∗
       ptsToU32 (fb + 0x190#64) .full 1#32 ∗
       ptsToU32 (fb + 0x194#64) .full (pByte.zeroExtend 32) ∗
       ptsToUninit (fb + 0x198#64) 0x08 ∗
       ptsToUninit (fb + 0x1a0#64) 0x40 ∗
       ptsToU64 (fb + 0x1e0#64) .full (rb0.simd.v8.truncate 64) ∗
       ptsToUninit (fb + 0x1e8#64) 8 ∗
       ptsTo (fb + 0x1f0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x200#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x210#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x220#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x230#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x240#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗
       ptsTo slicePtr dqSlice bs ∗
       m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ pa sa : Nat,
          ⌜physAvail - bug13TryFromPhysNeed bs.length ≤ pa ∧
            slotsAvail - bug13TryFromSlotsNeed ≤ sa⌝ ∗
          SignalMessageOwn m.Block sretPtr .full sm sm.addresses ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) := by
  intro fb bs canonVer sm
  have hcode := env.hcode
  have hst := smTryFromStackNeed_bounds m
  have hsp0_align : rb0.sp.toNat % 16 = 0 := hsp0.1
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp only [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp only [fb]; bv_omega
  have hproto_len : letProto.length = 12 + rkBs.length + ctBs.length + pqBs.length + adBs.length := by
    rw [hproto_eq]; simp; omega
  have hbs_len_eq : bs.length = 1 + letProto.length + 8 := by
    simp [bs, hmac8]; omega
  have hbs_max : bs.length ≤ 2097152 := by omega
  have hbs_pos : 0 < bs.length := by omega
  have hrb2_eq : rb2 = { rb2 with
      x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
      x24 := verByte.zeroExtend 64, x27 := 0#64, x29 := fb + 0x1f0#64, sp := fb } := by
    cases rb2; dsimp only at hx19 hbs_len_x20 hx21 hx24 hx27 hx29 hsp2
    rw [hx19, hbs_len_x20, hx21, hx24, hx27, hx29, hsp2]
  rw [hrb2_eq] at hsimd2 ⊢
  have hven4CC := env.hno_ven 0x4cc
  have hven4D8 := env.hno_ven 0x4d8
  have hven504 := env.hno_ven 0x504
  have hven558 := env.hno_ven 0x558
  have hven568 := env.hno_ven 0x568
  -- Unpack all 4 decoded `RustVecU8Own`s at `fb + 0x128..0x188`.
  sep_rw [rustVec_unpack m.Block (fb + 0x128#64) rkBs hrkPos]
  sym_open_inv as ⟨rkCap, rkBuf, _, hrkLe, hrkCapPos, hrk63, hrkNe, hrkBnd, hrkLenBnd⟩
  sep_rw [rustVec_unpack m.Block (fb + 0x140#64) ctBs hctPos]
  sym_open_inv as ⟨ctCap, ctBuf, _, hctLe, hctCapPos, hct63, hctNe, hctBnd, hctLenBnd⟩
  sep_rw [rustVec_unpack m.Block (fb + 0x158#64) pqBs hpqPos]
  sym_open_inv as ⟨pqCap, pqBuf, _, hpqLe, hpqCapPos, hpq63, hpqNe, hpqBnd, hpqLenBnd⟩
  sep_rw [rustVec_unpack m.Block (fb + 0x170#64) adBs hadPos]
  sym_open_inv as ⟨adCap, adBuf, _, hadLe, hadCapPos, had63, hadNe, hadBnd, hadLenBnd⟩
  -- Combine adjacent words at `fb + 0x128..0x198` for the `ldp` / `ldur q0` / `ldur x9` loads at `0x3b8..0x454`.
  have h128_p : (ptsToU64 (fb + 0x128#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (fb + 0x128#64 + 8#64) .full rkBuf) =
      ptsTo (fb + 0x128#64) .full (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) :=
    (ptsToU64_pair_split (fb + 0x128#64) _ _).symm
  have h140_p : (ptsToU64 (fb + 0x140#64) .full (BitVec.ofNat 64 ctCap) ∗
      ptsToU64 (fb + 0x140#64 + 8#64) .full ctBuf) =
      ptsTo (fb + 0x140#64) .full (leBytes64 (BitVec.ofNat 64 ctCap) ++ leBytes64 ctBuf) :=
    (ptsToU64_pair_split (fb + 0x140#64) _ _).symm
  have h158_p : (ptsToU64 (fb + 0x158#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (fb + 0x158#64 + 8#64) .full pqBuf) =
      ptsTo (fb + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) :=
    (ptsToU64_pair_split (fb + 0x158#64) _ _).symm
  have h170_p : (ptsToU64 (fb + 0x170#64) .full (BitVec.ofNat 64 adCap) ∗
      ptsToU64 (fb + 0x170#64 + 8#64) .full adBuf) =
      ptsTo (fb + 0x170#64) .full (leBytes64 (BitVec.ofNat 64 adCap) ++ leBytes64 adBuf) :=
    (ptsToU64_pair_split (fb + 0x170#64) _ _).symm
  let q0Bytes := leBytes64 (BitVec.ofNat 64 adBs.length) ++ leBytes32 1#32 ++ leBytes32 (cByte.zeroExtend 32)
  let x9Bytes := leBytes32 1#32 ++ leBytes32 (pByte.zeroExtend 32)
  have hq0_len : q0Bytes.length = 16 := by simp [q0Bytes]
  have hx9_len : x9Bytes.length = 8 := by simp [x9Bytes]
  have h180_q0 :
      (ptsToU64 (fb + 0x170#64 + 16#64) .full (BitVec.ofNat 64 adBs.length) ∗
       ptsToU32 (fb + 0x188#64) .full 1#32 ∗
       ptsToU32 (fb + 0x18c#64) .full (cByte.zeroExtend 32)) ⊢
      ptsTo (fb + 0x180#64) .full q0Bytes := by
    have h1 := ptsTo_append (addr := fb + 0x180#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 adBs.length))
      (bs2 := leBytes32 1#32 ++ leBytes32 (cByte.zeroExtend 32)) (by simp)
    have h2 := ptsTo_append (addr := fb + 0x188#64) (dq := .full)
      (bs1 := leBytes32 1#32) (bs2 := leBytes32 (cByte.zeroExtend 32)) (by simp)
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 ⊢
    dsimp only [q0Bytes, ptsToU64, ptsToU32]
    rw [List.append_assoc, h1, h2]; sep_perm
  have h190_x9 :
      (ptsToU32 (fb + 0x190#64) .full 1#32 ∗
       ptsToU32 (fb + 0x194#64) .full (pByte.zeroExtend 32)) ⊢
      ptsTo (fb + 0x190#64) .full x9Bytes := by
    have h := ptsToU32_pair_split (fb + 0x190#64) 1#32 (pByte.zeroExtend 32)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact Entails.of_eq h.symm
  sep_rw [Entails.of_eq h128_p, Entails.of_eq h140_p, Entails.of_eq h158_p, Entails.of_eq h170_p,
    h180_q0, h190_x9]
  -- Split destination slots at `fb + 0x00..0x40`, `fb + 0x40..0xb0`, `fb + 0xb0..0xc8`, `fb + 0xc8..0xe0`.
  have h0_sp : ptsToUninit fb 0x40 =
      (ptsToUninit fb 0x28 ∗ ptsToUninit (fb + 0x28#64) 16 ∗ ptsToUninit (fb + 0x38#64) 8) := by
    conv_lhs => rw [show (0x40 : Nat) = 0x28 + (16 + 8) from rfl]
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h40_sp : ptsToUninit (fb + 0x40#64) 0x70 =
      (ptsToUninit (fb + 0x40#64) 16 ∗ ptsToUninit (fb + 0x50#64) 16 ∗
       ptsToUninit (fb + 0x60#64) 16 ∗ ptsToUninit (fb + 0x70#64) 16 ∗
       ptsToUninit (fb + 0x80#64) 16 ∗ ptsToUninit (fb + 0x90#64) 8 ∗
       ptsToUninit (fb + 0x98#64) 16 ∗ ptsToUninit (fb + 0xa8#64) 8) := by
    rw [show (0x70 : Nat) = 16 + (16 + (16 + (16 + (16 + (8 + (16 + 8)))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  have hb0_sp : ptsToUninit (fb + 0xb0#64) 0x18 =
      (ptsToUninit (fb + 0xb0#64) 16 ∗ ptsToUninit (fb + 0xc0#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  have hc8_sp : ptsToUninit (fb + 0xc8#64) 0x18 =
      (ptsToUninit (fb + 0xc8#64) 16 ∗ ptsToUninit (fb + 0xd8#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  rw [h0_sp, h40_sp, hb0_sp, hc8_sp]
  -- Step `0x3b8 .. 0x458` (`b.ne 0x498` on `cmn x26, #2`)!
  sym_steps
  sym_branch hcmn2
  · -- Taken (`cmn x26, #2 != 0`) -> `0x498 .. 0x4cc` (`bl rust_no_alloc_shim`)!
    sym_steps
    rw [leBytes128_word128_len16 hq0_len, leBytes64_word64_len8 hx9_len]
    -- Forget `[fb + 0xb0..0xc8]` (scratch `q0`/`x9`) and `[fb + 0x128..0x198]` (old decoded Vec headers)!
    refine reaches_forget_ptsTo (fb + 0xb0#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [q0Bytes]) ?_
    refine reaches_forget_ptsTo (fb + 0xc0#64) 8 (by sep_cancel; exact Entails.rfl) (by simp [x9Bytes]) ?_
    refine reaches_forget_ptsTo (fb + 0x128#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x128#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x140#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x140#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x158#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x158#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x170#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (fb + 0x180#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [q0Bytes]) ?_
    refine reaches_forget_ptsTo (fb + 0x190#64) 8 (by sep_cancel; exact Entails.rfl) (by simp [x9Bytes]) ?_
    have hb0_re : (ptsToUninit (fb + 0xb0#64) 16 ∗ ptsToUninit (fb + 0xc0#64) 8) =
        ptsToUninit (fb + 0xb0#64) 0x18 := by
      rw [hb0_sp]
    have h128_re :
        (ptsToUninit (fb + 0x128#64) 16 ∗ ptsToUninit (fb + 0x128#64 + 16#64) 8 ∗
         ptsToUninit (fb + 0x140#64) 16 ∗ ptsToUninit (fb + 0x140#64 + 16#64) 8 ∗
         ptsToUninit (fb + 0x158#64) 16 ∗ ptsToUninit (fb + 0x158#64 + 16#64) 8 ∗
         ptsToUninit (fb + 0x170#64) 16 ∗ ptsToUninit (fb + 0x180#64) 16 ∗
         ptsToUninit (fb + 0x190#64) 8) =
        (ptsToUninit (fb + 0x128#64) 8 ∗ ptsToUninit (fb + 0x130#64) 40 ∗
         ptsToUninit (fb + 0x158#64) 0x40) := by
      have hL :
          (ptsToUninit (fb + 0x128#64) 16 ∗ ptsToUninit (fb + 0x128#64 + 16#64) 8 ∗
           ptsToUninit (fb + 0x140#64) 16 ∗ ptsToUninit (fb + 0x140#64 + 16#64) 8 ∗
           ptsToUninit (fb + 0x158#64) 16 ∗ ptsToUninit (fb + 0x158#64 + 16#64) 8 ∗
           ptsToUninit (fb + 0x170#64) 16 ∗ ptsToUninit (fb + 0x180#64) 16 ∗
           ptsToUninit (fb + 0x190#64) 8) = ptsToUninit (fb + 0x128#64) 0x70 := by
        rw [show (0x70 : Nat) = 16 + (8 + (16 + (8 + (16 + (8 + (16 + (16 + 8))))))) by decide]
        repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
        rfl
      have hR :
          (ptsToUninit (fb + 0x128#64) 8 ∗ ptsToUninit (fb + 0x130#64) 40 ∗
           ptsToUninit (fb + 0x158#64) 0x40) = ptsToUninit (fb + 0x128#64) 0x70 := by
        rw [show (0x70 : Nat) = 8 + (40 + 0x40) by decide]
        repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
        rfl
      rw [hL, hR]
    sep_rw [Entails.of_eq hb0_re, Entails.of_eq h128_re]
    -- Pack `ProtoWireSignalMessageAt (fb + 0x40)`!
    sep_rw [pack_bug13_wireHdr (fb + 0x40#64) (by dsimp [fb]; bv_omega)
      rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf
      rkBs.length ctBs.length pqBs.length adBs.length
      (cByte.zeroExtend 32) (pByte.zeroExtend 32)
      hrk63 (by omega) hct63 (by omega) hpq63 (by omega) had63 (by omega)]
    -- Call `rust_no_alloc_shim` (`0x4cc`) + `rust_alloc(bs.length, 1)` (`0x4d8`)!
    sym_call env.hnoAllocShim
    have hsimd2 := simd9To15_step hsimd2 hcs
    sym_steps
    have hbs_mreq : bs.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
    have hbs_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpa2_alloc : mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ pa2 := by
      rw [hbs_toNat]
      change mallocPhysCost bs.length + _ + _ + _ ≤ pa2 at hpa2_bud
      omega
    have hsa2_alloc : mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ sa2 := by
      rw [hbs_toNat]
      change mallocSlotsCost bs.length + _ + _ + _ ≤ sa2 at hsa2_bud
      omega
    have hbs_mreq' : (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ := by
      rw [hbs_toNat]; exact hbs_mreq
    have hbs_pos' : 0 < (BitVec.ofNat 64 bs.length).toNat := by
      rw [hbs_toNat]; exact hbs_pos
    sym_call (env.halloc pa2 sa2)
    have hsimd2 := simd9To15_step hsimd2 hcs
    rw [hbs_toNat]
    sym_open_inv as ⟨hcanNe, _, hcanBnd⟩
    set canBuf := rb_ret.x0
    set pa3 := pa2 - mallocPhysCost bs.length
    set sa3 := sa2 - mallocSlotsCost bs.length
    -- Split `ptsToUninit canBuf bs.length` into `1 + (bs.length - 1)` so `strb w8, [x0]` writes `canonVer`!
    have hcan_sp : ptsToUninit canBuf bs.length =
        (ptsToUninit canBuf 1 ∗ ptsToUninit (canBuf + 1#64) (bs.length - 1)) := by
      conv_lhs => rw [show bs.length = 1 + (bs.length - 1) by omega]
      rw [ptsToUninit_add (by omega)]
    rw [hcan_sp]
    -- Step `0x4dc..0x504` (`bl bug13ProtoSmEncodeAtom`)!
    sym_branch hcan_z
    · exfalso; exact hcanNe (beq_iff_eq.mp hcan_z)
    · sym_steps
      rw [canonVer_hw_eq hvHi]
      -- Pack `VecU8CapOwn (fb + 0xc8) canBuf bs.length [canonVer]`!
      have hcan_vec1 :
          (ptsTo (fb + 0xc8#64) .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 canBuf) ∗
           ptsTo (fb + 0xd8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
           ptsTo canBuf .full [canonVer] ∗
           ptsToUninit (canBuf + 1#64) (bs.length - 1)) ⊢
          VecU8CapOwn (fb + 0xc8#64) canBuf bs.length [canonVer] := by
        rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
        unfold VecU8CapOwn
        have hcanBnd64 : canBuf.toNat + bs.length ≤ 2 ^ 64 :=
          Nat.le_trans hcanBnd (by unfold USER_VA_LIMIT; omega)
        refine pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by simp; omega, hbs_pos, by omega, hcanNe, hcanBnd64⟩ ?_
        simp only [List.length_singleton]
        sep_perm
      sep_rw [hcan_vec1]
      -- Prove `protoWireSignalMessageEncodedLen hdr = letProto.length`!
      have henc_len_eq :
          protoWireSignalMessageEncodedLen
            (bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
              pqCap pqBuf pqBs.length adCap adBuf adBs.length
              (cByte.zeroExtend 32) (pByte.zeroExtend 32)) = letProto.length := by
        unfold bug13WireHdr protoWireSignalMessageEncodedLen optBytesFieldLen optU32FieldLen Option.map
        dsimp only
        rw [varintLen_lt128 hrk128, varintLen_u8_lt128 hc, varintLen_u8_lt128 hp,
            varintLen_lt128 hct128, varintLen_lt128 hpq128, varintLen_lt128 had128, hproto_len]
        omega
      -- Call `bug13_proto_sm_encode_ok` at `0x504`!
      have henc_ok := bug13_proto_sm_encode_ok (ctx := ctx) (pl := pl) (onExit := onExit)
        (fb + 0x128#64) (fb + 0x40#64) (fb + 0xc8#64) canBuf .full
        rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf .full .full .full .full
        rkBs ctBs pqBs adBs (cByte.zeroExtend 32) (pByte.zeroExtend 32) bs.length [canonVer]
        env.hcodeEnc env.hno_venEnc env.henclen env.hvarint env.hmemcpy
      sym_call henc_ok
      have hsimd2 := simd9To15_step hsimd2 hcs
      -- Rewrite `CryptoVerification.LibsignalProtoCodec.encode pm = letProto`!
      have hpm_enc : CryptoVerification.LibsignalProtoCodec.encode
          { ratchetKey := some rkBs, counter := some (cByte.zeroExtend 32),
            previousCounter := some (pByte.zeroExtend 32), ciphertext := some ctBs,
            pqRatchet := some pqBs, addresses := some adBs } = letProto := by
        rw [hproto_eq]; exact protoSignalCodec_encode_canon hc hp hrk128 hct128 hpq128 had128
      rw [hpm_enc]
      -- Unpack `VecU8CapOwn (fb + 0xc8) canBuf bs.length ([canonVer] ++ letProto)` to append `mac8`!
      have hcan_unp : VecU8CapOwn (fb + 0xc8#64) canBuf bs.length ([canonVer] ++ letProto) ⊢
          ptsToU64 (fb + 0xc8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (fb + 0xd0#64) .full canBuf ∗
          ptsToU64 (fb + 0xd8#64) .full (BitVec.ofNat 64 (1 + letProto.length)) ∗
          ptsTo canBuf .full (canonVer :: letProto) ∗
          ptsToUninit (canBuf + BitVec.ofNat 64 (1 + letProto.length)) 8 := by
        unfold VecU8CapOwn
        refine pure_sepConj_elim_left fun _ => ?_
        simp only [List.cons_append, List.nil_append, List.length_cons,
          show 1 + letProto.length = letProto.length + 1 by omega,
          show bs.length - (letProto.length + 1) = 8 by omega,
          BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm
      -- Split `ptsTo slicePtr dqSlice bs` into `(verByte :: letProto)` + `ptsToU64` at `(slicePtr + bs.length) - 8`!
      have hmac_addr : slicePtr + BitVec.ofNat 64 (bs.length + 18446744073709551608) =
          slicePtr + BitVec.ofNat 64 (letProto.length + 1) := by
        rw [hbs_len_eq]; bv_omega
      have hslice_sp : ptsTo slicePtr dqSlice bs =
          (ptsTo slicePtr dqSlice (verByte :: letProto) ∗
           ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length + 18446744073709551608)) dqSlice
             (word64OfBytesLE mac8 0)) := by
        rw [hmac_addr]
        dsimp only [ptsToU64]
        rw [leBytes64_word64_len8 hmac8]
        have h := ptsTo_append (addr := slicePtr) (dq := dqSlice)
          (bs1 := verByte :: letProto) (bs2 := mac8) (by simp; omega)
        simp only [List.cons_append, List.length_cons] at h
        exact h
      sep_rw [hcan_unp, Entails.of_eq hslice_sp]
      -- Step `0x508 .. 0x52c` (`0#64 != 1#64` auto-resolved, stops at `b.ls` `hmac_fit` at `0x52c`)!
      sym_steps
      sym_branch hmac_fit
      · exfalso
        have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (1 + letProto.length) = 8#64 := by
          rw [hbs_len_eq]; bv_omega
        rw [hsub] at hmac_fit; simp at hmac_fit
      · -- Materialize `[fb + 0x130..0x158]` (40 B) for `drop_glue_spe` #1!
        refine reaches_mat_uninit (fb + 0x130#64) 40 (by sep_cancel; exact Entails.rfl) fun pl40_1 hpl40_1 => ?_
        sym_steps to 0x530
        sym_step
        sym_steps
        sym_branch hrk_cmn1
        · exfalso; rw [cap_cmn1_ne_true hrk63] at hrk_cmn1; cases hrk_cmn1
        · sym_steps
          -- Pack `VecU8CapOwn (fb + 0xc8) canBuf bs.length (canonVer :: (letProto ++ mac8))`!
          rw [leBytes64_word64_len8 hmac8]
          have hcan_join :
              (ptsToU64 (fb + 0xc8#64) .full (BitVec.ofNat 64 bs.length) ∗
               ptsToU64 (fb + 0xd0#64) .full canBuf ∗
               ptsToU64 (fb + 0xd8#64) .full (BitVec.ofNat 64 (1 + letProto.length) + 8#64) ∗
               ptsTo canBuf .full (canonVer :: letProto) ∗
               ptsTo (canBuf + BitVec.ofNat 64 (1 + letProto.length)) .full mac8) ⊢
              VecU8CapOwn (fb + 0xc8#64) canBuf bs.length (canonVer :: (letProto ++ mac8)) := by
            have hlen_add : BitVec.ofNat 64 (1 + letProto.length) + 8#64 =
                BitVec.ofNat 64 (canonVer :: (letProto ++ mac8)).length := by
              simp [hmac8]; bv_omega
            have hbytes :
                (ptsTo canBuf .full (canonVer :: letProto) ∗
                 ptsTo (canBuf + BitVec.ofNat 64 (1 + letProto.length)) .full mac8) =
                ptsTo canBuf .full (canonVer :: (letProto ++ mac8)) := by
              have h := ptsTo_append (addr := canBuf) (dq := .full)
                (bs1 := canonVer :: letProto) (bs2 := mac8) (by simp; omega)
              simp only [List.cons_append, List.length_cons,
                show 1 + letProto.length = letProto.length + 1 by omega] at h ⊢
              exact h.symm
            have hcanBnd64 : canBuf.toNat + bs.length ≤ 2 ^ 64 :=
              Nat.le_trans hcanBnd (by unfold USER_VA_LIMIT; omega)
            rw [hlen_add]
            unfold VecU8CapOwn
            refine pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega,
              by simp [bs, hmac8], hbs_pos, by omega, hcanNe, hcanBnd64⟩ ?_
            rw [show bs.length - (canonVer :: (letProto ++ mac8)).length = 0 by simp [bs, hmac8],
                ptsToUninit_zero, sepConj_emp, ← hbytes]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_perm
          sep_rw [hcan_join, Entails.of_eq hslice_sp.symm]
          -- Call `drop_glue_spe` #1 at `0x558`!
          have hx21_spe : (2#64 &&& 0xffffffffffff#64 ||| 0x8000#64 <<< 48) = speTagBaseWord + 2#64 := by
            decide
          try rw [hx21_spe]
          sep_rw [spe_copy2_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega) pl40_1 hpl40_1]
          sym_call (env.hdropSpe (fb + 0x128#64) (.copy 2 pl40_1) pa3 sa3)
          have hsimd2 := simd9To15_step hsimd2 hcs
          -- Split `ptsToUninit (fb + 0x128) 48` into `40 + 8` and join `8 + 0x40 = 0x48` at `fb + 0x150`!
          have h128_40 :
              (ptsToUninit (fb + 0x128#64) 48 ∗ ptsToUninit (fb + 0x158#64) 0x40) =
              (ptsToUninit (fb + 0x128#64) 40 ∗ ptsToUninit (fb + 0x150#64) 0x48) := by
            rw [show (48 : Nat) = 40 + 8 by decide, ptsToUninit_add (by decide),
                show (0x48 : Nat) = 8 + 0x40 by decide, ptsToUninit_add (by decide),
                BitVec.add_assoc, BitVec.add_assoc, sepConj_assoc]; rfl
          sep_rw [Entails.of_eq h128_40]
          -- Step `0x55c..0x568`: `bl PublicKey::deserialize`!
          sym_steps
          sym_call (env.hpkDeser (fb + 0x128#64) rkBuf .full rkBs)
          have hsimd2 := simd9To15_step hsimd2 hcs
          rw [hpkDes]
          -- Step `0x56c..0x570` (`ldurb w8, [fb+0x128]; tbz w8, #0, 0x5a0`)!
          dsimp only [CurvePubKeyResultOwn]
          sym_open_inv as ⟨pad7, hpad7_bnd, hpad7_len⟩
          sym_steps to 0x5a0
          sym_bind_regs r5a0
          have hpk_repack :
              (ptsToU8 (fb + 0x128#64) .full 0#8 ∗
               PublicKeyAt (fb + 0x128#64 + 1#64) .full pk ∗
               ptsTo (fb + 0x128#64 + 33#64) .full pad7) ⊢
              CurvePubKeyResultOwn (fb + 0x128#64) .full (.ok pk) := by
            dsimp only [CurvePubKeyResultOwn]
            exact Entails.trans (pure_sepConj_intro_left (And.intro hpad7_bnd hpad7_len) Entails.rfl)
              (sepExists_intro (fun pad7 =>
                ⌜(fb + 0x128#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
                ptsToU8 (fb + 0x128#64) .full 0#8 ∗
                PublicKeyAt (fb + 0x128#64 + 1#64) .full pk ∗
                ptsTo (fb + 0x128#64 + 33#64) .full pad7) pad7)
          -- Hand off to `stage3_pack_and_return` at `0x5a0`!
          refine Reaches.mono_pre ?_
            (stage3_pack_and_return m env rb0 r5a0 reqStack sretPtr slicePtr canBuf
              rkBuf ctBuf pqBuf adBuf dqSlice verByte rkCap ctCap pqCap adCap
              rkBs ctBs pqBs adBs bs (canonVer :: (letProto ++ mac8)) pk
              (cByte.zeroExtend 32) (pByte.zeroExtend 32) pa3 sa3 physAvail slotsAvail sm
              hsp0 rfl rfl rfl hx21_spe rfl rfl rfl rfl rfl
              (by exact hsimd2) hsret120
              (by simp [bs, hmac8]) hbs_pos hbs_max
              hrkPos hrkLe hrk63 hrkNe hrkBnd
              hctPos hctLe hct63 hctNe hctBnd (by unfold MAX_MALLOC_REQ; omega)
              hpqPos hpqLe hpq63 hpqNe hpqBnd
              hadPos hadLe had63 hadNe hadBnd (by unfold MAX_MALLOC_REQ; omega)
              (by dsimp only [pa3, bs, canonVer] at *; omega)
              (by dsimp only [sa3, bs, canonVer] at *; omega)
              (by dsimp only [pa3, bs, canonVer] at *; omega)
              (by dsimp only [sa3, bs, canonVer] at *; omega)
              rfl rfl rfl rfl rfl rfl rfl rfl)
          sep_rw [hpk_repack]
          sep_perm
  · -- Fallthrough (`cmn x26, #2 == 0`): impossible since `rkCap < 2^63`!
    exfalso
    simp only [bne_eq_false_iff_eq] at hcmn2
    have := cap_cmn2_ne_true hrk63
    simp [hcmn2] at this

private theorem peel_byte {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {rest : List (BitVec 8)}
    (hlen : 1 + rest.length < 2 ^ 64) :
    ptsTo p dq (b :: rest) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := rest) (by simp; omega)
  simp only [List.singleton_append, List.length_singleton] at h
  exact h

private theorem peel_prefix {p : BitVec 64} {dq : Dfrac} {xs rest : List (BitVec 8)}
    (hlen : xs.length + rest.length < 2 ^ 64) :
    ptsTo p dq (xs ++ rest) = (ptsTo p dq xs ∗ ptsTo (p + BitVec.ofNat 64 xs.length) dq rest) :=
  ptsTo_append (addr := p) (dq := dq) (bs1 := xs) (bs2 := rest) (Nat.le_of_lt hlen)

private theorem ro_cst8_offa8_pts {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded mutCst8Offa8Atom pl) :
    ctx ⊢ ptsTo (pl.atomAddr mutCst8Offa8Atom.id) .discarded (leBytes64 1#64) := by
  have hb : AtomSep.ObjLink.realizeRODataBytes mutCst8Offa8Atom pl = leBytes64 1#64 := by
    change mutCst8Offa8Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (AtomSep.ObjLink.roDataAtomLoaded_realizes_bytes mutCst8Offa8Atom pl)

private theorem simd_v8_trunc64_of_cs {r1 r2 : MachineRegs}
    (hcs : CalleeSavedPreserved r1 r2)
    (hv8 : r1.simd.v8.truncate 64 = 1#64) :
    r2.simd.v8.truncate 64 = 1#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, _, _, _, _, _, _, _⟩ := hcs
  rw [d8, hv8]

private theorem simd_v8_trunc64_step {r1 r1' r2 : MachineRegs}
    (hv8 : r1.simd.v8.truncate 64 = 1#64)
    (hcs : CalleeSavedPreserved r1' r2)
    (heq : r1'.simd.v8 = r1.simd.v8 := by rfl) :
    r2.simd.v8.truncate 64 = 1#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, _, _, _, _, _, _, _⟩ := hcs
  rw [d8, heq, hv8]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2500000 in
/-- Top-level layout-generic `0-sorry` `AbiCallOk` contract for the `Bug13`-mutated
`SignalMessage::try_from` (`bug13SmTryFromAtom`) on any canonical 6-field input
`Bug13CanonicalInput bs`. -/
theorem bug13_signal_message_try_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (hcanon : Bug13CanonicalInput bs)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug13SmTryFromAtom.id) ctx
      (bug13SignalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (bug13TryFromPhysNeed bs.length) bug13TryFromSlotsNeed
        (smTryFromStackNeed m)) := by
  obtain ⟨verByte, cByte, pByte, rkBs, ctBs, pqBs, adBs, mac8, pk,
    hvLo, hvHi, hc, hp, hrkPos, hrk128, hctPos, hct128, hpqPos, hpq128, hadPos, had128,
    hpkDes, hmac8, hbs_eq⟩ := hcanon
  let letProto :=
    [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
    [0x10#8, cByte, 0x18#8, pByte] ++
    [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
    [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
    [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
  have hbs_def : bs = verByte :: (letProto ++ mac8) := hbs_eq
  subst hbs_def
  let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
  let sm : SignalMessage :=
    { messageVersion := verByte >>> 4, senderRatchetKey := pk,
      counter := cByte.zeroExtend 32, previousCounter := pByte.zeroExtend 32,
      ciphertext := ctBs, pqRatchet := pqBs, addresses := some adBs,
      serialized := canonVer :: (letProto ++ mac8) }
  have htry_eq : bug13SignalMessageTryFrom (verByte :: (letProto ++ mac8)) = .ok sm :=
    bug13Canonical_tryFrom_ok hvLo hvHi hc hp hrk128 hct128 hpq128 had128 hpkDes hmac8
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_align
  dsimp only [bug13SignalMessageTryFromSpec]
  rw [htry_eq]
  sym_open_inv as ⟨hx8, hx0, hx1, hbsMax, hsretAlign, hsret120, hsliceBnd, hpaAvail, hsaAvail⟩
  have hsb_peek : StackBelow rb0.sp (smTryFromStackNeed m) ⊢
      ⌜smTryFromStackNeed m ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp (smTryFromStackNeed m) := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  sep_rw [hsb_peek]
  sym_open_inv as ⟨hsp0_ge⟩
  have hcode := env.hcode
  have hst := smTryFromStackNeed_bounds m
  have hcst8 := ro_cst8_offa8_pts env.hroA8
  have hproto_len : letProto.length = 12 + rkBs.length + ctBs.length + pqBs.length + adBs.length := by
    simp [letProto]; omega
  have hbs_len : (verByte :: (letProto ++ mac8)).length = 1 + letProto.length + 8 := by
    simp [hmac8]; omega
  have hbs25 : 25 ≤ (verByte :: (letProto ++ mac8)).length := by omega
  have hven1A0 := env.hno_ven 0x1a0
  have hven1E0 := env.hno_ven 0x1e0
  have hven208 := env.hno_ven 0x208
  have hven230 := env.hno_ven 0x230
  have hven250 := env.hno_ven 0x250
  have hven278 := env.hno_ven 0x278
  -- Allocate the `0x250 = 592`-byte stack frame, step the prologue (`0x00..0x24`), then split locals.
  let fb := rb0.sp - 0x250#64
  have h592_le : 592 ≤ rb0.sp.toNat := by omega
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  sym_stack_alloc 592
  have hframe_top : ptsToUninit fb 592 =
      (ptsToUninit fb 0x1e0 ∗
       ptsToUninit (rb0.sp - 0x70#64) 8 ∗ ptsToUninit (rb0.sp - 0x70#64 + 8#64) 8 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 0x10#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64 + 0x20#64) 16 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 0x30#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64 + 0x40#64) 16 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 0x50#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64 + 0x60#64) 16) := by
    rw [show (592 : Nat) = 0x1e0 + (8 + (8 + (16 + (16 + (16 + (16 + (16 + 16))))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    have hsp70 : fb + 0x1e0#64 = rb0.sp - 0x70#64 := by dsimp [fb]; bv_omega
    simp only [← hsp70, BitVec.add_assoc, BitVec.reduceAdd]
  have hframe_lo : ptsToUninit fb 0x1e0 =
      (ptsToUninit fb 0x40 ∗ ptsToUninit (fb + 0x40#64) 0x70 ∗
       ptsToUninit (fb + 0xb0#64) 0x18 ∗ ptsToUninit (fb + 0xc8#64) 0x18 ∗
       ptsToUninit (fb + 0xe0#64) 0x20 ∗ ptsToUninit (fb + 0x100#64) 0x18 ∗
       ptsToUninit (fb + 0x118#64) 16 ∗
       ptsToUninit (fb + 0x128#64) 8 ∗ ptsToUninit (fb + 0x130#64) 8 ∗ ptsToUninit (fb + 0x138#64) 8 ∗
       ptsToUninit (fb + 0x140#64) 8 ∗ ptsToUninit (fb + 0x148#64) 8 ∗ ptsToUninit (fb + 0x150#64) 8 ∗
       ptsToUninit (fb + 0x158#64) 8 ∗ ptsToUninit (fb + 0x160#64) 8 ∗ ptsToUninit (fb + 0x168#64) 8 ∗
       ptsToUninit (fb + 0x170#64) 8 ∗ ptsToUninit (fb + 0x178#64) 8 ∗ ptsToUninit (fb + 0x180#64) 8 ∗
       ptsToUninit (fb + 0x188#64) 4 ∗ ptsToUninit (fb + 0x18c#64) 4 ∗
       ptsToUninit (fb + 0x190#64) 4 ∗ ptsToUninit (fb + 0x194#64) 4 ∗
       ptsToUninit (fb + 0x198#64) 8 ∗ ptsToUninit (fb + 0x1a0#64) 0x40) := by
    rw [show (0x1e0 : Nat) = 0x40 + (0x70 + (0x18 + (0x18 + (0x20 + (0x18 + (16 +
          (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 +
          (4 + (4 + (4 + (4 + (8 + 0x40))))))))))))))))))))))) by decide]
    repeat (rw [ptsToUninit_add (by omega)]; try simp only [BitVec.add_assoc])
    rfl
  change Reaches onExit _ _ _
  rw [show rb0.sp - 592#64 = fb from rfl, hframe_top]
  -- Peel `verByte` and `mac8` off `ptsTo slicePtr dqSlice (verByte :: (letProto ++ mac8))`.
  rw [peel_byte (by simp [hmac8]; omega), peel_prefix (xs := letProto) (rest := mac8) (by simp [hmac8]; omega)]
  -- Also define the 6 exact suffixes of `letProto` for peeling one field at a time!
  let v1 := BitVec.ofNat 8 rkBs.length :: rkBs
  let v2 := [cByte]
  let v3 := [pByte]
  let v4 := BitVec.ofNat 8 ctBs.length :: ctBs
  let v5 := BitVec.ofNat 8 pqBs.length :: pqBs
  let v6 := BitVec.ofNat 8 adBs.length :: adBs
  let rem1 := v1 ++ [0x10#8] ++ v2 ++ [0x18#8] ++ v3 ++ [0x22#8] ++ v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem2 := [0x10#8] ++ v2 ++ [0x18#8] ++ v3 ++ [0x22#8] ++ v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem3 := v2 ++ [0x18#8] ++ v3 ++ [0x22#8] ++ v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem4 := [0x18#8] ++ v3 ++ [0x22#8] ++ v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem5 := v3 ++ [0x22#8] ++ v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem6 := [0x22#8] ++ v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem7 := v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem8 := [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem9 := v5 ++ [0x32#8] ++ v6
  let rem10 := [0x32#8] ++ v6
  let rem11 := v6
  have hproto_rem : letProto = 0x0a#8 :: rem1 := by
    simp only [letProto, rem1, v1, v2, v3, v4, v5, v6, List.append_assoc, List.cons_append, List.nil_append]
  have hrem1_eq : rem1 = v1 ++ rem2 := by simp only [rem1, rem2, List.append_assoc]
  have hrem2_eq : rem2 = 0x10#8 :: rem3 := by simp only [rem2, rem3, List.append_assoc, List.cons_append, List.nil_append]
  have hrem3_eq : rem3 = v2 ++ rem4 := by simp only [rem3, rem4, List.append_assoc]
  have hrem4_eq : rem4 = 0x18#8 :: rem5 := by simp only [rem4, rem5, List.append_assoc, List.cons_append, List.nil_append]
  have hrem5_eq : rem5 = v3 ++ rem6 := by simp only [rem5, rem6, List.append_assoc]
  have hrem6_eq : rem6 = 0x22#8 :: rem7 := by simp only [rem6, rem7, List.append_assoc, List.cons_append, List.nil_append]
  have hrem7_eq : rem7 = v4 ++ rem8 := by simp only [rem7, rem8, List.append_assoc]
  have hrem8_eq : rem8 = 0x2a#8 :: rem9 := by simp only [rem8, rem9, List.append_assoc, List.cons_append, List.nil_append]
  have hrem9_eq : rem9 = v5 ++ rem10 := by simp only [rem9, rem10, List.append_assoc]
  have hrem10_eq : rem10 = 0x32#8 :: rem11 := by simp only [rem10, rem11, List.cons_append, List.nil_append]
  obtain ⟨hbudP, hbudS⟩ := bug13_phys_slots_budget (bsLen := (verByte :: (letProto ++ mac8)).length)
    (k1 := rem1.length) (k2 := rem7.length) (k3 := rem9.length) (k4 := rem11.length)
    (rkLen := rkBs.length) (ctLen := ctBs.length) (adLen := adBs.length)
    hbs25
    (by simp [rem1, v1, v2, v3, v4, v5, v6, hbs_len, hproto_len]; omega)
    (by simp [rem7, v4, v5, v6, hbs_len, hproto_len]; omega)
    (by simp [rem9, v5, v6, hbs_len, hproto_len]; omega)
    (by simp [rem11, v6, hbs_len, hproto_len]; omega)
    (by omega) (by omega) (by omega)
  have hmal72P : mallocPhysCost 72 ≤ bytesMergeStepPhys (Nat.max 72 (2 * rem1.length)) :=
    (mallocPhysCost_le_stepPhys (show 72 ≤ 72 from Nat.le_refl _)).trans
      (bytesMergeStepPhys_mono (Nat.le_max_left 72 _))
  have hmal72S : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  -- Step prologue (`0x000..0x024`), normalize `rb0.sp - 0x70` -> `fb + 0x1e0`, split locals, then check bounds!
  sym_steps to 0x28
  rw [hx0, hx1, hx8, show rb0.sp - 0x70#64 = fb + 0x1e0#64 by dsimp [fb]; bv_omega,
      show (fb + 0x1e0#64) - 0x1e0#64 = fb by bv_omega, hframe_lo]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps
  sym_branch hgt8
  · -- `bs.length > 8` taken!
    sym_steps
    sym_branch hverLo
    · -- `verByte ≥ 0x30` taken!
      sym_steps
      sym_branch hverHi
      · -- `verByte ≤ 0x4f` taken!
        sym_steps
        sym_branch hbody0
        · exfalso
          have hne9 : BitVec.ofNat 64 (letProto.length + mac8.length + 1) ≠ 9#64 := by
            rw [hmac8]; bv_omega
          exact hne9 (beq_iff_eq.mp hbody0)
        · -- Load `d8 = 1#64` from `mutCst8Offa8Atom` (`0x0b4..0x0c4`), drop RO atom, and enter decode loop!
          apply AtomSep.Reaches.with_ctx_ptsTo_discarded hcst8
          sym_steps to 0xc4
          apply AtomSep.Reaches.drop_discarded_after_regs
          have hcur1_sp : ptsTo (fb + 0x118#64) .full
              (leBytes64 (slicePtr + 1#64) ++ leBytes64 (BitVec.ofNat 64 (letProto.length + mac8.length + 1) - 9#64)) =
              (ptsToU64 (fb + 0x118#64) .full (slicePtr + 1#64) ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 letProto.length)) := by
            rw [ptsToU64_pair_split, show BitVec.ofNat 64 (letProto.length + mac8.length + 1) - 9#64 =
                BitVec.ofNat 64 letProto.length by rw [hmac8]; bv_omega]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [Entails.of_eq hcur1_sp]
          -- Peel field 1 tag `0x0a` (without rewriting `letProto` globally)!
          have hpeel0 : ptsTo (slicePtr + 1#64) dqSlice letProto =
              (ptsToU8 (slicePtr + 1#64) dqSlice 0x0a#8 ∗
               ptsTo (slicePtr + 1#64 + 1#64) dqSlice rem1) := by
            rw [hproto_rem, peel_byte (by simp [rem1, v1, v2, v3, v4, v5, v6]; omega)]
          sep_rw [Entails.of_eq hpeel0]
          -- Join `fb + 0x128` + `fb + 0x130` for `stp xzr, x23, [fb + 0x128]`!
          have h128_16 : (ptsToU64 (fb + 0x128#64) .full 0xffffffffffffffff#64 ∗
              ptsToUninit (fb + 0x130#64) 8) ⊢
              |==> ptsToUninit (fb + 0x128#64) 16 := by
            refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (fb + 0x128#64) _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            simp only [AtomSep.Pure.leBytes64_length]
            rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
          sym_steps to 0x1f8
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (fb + 0x128#64) .full 0xffffffffffffffff#64 ∗
                ptsToUninit (fb + 0x130#64) 8) ∗ _)
              (Entails.trans (sepConj_mono_left _ h128_16) (bupd_frame_r _ _))) ?_
          sym_steps
          -- Field 1 (`ratchetKey`, `0x0a`): `bl bytes::merge` at `0x208`!
          sep_rw [optVec_empty_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega)]
          have hptr2 : slicePtr + 1#64 + 1#64 = slicePtr + 2#64 := by bv_omega
          rw [hptr2,
              show fb + 496#64 - 216#64 = fb + 0x118#64 by bv_omega,
              show fb + 496#64 - 200#64 = fb + 0x128#64 by bv_omega,
              show fb + 496#64 - 88#64 = fb + 0x198#64 by bv_omega,
              show BitVec.ofNat 64 (letProto.length + mac8.length + 1) - 9#64 - 1#64 =
                BitVec.ofNat 64 rem1.length by rw [hproto_rem, hmac8]; simp; bv_omega]
          set p2 := slicePtr + 2#64
          have hcur1 :
              (ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
               ptsToU64 (fb + 0x118#64) .full p2 ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem1.length)) ⊢
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64) p2 rem1 := by
            unfold ProstBufCursorOwn
            exact pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by dsimp [fb]; bv_omega,
              by rw [hbs_len, hproto_rem] at hsliceBnd; simp at hsliceBnd; dsimp [p2]; bv_omega⟩ (by sep_perm)
          sep_rw [hcur1]
          have hrem1_lt62 : rem1.length < 2 ^ 62 := by
            simp [rem1, v1, v2, v3, v4, v5, v6]; omega
          have hrem3_lt62 : rem3.length < 2 ^ 62 := by
            simp [rem3, v2, v3, v4, v5, v6]; omega
          have hrem5_lt62 : rem5.length < 2 ^ 62 := by
            simp [rem5, v3, v4, v5, v6]; omega
          have hrem7_lt62 : rem7.length < 2 ^ 62 := by
            simp [rem7, v4, v5, v6]; omega
          have hrem9_lt62 : rem9.length < 2 ^ 62 := by
            simp [rem9, v5, v6]; omega
          have hrem11_lt62 : rem11.length < 2 ^ 62 := by
            simp [rem11, v6]; omega
          have hrem1_mreq : Nat.max 72 (2 * rem1.length) ≤ MAX_MALLOC_REQ :=
            Nat.max_le.mpr ⟨by unfold MAX_MALLOC_REQ; omega, by
              simp only [rem1, v1, v2, v3, v4, v5, v6, List.length_append, List.length_cons, List.length_nil]
              unfold MAX_MALLOC_REQ; omega⟩
          have hrem7_mreq : Nat.max 72 (2 * rem7.length) ≤ MAX_MALLOC_REQ :=
            Nat.max_le.mpr ⟨by unfold MAX_MALLOC_REQ; omega, by
              simp only [rem7, v4, v5, v6, List.length_append, List.length_cons, List.length_nil]
              unfold MAX_MALLOC_REQ; omega⟩
          have hrem9_mreq : Nat.max 72 (2 * rem9.length) ≤ MAX_MALLOC_REQ :=
            Nat.max_le.mpr ⟨by unfold MAX_MALLOC_REQ; omega, by
              simp only [rem9, v5, v6, List.length_append, List.length_cons, List.length_nil]
              unfold MAX_MALLOC_REQ; omega⟩
          have hrem11_mreq : Nat.max 72 (2 * rem11.length) ≤ MAX_MALLOC_REQ :=
            Nat.max_le.mpr ⟨by unfold MAX_MALLOC_REQ; omega, by
              simp only [rem11, v6, List.length_cons]
              unfold MAX_MALLOC_REQ; omega⟩
          have hmp72 : mallocPhysCost 72 ≤ bytesMergeStepPhys (Nat.max 72 (2 * rem7.length)) := by
            have h1 := bytesMergeStepPhys_mono (Nat.le_max_left 72 (2 * rem7.length))
            have h2 : mallocPhysCost 72 ≤ bytesMergeStepPhys 72 := by decide
            exact Nat.le_trans h2 h1
          have hms72 : mallocSlotsCost 72 ≤ 72 := by decide
          have hstep1P : 2 * bytesMergeStepPhys (Nat.max 72 (2 * rem1.length)) ≤ physAvail := by omega
          sym_call (env.hbytesMerge .lengthDelimited (fb + 0x128#64) (fb + 0x198#64)
            (fb + 0x118#64) p2 dqSlice [] rem1 physAvail slotsAvail)
          have hsimd := simd9To15_step (simd9To15_refl rb0) hcs
          have hv8 : rb_ret.simd.v8.truncate 64 = 1#64 :=
            simd_v8_trunc64_of_cs hcs (by dsimp only; decide)
          have hmb1 : mergeBytes .lengthDelimited rem1 = some (rkBs, rem2) := by
            rw [hrem1_eq]; exact mergeBytes_lt128 hrk128
          rw [hmb1]; dsimp only
          sym_open_inv as ⟨pa_1, sa_1, hx0_1, hpa_1, hsa_1⟩
          rw [hx0_1]
          have hcur1_out :
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64)
                (p2 + BitVec.ofNat 64 (rem1.length - rem2.length)) rem2 ⊢
              ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
              ptsToU64 (fb + 0x118#64) .full (p2 + BitVec.ofNat 64 v1.length) ∗
              ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem2.length) := by
            unfold ProstBufCursorOwn
            refine pure_sepConj_elim_left fun _ => ?_
            rw [show rem1.length - rem2.length = v1.length by rw [hrem1_eq, List.length_append]; omega]
            sep_perm
          sep_rw [hcur1_out]
          -- Split `rem1 = v1 ++ rem2` and peel `0x10` off `rem2`!
          set p3 := p2 + BitVec.ofNat 64 (v1.length + 1)
          have hp3_eq : p2 + BitVec.ofNat 64 v1.length + 1#64 = p3 := by dsimp [p3]; bv_omega
          have hpeel1 : ptsTo p2 dqSlice rem1 =
              (ptsTo p2 dqSlice v1 ∗
               ptsToU8 (p2 + BitVec.ofNat 64 v1.length) dqSlice 0x10#8 ∗
               ptsTo p3 dqSlice rem3) := by
            rw [hrem1_eq, peel_prefix (xs := v1) (rest := rem2) (by simp [v1, rem2, v2, v3, v4, v5, v6]; omega),
                hrem2_eq, peel_byte (p := p2 + BitVec.ofNat 64 v1.length) (by simp [rem3, v2, v3, v4, v5, v6]; omega),
                hp3_eq]
          sep_rw [Entails.of_eq hpeel1]
          -- Field 2 (`counter`, `0x10`): `stur d8, [fb + 0x188]` + `bl int32::merge` at `0x250`!
          -- Combine `[fb + 0x188]` (4 B `0#32`) + `[fb + 0x18c]` (4 B uninit) into 8 B uninit for `stur d8`!
          have h188_8 : (ptsToU32 (fb + 0x188#64) .full 0#32 ∗ ptsToUninit (fb + 0x18c#64) 4) ⊢
              |==> ptsToUninit (fb + 0x188#64) 8 := by
            refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (fb + 0x188#64) _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            simp only [AtomSep.Pure.leBytes32_length]
            rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
          sym_steps to 0xec
          sym_branch hrem2_z
          · exfalso
            have hne : BitVec.ofNat 64 rem2.length ≠ 0#64 := by rw [hrem2_eq]; simp; bv_omega
            exact hne (beq_iff_eq.mp hrem2_z)
          sym_steps to 0x244
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ (ptsToU32 (fb + 0x188#64) .full 0#32 ∗
                ptsToUninit (fb + 0x18c#64) 4) ∗ _)
              (Entails.trans (sepConj_mono_left _ h188_8) (bupd_frame_r _ _))) ?_
          sym_steps
          have hd8_split : ptsToU64 (fb + 0x188#64) .full (rb_ret.simd.v8.truncate 64) =
              (ptsToU32 (fb + 0x188#64) .full 1#32 ∗ ptsToU32 (fb + 0x18c#64) .full 0#32) := by
            rw [hv8]; unfold ptsToU64
            rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl]
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU32_pair_split (fb + 0x188#64) 1#32 0#32
          sep_rw [Entails.of_eq hd8_split]
          have hcur2 :
              (ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
               ptsToU64 (fb + 0x118#64) .full p3 ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem2.length - 1#64)) ⊢
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64) p3 rem3 := by
            unfold ProstBufCursorOwn
            rw [show BitVec.ofNat 64 rem2.length - 1#64 = BitVec.ofNat 64 rem3.length by
                  rw [hrem2_eq]; simp; bv_omega]
            exact pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by dsimp [fb]; bv_omega,
              by rw [hbs_len, hproto_rem, hrem1_eq, hrem2_eq] at hsliceBnd
                 simp at hsliceBnd; dsimp [p3, p2]; bv_omega⟩ (by sep_perm)
          sep_rw [hcur2]
          sym_call (env.hint32Merge .varint (fb + 0x18c#64) (fb + 0x198#64) (fb + 0x118#64)
            p3 dqSlice 0#32 rem3 pa_1 sa_1)
          have hsimd := simd9To15_step hsimd hcs
          have hv8 : rb_ret.simd.v8.truncate 64 = 1#64 := simd_v8_trunc64_step hv8 hcs
          have hmv2 : LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField .varint rem3 =
              some (cByte.zeroExtend 64, rem4) := by
            rw [hrem3_eq]; exact mergeVarintField_lt128 hc
          rw [hmv2]; dsimp only
          sym_open_inv as ⟨hx0_2⟩
          rw [hx0_2, show (cByte.zeroExtend 64).truncate 32 = cByte.zeroExtend 32 by bv_omega]
          have hcur2_out :
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64)
                (p3 + BitVec.ofNat 64 (rem3.length - rem4.length)) rem4 ⊢
              ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
              ptsToU64 (fb + 0x118#64) .full (p3 + BitVec.ofNat 64 v2.length) ∗
              ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem4.length) := by
            unfold ProstBufCursorOwn
            refine pure_sepConj_elim_left fun _ => ?_
            rw [show rem3.length - rem4.length = v2.length by rw [hrem3_eq, List.length_append]; omega]
            sep_perm
          sep_rw [hcur2_out]
          -- Split `rem3 = v2 ++ rem4` and peel `0x18` off `rem4`!
          set p5 := p3 + BitVec.ofNat 64 (v2.length + 1)
          have hp5_eq : p3 + BitVec.ofNat 64 v2.length + 1#64 = p5 := by dsimp [p5]; bv_omega
          have hpeel2 : ptsTo p3 dqSlice rem3 =
              (ptsTo p3 dqSlice v2 ∗
               ptsToU8 (p3 + BitVec.ofNat 64 v2.length) dqSlice 0x18#8 ∗
               ptsTo p5 dqSlice rem5) := by
            rw [hrem3_eq, peel_prefix (xs := v2) (rest := rem4) (by simp [v2, rem4, v3, v4, v5, v6]; omega),
                hrem4_eq, peel_byte (p := p3 + BitVec.ofNat 64 v2.length) (by simp [rem5, v3, v4, v5, v6]; omega),
                hp5_eq]
          sep_rw [Entails.of_eq hpeel2]
          -- Field 3 (`previousCounter`, `0x18`): `stur d8, [fb + 0x190]` + `bl int32::merge` at `0x1a0`!
          have h190_8 : (ptsToU32 (fb + 0x190#64) .full 0#32 ∗ ptsToUninit (fb + 0x194#64) 4) ⊢
              |==> ptsToUninit (fb + 0x190#64) 8 := by
            refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (fb + 0x190#64) _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            simp only [AtomSep.Pure.leBytes32_length]
            rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
          sym_steps to 0xec
          sym_branch hrem4_z
          · exfalso
            have hne : BitVec.ofNat 64 rem4.length ≠ 0#64 := by rw [hrem4_eq]; simp; bv_omega
            exact hne (beq_iff_eq.mp hrem4_z)
          sym_steps to 0x194
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ (ptsToU32 (fb + 0x190#64) .full 0#32 ∗
                ptsToUninit (fb + 0x194#64) 4) ∗ _)
              (Entails.trans (sepConj_mono_left _ h190_8) (bupd_frame_r _ _))) ?_
          sym_steps
          have hd8_split3 : ptsToU64 (fb + 0x190#64) .full (rb_ret.simd.v8.truncate 64) =
              (ptsToU32 (fb + 0x190#64) .full 1#32 ∗ ptsToU32 (fb + 0x194#64) .full 0#32) := by
            rw [hv8]; unfold ptsToU64
            rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl]
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU32_pair_split (fb + 0x190#64) 1#32 0#32
          sep_rw [Entails.of_eq hd8_split3]
          have hcur3 :
              (ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
               ptsToU64 (fb + 0x118#64) .full p5 ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem4.length - 1#64)) ⊢
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64) p5 rem5 := by
            unfold ProstBufCursorOwn
            rw [show BitVec.ofNat 64 rem4.length - 1#64 = BitVec.ofNat 64 rem5.length by
                  rw [hrem4_eq]; simp; bv_omega]
            exact pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by dsimp [fb]; bv_omega,
              by rw [hbs_len, hproto_rem, hrem1_eq, hrem2_eq, hrem3_eq, hrem4_eq] at hsliceBnd
                 simp at hsliceBnd; dsimp [p5, p3, p2]; bv_omega⟩ (by sep_perm)
          sep_rw [hcur3]
          sym_call (env.hint32Merge .varint (fb + 0x194#64) (fb + 0x198#64) (fb + 0x118#64)
            p5 dqSlice 0#32 rem5 pa_1 sa_1)
          have hsimd := simd9To15_step hsimd hcs
          have hmv3 : LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField .varint rem5 =
              some (pByte.zeroExtend 64, rem6) := by
            rw [hrem5_eq]; exact mergeVarintField_lt128 hp
          rw [hmv3]; dsimp only
          sym_open_inv as ⟨hx0_3⟩
          rw [hx0_3, show (pByte.zeroExtend 64).truncate 32 = pByte.zeroExtend 32 by bv_omega]
          have hcur3_out :
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64)
                (p5 + BitVec.ofNat 64 (rem5.length - rem6.length)) rem6 ⊢
              ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
              ptsToU64 (fb + 0x118#64) .full (p5 + BitVec.ofNat 64 v3.length) ∗
              ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem6.length) := by
            unfold ProstBufCursorOwn
            refine pure_sepConj_elim_left fun _ => ?_
            rw [show rem5.length - rem6.length = v3.length by rw [hrem5_eq, List.length_append]; omega]
            sep_perm
          sep_rw [hcur3_out]
          -- Split `rem5 = v3 ++ rem6` and peel `0x22` off `rem6`!
          set p7 := p5 + BitVec.ofNat 64 (v3.length + 1)
          have hp7_eq : p5 + BitVec.ofNat 64 v3.length + 1#64 = p7 := by dsimp [p7]; bv_omega
          have hpeel3 : ptsTo p5 dqSlice rem5 =
              (ptsTo p5 dqSlice v3 ∗
               ptsToU8 (p5 + BitVec.ofNat 64 v3.length) dqSlice 0x22#8 ∗
               ptsTo p7 dqSlice rem7) := by
            rw [hrem5_eq, peel_prefix (xs := v3) (rest := rem6) (by simp [v3, rem6, v4, v5, v6]; omega),
                hrem6_eq, peel_byte (p := p5 + BitVec.ofNat 64 v3.length) (by simp [rem7, v4, v5, v6]; omega),
                hp7_eq]
          sep_rw [Entails.of_eq hpeel3]
          -- Field 4 (`ciphertext`, `0x22`): `bl bytes::merge` at `0x230`!
          have h140_16 : (ptsToU64 (fb + 0x140#64) .full 0xffffffffffffffff#64 ∗
              ptsToUninit (fb + 0x148#64) 8) ⊢
              |==> ptsToUninit (fb + 0x140#64) 16 := by
            refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (fb + 0x140#64) _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            simp only [AtomSep.Pure.leBytes64_length]
            rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
          sym_steps to 0xec
          sym_branch hrem6_z
          · exfalso
            have hne : BitVec.ofNat 64 rem6.length ≠ 0#64 := by rw [hrem6_eq]; simp; bv_omega
            exact hne (beq_iff_eq.mp hrem6_z)
          sym_steps to 0x220
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (fb + 0x140#64) .full 0xffffffffffffffff#64 ∗
                ptsToUninit (fb + 0x148#64) 8) ∗ _)
              (Entails.trans (sepConj_mono_left _ h140_16) (bupd_frame_r _ _))) ?_
          sym_steps
          sep_rw [optVec_empty_pack m.Block (fb + 0x140#64) (by dsimp [fb]; bv_omega)]
          have hcur4 :
              (ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
               ptsToU64 (fb + 0x118#64) .full p7 ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem6.length - 1#64)) ⊢
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64) p7 rem7 := by
            unfold ProstBufCursorOwn
            rw [show BitVec.ofNat 64 rem6.length - 1#64 = BitVec.ofNat 64 rem7.length by
                  rw [hrem6_eq]; simp; bv_omega]
            exact pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by dsimp [fb]; bv_omega,
              by rw [hbs_len, hproto_rem, hrem1_eq, hrem2_eq, hrem3_eq, hrem4_eq, hrem5_eq, hrem6_eq] at hsliceBnd
                 simp at hsliceBnd; dsimp [p7, p5, p3, p2]; bv_omega⟩ (by sep_perm)
          sep_rw [hcur4]
          sym_call (env.hbytesMerge .lengthDelimited (fb + 0x140#64) (fb + 0x198#64)
            (fb + 0x118#64) p7 dqSlice [] rem7 pa_1 sa_1)
          have hsimd := simd9To15_step hsimd hcs
          have hmb4 : mergeBytes .lengthDelimited rem7 = some (ctBs, rem8) := by
            rw [hrem7_eq]; exact mergeBytes_lt128 hct128
          rw [hmb4]; dsimp only
          sym_open_inv as ⟨pa_2, sa_2, hx0_4, hpa_2, hsa_2⟩
          rw [hx0_4]
          have hcur4_out :
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64)
                (p7 + BitVec.ofNat 64 (rem7.length - rem8.length)) rem8 ⊢
              ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
              ptsToU64 (fb + 0x118#64) .full (p7 + BitVec.ofNat 64 v4.length) ∗
              ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem8.length) := by
            unfold ProstBufCursorOwn
            refine pure_sepConj_elim_left fun _ => ?_
            rw [show rem7.length - rem8.length = v4.length by rw [hrem7_eq, List.length_append]; omega]
            sep_perm
          sep_rw [hcur4_out]
          -- Split `rem7 = v4 ++ rem8` and peel `0x2a` off `rem8`!
          set p9 := p7 + BitVec.ofNat 64 (v4.length + 1)
          have hp9_eq : p7 + BitVec.ofNat 64 v4.length + 1#64 = p9 := by dsimp [p9]; bv_omega
          have hpeel4 : ptsTo p7 dqSlice rem7 =
              (ptsTo p7 dqSlice v4 ∗
               ptsToU8 (p7 + BitVec.ofNat 64 v4.length) dqSlice 0x2a#8 ∗
               ptsTo p9 dqSlice rem9) := by
            rw [hrem7_eq, peel_prefix (xs := v4) (rest := rem8) (by simp [v4, rem8, v5, v6]; omega),
                hrem8_eq, peel_byte (p := p7 + BitVec.ofNat 64 v4.length) (by simp [rem9, v5, v6]; omega),
                hp9_eq]
          sep_rw [Entails.of_eq hpeel4]
          -- Field 5 (`pqRatchet`, `0x2a`): `bl bytes::merge` at `0x278`!
          have h158_16 : (ptsToU64 (fb + 0x158#64) .full 0xffffffffffffffff#64 ∗
              ptsToUninit (fb + 0x160#64) 8) ⊢
              |==> ptsToUninit (fb + 0x158#64) 16 := by
            refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (fb + 0x158#64) _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            simp only [AtomSep.Pure.leBytes64_length]
            rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
          sym_steps to 0xec
          sym_branch hrem8_z
          · exfalso
            have hne : BitVec.ofNat 64 rem8.length ≠ 0#64 := by rw [hrem8_eq]; simp; bv_omega
            exact hne (beq_iff_eq.mp hrem8_z)
          sym_steps to 0x268
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (fb + 0x158#64) .full 0xffffffffffffffff#64 ∗
                ptsToUninit (fb + 0x160#64) 8) ∗ _)
              (Entails.trans (sepConj_mono_left _ h158_16) (bupd_frame_r _ _))) ?_
          sym_steps
          sep_rw [optVec_empty_pack m.Block (fb + 0x158#64) (by dsimp [fb]; bv_omega)]
          have hcur5 :
              (ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
               ptsToU64 (fb + 0x118#64) .full p9 ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem8.length - 1#64)) ⊢
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64) p9 rem9 := by
            unfold ProstBufCursorOwn
            rw [show BitVec.ofNat 64 rem8.length - 1#64 = BitVec.ofNat 64 rem9.length by
                  rw [hrem8_eq]; simp; bv_omega]
            exact pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by dsimp [fb]; bv_omega,
              by rw [hbs_len, hproto_rem, hrem1_eq, hrem2_eq, hrem3_eq, hrem4_eq, hrem5_eq, hrem6_eq, hrem7_eq, hrem8_eq] at hsliceBnd
                 simp at hsliceBnd; dsimp [p9, p7, p5, p3, p2]; bv_omega⟩ (by sep_perm)
          sep_rw [hcur5]
          sym_call (env.hbytesMerge .lengthDelimited (fb + 0x158#64) (fb + 0x198#64)
            (fb + 0x118#64) p9 dqSlice [] rem9 pa_2 sa_2)
          have hsimd := simd9To15_step hsimd hcs
          have hmb5 : mergeBytes .lengthDelimited rem9 = some (pqBs, rem10) := by
            rw [hrem9_eq]; exact mergeBytes_lt128 hpq128
          rw [hmb5]; dsimp only
          sym_open_inv as ⟨pa_3, sa_3, hx0_5, hpa_3, hsa_3⟩
          rw [hx0_5]
          have hcur5_out :
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64)
                (p9 + BitVec.ofNat 64 (rem9.length - rem10.length)) rem10 ⊢
              ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
              ptsToU64 (fb + 0x118#64) .full (p9 + BitVec.ofNat 64 v5.length) ∗
              ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem10.length) := by
            unfold ProstBufCursorOwn
            refine pure_sepConj_elim_left fun _ => ?_
            rw [show rem9.length - rem10.length = v5.length by rw [hrem9_eq, List.length_append]; omega]
            sep_perm
          sep_rw [hcur5_out]
          -- Split `rem9 = v5 ++ rem10` and peel `0x32` off `rem10`!
          set p11 := p9 + BitVec.ofNat 64 (v5.length + 1)
          have hp11_eq : p9 + BitVec.ofNat 64 v5.length + 1#64 = p11 := by dsimp [p11]; bv_omega
          have hpeel5 : ptsTo p9 dqSlice rem9 =
              (ptsTo p9 dqSlice v5 ∗
               ptsToU8 (p9 + BitVec.ofNat 64 v5.length) dqSlice 0x32#8 ∗
               ptsTo p11 dqSlice rem11) := by
            rw [hrem9_eq, peel_prefix (xs := v5) (rest := rem10) (by simp [v5, rem10, v6]; omega),
                hrem10_eq, peel_byte (p := p9 + BitVec.ofNat 64 v5.length) (by simp [rem11, v6]; omega),
                hp11_eq]
          sep_rw [Entails.of_eq hpeel5]
          -- Field 6 (`addresses`, `0x32`): `bl bytes::merge` at `0x1e0`!
          have h170_16 : (ptsToU64 (fb + 0x170#64) .full 0xffffffffffffffff#64 ∗
              ptsToUninit (fb + 0x178#64) 8) ⊢
              |==> ptsToUninit (fb + 0x170#64) 16 := by
            refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (fb + 0x170#64) _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            simp only [AtomSep.Pure.leBytes64_length]
            rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
          sym_steps to 0xec
          sym_branch hrem10_z
          · exfalso
            have hne : BitVec.ofNat 64 rem10.length ≠ 0#64 := by rw [hrem10_eq]; simp; bv_omega
            exact hne (beq_iff_eq.mp hrem10_z)
          sym_steps to 0x1d0
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (fb + 0x170#64) .full 0xffffffffffffffff#64 ∗
                ptsToUninit (fb + 0x178#64) 8) ∗ _)
              (Entails.trans (sepConj_mono_left _ h170_16) (bupd_frame_r _ _))) ?_
          sym_steps
          sep_rw [optVec_empty_pack m.Block (fb + 0x170#64) (by dsimp [fb]; bv_omega)]
          have hcur6 :
              (ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
               ptsToU64 (fb + 0x118#64) .full p11 ∗
               ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem10.length - 1#64)) ⊢
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64) p11 rem11 := by
            unfold ProstBufCursorOwn
            rw [show BitVec.ofNat 64 rem10.length - 1#64 = BitVec.ofNat 64 rem11.length by
                  rw [hrem10_eq]; simp; bv_omega]
            exact pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by dsimp [fb]; bv_omega,
              by rw [hbs_len, hproto_rem, hrem1_eq, hrem2_eq, hrem3_eq, hrem4_eq, hrem5_eq, hrem6_eq, hrem7_eq, hrem8_eq, hrem9_eq, hrem10_eq] at hsliceBnd
                 simp at hsliceBnd; dsimp [p11, p9, p7, p5, p3, p2]; bv_omega⟩ (by sep_perm)
          sep_rw [hcur6]
          sym_call (env.hbytesMerge .lengthDelimited (fb + 0x170#64) (fb + 0x198#64)
            (fb + 0x118#64) p11 dqSlice [] rem11 pa_3 sa_3)
          have hsimd := simd9To15_step hsimd hcs
          have hmb6 : mergeBytes .lengthDelimited rem11 = some (adBs, []) := by
            have h := mergeBytes_lt128 (xs := adBs) (rest := []) had128
            simpa only [rem11, v6, List.append_nil] using h
          rw [hmb6]; dsimp only
          sym_open_inv as ⟨pa_4, sa_4, hx0_6, hpa_4, hsa_4⟩
          rw [hx0_6]
          -- Unpack cursor (remaining length `= 0`), step `0x1e4 -> 0x0e0..0x0ec -> 0x298..0x29c -> 0x3b8`!
          have hcur6_out :
              ProstBufCursorOwn (fb + 0x198#64) (fb + 0x118#64)
                (p11 + BitVec.ofNat 64 (rem11.length - ([] : List (BitVec 8)).length)) [] ⊢
              ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
              ptsToU64 (fb + 0x118#64) .full (p11 + BitVec.ofNat 64 rem11.length) ∗
              ptsToU64 (fb + 0x120#64) .full 0#64 := by
            unfold ProstBufCursorOwn
            refine pure_sepConj_elim_left fun _ => ?_
            simp only [List.length_nil, Nat.sub_zero]
            sep_perm
          sep_rw [hcur6_out]
          sym_steps to 0x3b8
          -- Forget `[fb + 0x118..0x128]` cursor & `[fb + 0x198]` `bufPtrPtr`, and rejoin `ptsTo slicePtr dqSlice bs`!
          refine reaches_forget_ptsTo (fb + 0x118#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo (fb + 0x120#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo (fb + 0x198#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
          have h118_16 : (ptsToUninit (fb + 0x118#64) 8 ∗ ptsToUninit (fb + 0x120#64) 8) =
              ptsToUninit (fb + 0x118#64) 0x10 := by
            rw [show (0x10 : Nat) = 8 + 8 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
          -- Rejoin all 14 slices of `verByte :: (letProto ++ mac8)`!
          have hrejoin_slice :
              (ptsToU8 slicePtr dqSlice verByte ∗
               ptsToU8 (slicePtr + 1#64) dqSlice 0x0a#8 ∗
               ptsTo p2 dqSlice v1 ∗
               ptsToU8 (p2 + BitVec.ofNat 64 v1.length) dqSlice 0x10#8 ∗
               ptsTo p3 dqSlice v2 ∗
               ptsToU8 (p3 + BitVec.ofNat 64 v2.length) dqSlice 0x18#8 ∗
               ptsTo p5 dqSlice v3 ∗
               ptsToU8 (p5 + BitVec.ofNat 64 v3.length) dqSlice 0x22#8 ∗
               ptsTo p7 dqSlice v4 ∗
               ptsToU8 (p7 + BitVec.ofNat 64 v4.length) dqSlice 0x2a#8 ∗
               ptsTo p9 dqSlice v5 ∗
               ptsToU8 (p9 + BitVec.ofNat 64 v5.length) dqSlice 0x32#8 ∗
               ptsTo p11 dqSlice rem11 ∗
               ptsTo (slicePtr + (1#64 + BitVec.ofNat 64 letProto.length)) dqSlice mac8) ⊢
              ptsTo slicePtr dqSlice (verByte :: (letProto ++ mac8)) := by
            have hv := (peel_byte (p := slicePtr) (dq := dqSlice) (b := verByte) (rest := letProto ++ mac8)
              (by simp [hmac8]; omega)).symm
            have hm := (peel_prefix (p := slicePtr + 1#64) (dq := dqSlice) (xs := letProto) (rest := mac8)
              (by simp [hmac8]; omega)).symm
            rw [BitVec.add_assoc] at hm
            rw [← hv, ← hm, hpeel0, hptr2]
            change _ ⊢ ptsToU8 slicePtr dqSlice verByte ∗
              ((ptsToU8 (slicePtr + 1#64) dqSlice 0x0a#8 ∗ ptsTo p2 dqSlice rem1) ∗
               ptsTo (slicePtr + (1#64 + BitVec.ofNat 64 letProto.length)) dqSlice mac8)
            rw [hpeel1, hpeel2, hpeel3, hpeel4, hpeel5]
            sep_perm
          -- Hand off to `stage2_canonicalize_and_deser` at `0x3b8`!
          have hpost_slice : ptsTo slicePtr dqSlice (verByte :: (letProto ++ mac8)) =
              (ptsToU8 slicePtr dqSlice verByte ∗
                (ptsTo (slicePtr + 1#64) dqSlice letProto ∗
                 ptsTo (slicePtr + (1#64 + BitVec.ofNat 64 letProto.length)) dqSlice mac8)) := by
            rw [peel_byte (p := slicePtr) (dq := dqSlice) (b := verByte) (rest := letProto ++ mac8)
                (by simp [hmac8]; omega),
              peel_prefix (p := slicePtr + 1#64) (dq := dqSlice) (xs := letProto) (rest := mac8)
                (by simp [hmac8]; omega),
              BitVec.add_assoc]
          rw [← hpost_slice]
          sym_bind_regs rStage2
          refine Reaches.mono_pre ?_
            (stage2_canonicalize_and_deser m env rb0 rStage2 (smTryFromStackNeed m)
              sretPtr slicePtr dqSlice verByte cByte pByte rkBs ctBs pqBs adBs mac8 pk
              pa_4 sa_4 physAvail slotsAvail
              ⟨hsp0_align, Nat.le_refl _, hsp0_ge⟩ rfl rfl rfl rfl rfl rfl (by exact hsimd) hsret120
              hvLo hvHi hc hp hrkPos hrk128 hctPos hct128 hpqPos hpq128 hadPos had128
              hpkDes hmac8 letProto rfl (by simp [rStage2]) hsliceBnd
              (by have h1 : vecIntoBoxedPhysCost ctBs = reallocPhysCost ctBs.length := by
                    unfold vecIntoBoxedPhysCost; simp [Nat.ne_of_gt hctPos]
                  have h2 : vecIntoBoxedPhysCost adBs = reallocPhysCost adBs.length := by
                    unfold vecIntoBoxedPhysCost; simp [Nat.ne_of_gt hadPos]
                  have h3 : vecIntoBoxedPhysCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)) =
                      reallocPhysCost (verByte :: (letProto ++ mac8)).length := by
                    unfold vecIntoBoxedPhysCost; simp
                  rw [h1, h2, h3]; omega)
              (by have h1 : vecIntoBoxedSlotsCost ctBs = reallocSlotsCost ctBs.length := by
                    unfold vecIntoBoxedSlotsCost; simp [Nat.ne_of_gt hctPos]
                  have h2 : vecIntoBoxedSlotsCost adBs = reallocSlotsCost adBs.length := by
                    unfold vecIntoBoxedSlotsCost; simp [Nat.ne_of_gt hadPos]
                  have h3 : vecIntoBoxedSlotsCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)) =
                      reallocSlotsCost (verByte :: (letProto ++ mac8)).length := by
                    unfold vecIntoBoxedSlotsCost; simp
                  rw [h1, h2, h3]; omega)
              (by have h1 : vecIntoBoxedPhysCost ctBs = reallocPhysCost ctBs.length := by
                    unfold vecIntoBoxedPhysCost; simp [Nat.ne_of_gt hctPos]
                  have h2 : vecIntoBoxedPhysCost adBs = reallocPhysCost adBs.length := by
                    unfold vecIntoBoxedPhysCost; simp [Nat.ne_of_gt hadPos]
                  have h3 : vecIntoBoxedPhysCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)) =
                      reallocPhysCost (verByte :: (letProto ++ mac8)).length := by
                    unfold vecIntoBoxedPhysCost; simp
                  rw [h1, h2, h3]; omega)
              (by have h1 : vecIntoBoxedSlotsCost ctBs = reallocSlotsCost ctBs.length := by
                    unfold vecIntoBoxedSlotsCost; simp [Nat.ne_of_gt hctPos]
                  have h2 : vecIntoBoxedSlotsCost adBs = reallocSlotsCost adBs.length := by
                    unfold vecIntoBoxedSlotsCost; simp [Nat.ne_of_gt hadPos]
                  have h3 : vecIntoBoxedSlotsCost ((((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8)) =
                      reallocSlotsCost (verByte :: (letProto ++ mac8)).length := by
                    unfold vecIntoBoxedSlotsCost; simp
                  rw [h1, h2, h3]; omega))
          sep_rw [Entails.of_eq h118_16, hrejoin_slice]
          sep_perm
      · -- `verByte > 0x4f` impossible!
        exfalso
        simp only [decide_eq_false_iff_not] at hverHi
        bv_omega
    · -- `verByte < 0x30` impossible!
      exfalso
      simp only [decide_eq_false_iff_not] at hverLo
      bv_omega
  · -- `bs.length ≤ 8` impossible!
    exfalso
    simp only [decide_eq_false_iff_not] at hgt8
    rw [hmac8] at hgt8
    bv_omega

end BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom
