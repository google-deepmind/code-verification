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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import

/-!
# `PreKeySignalMessage` Layouts, Specifications, & Pure Codec Bridges (`Protocol.CodecsPksm1`)

Defines the `248`-byte `PreKeySignalMessage` layouts (`OptPreKeyIdAt`, `OptKyberPayloadOwn`,
`PreKeySignalMessageOwn`, `PreKeySignalMessageResultOwn`, `PreKeySignalMessageOptOwn`),
the `rfl`-identical `AbiSpec` contracts (`signalMessageTryFromSpec`, `pksmTryFromSpec`,
`pksmNewSpec`), the infallible pure constructor `pksmBuild` (`pksmBuild_eq_ok_new`), and the
`encodeVarint` / `encoded_len` / `VecU8CapOwn` bridges for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm1

open Arm64
open Carbon (
  SepProp Dfrac Entails AbiSpec emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists
  emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (
  PublicKey IdentityKey SignalMessage SignalProtocolError
  currentVersion versionByte
)
open CryptoGames.LibsignalSessionApi (
  KyberPayload ProtoPreKeySignalMessage PreKeySignalMessage
)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Generated.Protocol (
  rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
  rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn PublicKeyAt IdentityKeyAt
  SignalProtocolErrorOwn SignalProtocolErrorAnyOwn
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_eq_encodeVarint_length
  optU32FieldLen optBytesFieldLen
  WireVecSlot ProtoWirePreKeySignalMessageHdr protoWirePreKeySignalMessageEncodedLen
)

/-! ## 1. Atoms, Symbol Names, & `248`-Byte `PreKeySignalMessage` Layouts -/

abbrev pksmTryFromAtom :=
  rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev pksmNewAtom :=
  rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom

@[expose] def signalMessageTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

@[expose] def pksmTryFromSym : String :=
  "_RNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

@[expose] def pksmNewSym : String :=
  "_RNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3new"

/-- `8`-byte `Option<PreKeyId>` (`rfl`-identical to `Cli.ExtDepsTypes.OptPreKeyIdAt`). -/
@[expose] def OptPreKeyIdAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail4 : List (BitVec 8),
      ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      ptsTo (ptr + 4#64) dq tail4
  | some id =>
    ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsToU32 (ptr + 4#64) dq id

/-- `24`-byte `Option<KyberPayload>` (`rfl`-identical to `Cli.ExtDepsTypes.OptKyberPayloadOwn`). -/
@[expose] def OptKyberPayloadOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option KyberPayload) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 ptr dq 0#64 ∗
      ptsTo (ptr + 8#64) dq tail16
  | some kp =>
    ∃ₛ pad4 : List (BitVec 8),
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      RustBoxSliceOwn block ptr dq kp.ciphertext ∗
      ptsToU32 (ptr + 16#64) dq kp.preKeyId ∗
      ptsTo (ptr + 20#64) dq pad4

/-- `248 = 0xf8`-byte `PreKeySignalMessage` (`rfl`-identical to
`Cli.ExtDepsTypes.PreKeySignalMessageOwn`). -/
@[expose] def PreKeySignalMessageOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) : SepProp :=
  ∃ₛ pad7 : List (BitVec 8),
    ⌜ptr.toNat + 248 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
    SignalMessageOwn block ptr dq pm.message innerAddrs ∗
    OptPreKeyIdAt (ptr + 0x78#64) dq pm.preKeyId ∗
    RustBoxSliceOwn block (ptr + 0x80#64) dq pm.serialized ∗
    OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload ∗
    PublicKeyAt (ptr + 0xa8#64) dq pm.baseKey ∗
    IdentityKeyAt (ptr + 0xc8#64) dq pm.identityKey ∗
    ptsToU32 (ptr + 0xe8#64) dq pm.registrationId ∗
    ptsToU32 (ptr + 0xec#64) dq pm.signedPreKeyId ∗
    ptsToU8 (ptr + 0xf0#64) dq pm.messageVersion ∗
    ptsTo (ptr + 0xf1#64) dq pad7

/-- `248`-byte `Result<PreKeySignalMessage, SignalProtocolError>` (`rfl`-identical to
`Cli.ExtDepsTypes.PreKeySignalMessageResultOwn`). -/
@[expose] def PreKeySignalMessageResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (PreKeySignalMessage × Option (List (BitVec 8)))) : SepProp :=
  match res with
  | .ok (pm, innerAddrs) => PreKeySignalMessageOwn block sretPtr dq pm innerAddrs
  | .error err =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail192

/-- `248`-byte `PreKeySignalMessage::try_from` output (`rfl`-identical to
`Cli.ExtDepsTypes.PreKeySignalMessageOptOwn`). -/
@[expose] def PreKeySignalMessageOptOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option PreKeySignalMessage) : SepProp :=
  match opt with
  | some pm => PreKeySignalMessageOwn block sretPtr .full pm pm.message.addresses
  | none =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail192

/-! ## 2. `rfl`-Identical `AbiSpec`s (`signalMessageTryFromSpec`, `pksmTryFromSpec`, `pksmNewSpec`) -/

/-- `SignalMessage::try_from(slice @ x0/x1, sret @ x8 : 120 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol1.signalMessageTryFromSpec`). -/
@[expose] def signalMessageTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

@[simp] theorem signalMessageTryFromSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageTryFromSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PreKeySignalMessage::try_from(slice @ x0/x1, sret @ x8 : 248 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol1.pksmTryFromSpec`). -/
@[expose] def pksmTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageOptOwn block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

@[simp] theorem pksmTryFromSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (pksmTryFromSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem pksmTryFromSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (pksmTryFromSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Concrete `PreKeySignalMessage::new` model (`protocol.rs:341-379`, infallible `Ok`). -/
@[expose] def pksmBuild (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (kyberOpt : Option KyberPayload) (baseKey : PublicKey)
    (ik : IdentityKey) (sm : SignalMessage) :
    Except SignalProtocolError PreKeySignalMessage :=
  .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt baseKey ik sm)

/-- Pure soundness bridge connecting `pksmBuild` directly to
`CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new`. -/
@[simp] theorem pksmBuild_eq_ok_new (ver : BitVec 8) (regId : BitVec 32)
    (opkId : Option (BitVec 32)) (spkId : BitVec 32) (kyberOpt : Option KyberPayload)
    (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage) :
    pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm =
      .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt baseKey ik sm) :=
  rfl

/-- `PreKeySignalMessage::new(ver @ w0, regId @ w1, opkTag @ w2, opkId @ w3, spkId @ w4,
kyberOptPtr @ x5, baseKeyPtr @ x6, ikPtr @ x7, [sp] = smPtr, sret @ x8 : 248 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol1.pksmNewSpec`). -/
@[expose] def pksmNewSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuildFn : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
      Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
      Except SignalProtocolError PreKeySignalMessage)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0.truncate 8 = ver ∧ rb.x1.truncate 32 = regId ∧
      (match opkId with
       | none => rb.x2.truncate 32 = 0#32
       | some id => rb.x2.truncate 32 = 1#32 ∧ rb.x3.truncate 32 = id) ∧
      rb.x4.truncate 32 = spkId ∧
      rb.x5 = kyberOptPtr ∧ rb.x6 = baseKeyPtr ∧ rb.x7 = ikPtr ∧
      rb.sp.toNat + 8 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 248 ∗
    ptsToU64 rb.sp .full smPtr ∗
    OptKyberPayloadOwn block kyberOptPtr .full kyberOpt ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    IdentityKeyAt ikPtr dqIk ik ∗
    SignalMessageOwn block smPtr .full sm innerAddrs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageResultOwn block sretPtr .full
        ((pksmBuildFn ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
      ptsToU64 rb.sp .full smPtr ∗
      ptsToUninit kyberOptPtr 24 ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗
      ptsToUninit smPtr 120 ∗
      heap pa sa

@[simp] theorem pksmNewSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuildFn : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
      Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
      Except SignalProtocolError PreKeySignalMessage)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (pksmNewSpec heap block pksmBuildFn sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
      ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem pksmNewSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuildFn : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
      Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
      Except SignalProtocolError PreKeySignalMessage)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (pksmNewSpec heap block pksmBuildFn sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
      ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Pure `encodeVarint`, `encoded_len`, & `VecU8CapOwn` Helpers for `PreKeySignalMessage::new` -/

private theorem trunc8_and_7f_of_lt {v : BitVec 64} (h : v < 0x80#64) :
    (v &&& 0x7f#64).truncate 8 = v.truncate 8 := by
  have hv : v.toNat < 2 ^ 7 := by rw [BitVec.lt_def] at h; exact h
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow hv

private theorem trunc8_or_80_eq (v : BitVec 64) :
    (v.truncate 8 ||| 0x80#8) = (0x80#8 ||| (v &&& 0x7f#64).truncate 8) := by
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem spqrProtoAux_eq_loop :
    ∀ (fuel : Nat) (v : BitVec 64),
      1 ≤ fuel → v.toNat < 2 ^ (7 * fuel) →
      CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel v = encodeVarintLoop fuel v
  | 0, _, h1, _ => by omega
  | 1, v, _, hv => by
    have hlt : v < 0x80#64 := by rw [BitVec.lt_def]; simpa using hv
    simp [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux, encodeVarintLoop, hlt,
      trunc8_and_7f_of_lt hlt]
  | fuel + 2, v, _, hv => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux encodeVarintLoop
    dsimp only
    by_cases hlt : v < 0x80#64
    · simp [hlt, trunc8_and_7f_of_lt hlt]
    · simp only [hlt, ↓reduceIte, trunc8_or_80_eq]
      congr 1
      apply spqrProtoAux_eq_loop (fuel + 1) (v >>> 7) (by omega)
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        have hpow : 2 ^ (7 * (fuel + 2)) = 2 ^ (7 * (fuel + 1)) * 2 ^ 7 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        omega)

theorem spqrProto_encodeVarint_length (v : BitVec 64) :
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v).length = varintLen v := by
  have heq : CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v =
      CryptoVerification.LibsignalSpqrV1.encodeVarint v [] := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
      CryptoVerification.LibsignalSpqrV1.encodeVarint
      CryptoVerification.LibsignalSpqrV1.encode_varint MAX_VARINT_BYTES_LEN
    rw [List.nil_append]
    exact spqrProtoAux_eq_loop 10 v (by decide) (by have := v.isLt; omega)
  rw [heq, ← varintLen_eq_encodeVarint_length]

private theorem trunc8_or_80_eq_ofNat_mod (v : BitVec 64) :
    (v.truncate 8 ||| 0x80#8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  have h1 : BitVec.ofNat 8 (v.toNat % 128 + 128) = BitVec.ofNat 8 (v.toNat % 128) + 0x80#8 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : BitVec.ofNat 8 (v.toNat % 128) = v.truncate 8 &&& 0x7f#8 := by
    apply BitVec.eq_of_toNat_eq
    change (v.toNat % 128) % 256 = (v.truncate 8).toNat &&& 127
    rw [Nat.and_two_pow_sub_one_eq_mod _ 7, BitVec.toNat_setWidth]; omega
  rw [h1, h2]
  generalize v.truncate 8 = b
  revert b; decide

private theorem spqrProtoAux_eq_sessionApi_varint :
    ∀ (fuel : Nat) (v : BitVec 64),
      1 ≤ fuel → v.toNat < 2 ^ (7 * fuel) →
      CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel v = varint v.toNat
  | 0, _, h1, _ => by omega
  | 1, v, _, hv => by
    have hlt : v < 0x80#64 := by rw [BitVec.lt_def]; simpa using hv
    have hltN : v.toNat < 128 := by simpa using hv
    rw [varint]
    simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux, hlt, hltN,
      ↓reduceDIte, ↓reduceIte]
    rfl
  | fuel + 2, v, _, hv => by
    rw [varint]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux
    have hiff : (v < 0x80#64) ↔ (v.toNat < 128) := BitVec.lt_def
    by_cases hlt : v < 0x80#64
    · have hltN := hiff.mp hlt
      simp only [hlt, hltN, ↓reduceDIte, ↓reduceIte]; rfl
    · have hltN : ¬ v.toNat < 128 := fun h => hlt (hiff.mpr h)
      simp only [hlt, hltN, ↓reduceDIte, ↓reduceIte, trunc8_or_80_eq_ofNat_mod]
      congr 1
      have hdiv : (v >>> 7).toNat = v.toNat / 128 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [← hdiv]
      apply spqrProtoAux_eq_sessionApi_varint (fuel + 1) (v >>> 7) (by omega)
      rw [hdiv]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        have hpow : 2 ^ (7 * (fuel + 2)) = 2 ^ (7 * (fuel + 1)) * 2 ^ 7 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        omega)

theorem spqrProto_encodeVarint_eq_sessionApi (v : BitVec 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v = varint v.toNat :=
  spqrProtoAux_eq_sessionApi_varint 10 v (by decide) (by have := v.isLt; omega)

theorem prostBytesField_eq_spqr {tag : Nat} {tagByte : BitVec 8}
    (htag : key tag 2 = [tagByte]) {v : List (BitVec 8)} (hlen : v.length < 2 ^ 64) :
    bytesField tag (some v) =
      [tagByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  have htn : (BitVec.ofNat 64 v.length).toNat = v.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  simp [bytesField, htag, spqrProto_encodeVarint_eq_sessionApi, htn]

theorem prostUint32Field_eq_spqr {tag : Nat} {tagByte : BitVec 8}
    (htag : key tag 0 = [tagByte]) (v : BitVec 32) :
    uint32Field tag (some v) =
      [tagByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64) := by
  have htn : (v.zeroExtend 64).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  simp [uint32Field, htag, spqrProto_encodeVarint_eq_sessionApi, htn]

private theorem prostKey_len1 {tag wt : Nat} (hlt : 8 * tag + wt < 128) :
    (key tag wt).length = 1 := by
  unfold key; rw [varint]; simp [hlt]

theorem prostBytesField_len {tag : Nat} (htag : 8 * tag + 2 < 128)
    (opt : Option (List (BitVec 8))) (hbnd : ∀ v, opt = some v → v.length < 2 ^ 64) :
    (bytesField tag opt).length = optBytesFieldLen (opt.map List.length) := by
  cases opt with
  | none => rfl
  | some v =>
    have hv64 := hbnd v rfl
    have htn : (BitVec.ofNat 64 v.length).toNat = v.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
    unfold bytesField optBytesFieldLen
    simp only [Option.map_some, List.length_append, prostKey_len1 htag]
    conv => lhs; arg 1; arg 2; rw [← htn, ← spqrProto_encodeVarint_eq_sessionApi, spqrProto_encodeVarint_length]

theorem prostU32Field_len {tag : Nat} (htag : 8 * tag < 128)
    (opt : Option (BitVec 32)) :
    (uint32Field tag opt).length = optU32FieldLen opt := by
  cases opt with
  | none => rfl
  | some v =>
    have htn : (v.zeroExtend 64).toNat = v.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
    unfold uint32Field optU32FieldLen
    rw [List.length_append, prostKey_len1 htag,
      ← htn, ← spqrProto_encodeVarint_eq_sessionApi, spqrProto_encodeVarint_length]

/-- Exact length equality between `CodecsEncodedLen1.protoWirePreKeySignalMessageEncodedLen` and
`ProtoPreKeySignalMessage.encode`. -/
theorem protoWirePreKeySignalMessageEncodedLen_eq (hdr : ProtoWirePreKeySignalMessageHdr)
    (m : ProtoPreKeySignalMessage)
    (hpk : hdr.preKeyId = m.preKeyId)
    (hbk : hdr.baseKey.map WireVecSlot.len = m.baseKey.map List.length)
    (hik : hdr.identityKey.map WireVecSlot.len = m.identityKey.map List.length)
    (hmsg : hdr.message.map WireVecSlot.len = m.message.map List.length)
    (hreg : hdr.registrationId = m.registrationId)
    (hspk : hdr.signedPreKeyId = m.signedPreKeyId)
    (hkpk : hdr.kyberPreKeyId = m.kyberPreKeyId)
    (hkct : hdr.kyberCiphertext.map WireVecSlot.len = m.kyberCiphertext.map List.length)
    (hbkB : ∀ v, m.baseKey = some v → v.length < 2 ^ 64)
    (hikB : ∀ v, m.identityKey = some v → v.length < 2 ^ 64)
    (hmsgB : ∀ v, m.message = some v → v.length < 2 ^ 64)
    (hkctB : ∀ v, m.kyberCiphertext = some v → v.length < 2 ^ 64) :
    protoWirePreKeySignalMessageEncodedLen hdr = m.encode.length := by
  unfold protoWirePreKeySignalMessageEncodedLen ProtoPreKeySignalMessage.encode
  simp only [List.length_append, hpk, hbk, hik, hmsg, hreg, hspk, hkpk, hkct,
    prostU32Field_len (by decide : 8 * 1 < 128),
    prostBytesField_len (by decide : 8 * 2 + 2 < 128) m.baseKey hbkB,
    prostBytesField_len (by decide : 8 * 3 + 2 < 128) m.identityKey hikB,
    prostBytesField_len (by decide : 8 * 4 + 2 < 128) m.message hmsgB,
    prostU32Field_len (by decide : 8 * 5 < 128),
    prostU32Field_len (by decide : 8 * 6 < 128),
    prostU32Field_len (by decide : 8 * 7 < 128),
    prostBytesField_len (by decide : 8 * 8 + 2 < 128) m.kyberCiphertext hkctB,
    Nat.add_assoc]

theorem hw_versionByte_eq {w : BitVec 64} {ver : BitVec 8} (hver : w.truncate 8 = ver) :
    (4#64 ||| ((w.truncate 32 <<< 4).zeroExtend 64)).truncate 8 = versionByte ver := by
  subst hver
  unfold versionByte currentVersion
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.truncate_eq_setWidth]

theorem uninit_split_at (base : BitVec 64) (a b cap : Nat)
    (hle : a + b ≤ cap) (hb : base.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (cap - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) (cap - (a + b))) := by
  have h1 : cap - a = b + (cap - (a + b)) := by omega
  have h2 : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h1, ptsToUninit_add (by omega), h2]

theorem cap_ne_len_of_lt {len cap : Nat} (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem cap_sub_len_not_lt {used n cap : Nat} (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) := by
  rw [BitVec.lt_def]
  have hu : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc' : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle_bv : BitVec.ofNat 64 used ≤ BitVec.ofNat 64 cap := by
    rw [BitVec.le_def, hu, hc']; omega
  rw [BitVec.toNat_sub_of_le hle_bv, hc', hu, hn]
  omega

private theorem pure_eq_emp {P : Prop} (h : P) : (⌜P⌝ : SepProp) = emp := by
  simp [h]

theorem vecU8CapOwn_open_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) := by
  unfold VecU8CapOwn
  refine pure_sepConj_elim_left fun ⟨hv, _, _, h63, hne, hb⟩ => ?_
  rw [uninit_split_at bufPtr bs.length 1 cap hle hb]
  refine pure_sepConj_intro_left ⟨hv, h63, hne, hb⟩ ?_
  sep_perm

theorem vecU8CapOwn_close_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length + 1 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hb : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) := by
  unfold VecU8CapOwn
  have happ : (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b]) =
      ptsTo bufPtr .full (bs ++ [b]) :=
    (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := [b]) (by simp; omega)).symm
  have hlen : (bs ++ [b]).length = bs.length + 1 := by simp
  rw [hlen, pure_eq_emp ⟨hv, hle, by omega, h63, hne, hb⟩, emp_sepConj, ← happ]
  sep_perm

theorem vecU8CapOwn_open_copy (vecPtr bufPtr : BitVec 64) (cap n : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) := by
  unfold VecU8CapOwn
  refine pure_sepConj_elim_left fun ⟨hv, _, _, h63, hne, hb⟩ => ?_
  rw [uninit_split_at bufPtr bs.length n cap hle hb]
  refine pure_sepConj_intro_left ⟨hv, h63, hne, hb⟩ ?_
  sep_perm

theorem vecU8CapOwn_close_copy (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs src : List (BitVec 8))
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length + src.length ≤ cap)
    (hpos : 0 < cap) (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hb : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + src.length)) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + src.length)) (cap - (bs.length + src.length))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ src) := by
  unfold VecU8CapOwn
  have happ : (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src) =
      ptsTo bufPtr .full (bs ++ src) :=
    (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := src) (by simp; omega)).symm
  have hlen : (bs ++ src).length = bs.length + src.length := by simp
  rw [hlen, pure_eq_emp ⟨hv, hle, hpos, h63, hne, hb⟩, emp_sepConj, ← happ]
  sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsPksm1
