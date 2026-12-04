/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import

/-!
# External `Protocol` Callee `AbiSpec`s — Part 1 (`Cli.ExtDepsProtocol1`)

Layout-independent (`pl : LinkPlacement`) AArch64 `AbiSpec` contracts for Curve25519, KeyPair,
`IdentityKey`, `PreKeyRecord::key_pair`, `SignalMessage`, and `PreKeySignalMessage` callees
invoked by `Cli/Handshake*.lean`, `Cli/Ratchet*.lean`, and `Cli/Main*.lean` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsProtocol1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails AbiSpec
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepExists_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.LibsignalSession (
  ShaCompress SignalProtocolError PublicKey PrivateKey IdentityKey KeyPair SignalMessage
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse serviceIdParse)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own
  ResultNeg2AnyErrOwn ResultNeg2Own
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn
  ProtocolAddressOwn PreKeyRecordOwn
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn OptKyberPayloadOwn
  PreKeySignalMessageResultOwn PreKeySignalMessageOptOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey curveKeyPairDecode
  BoxSliceRegsOwn CurvePubKeyResultOwn CurveAgreementResultOwn CurveKeyPairSerdeResultOwn
)

/-! ## 1. `CliAddressOwn` <-> `ProtocolAddressOwn` Conversion -/

private theorem leBytes32_head_tail (w : BitVec 32) :
    leBytes32 w = w.truncate 8 :: [w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8] := by
  simp only [leBytes32, List.cons.injEq, and_true]
  ext i hi
  simp

/-- Converts `CliAddressOwn` (`devId : BitVec 8` + `7` B padding) into `ProtocolAddressOwn`
(`dev32 : BitVec 32` + `4` B padding) preserving `dev32.truncate 8 = devId`. -/
theorem cliAddressOwn_to_protocolAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (name : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq name devId ⊢
      ∃ₛ dev32 : BitVec 32,
        ⌜dev32.truncate 8 = devId⌝ ∗
        ProtocolAddressOwn block ptr dq name dev32 := by
  unfold CliAddressOwn ProtocolAddressOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hlen7⟩ => ?_
  rcases pad7 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, pad4⟩⟩⟩ <;>
    try (exfalso; simp at hlen7; done)
  have hlen4 : pad4.length = 4 := by simp at hlen7; omega
  let dev32 : BitVec 32 := word32OfBytesLE [devId, b1, b2, b3] 0
  have hle : leBytes32 dev32 = [devId, b1, b2, b3] :=
    Carbon.Pure.leBytes32_word32OfBytesLE (xs := [devId, b1, b2, b3]) (off := 0) (by simp)
  have htr : dev32.truncate 8 = devId :=
    (List.cons.inj ((leBytes32_head_tail dev32).symm.trans hle)).1
  have hjoin :
      (ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq (b1 :: b2 :: b3 :: pad4)) =
      (ptsToU32 (ptr + 24#64) dq dev32 ∗ ptsTo (ptr + 28#64) dq pad4) := by
    dsimp only [ptsToU8, ptsToU32]
    rw [hle]
    have h1 := ptsTo_append (addr := ptr + 24#64) (dq := dq) (bs1 := [devId])
      (bs2 := b1 :: b2 :: b3 :: pad4) (by simp [hlen4])
    have h2 := ptsTo_append (addr := ptr + 24#64) (dq := dq) (bs1 := [devId, b1, b2, b3])
      (bs2 := pad4) (by simp [hlen4])
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc,
      BitVec.reduceAdd] at h1 h2
    exact h1.symm.trans h2
  refine Entails.trans ?_ (sepExists_intro _ dev32)
  refine pure_sepConj_intro_left htr ?_
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hbnd, hlen4⟩ ?_
  rw [hjoin]
  exact Entails.rfl

/-- Converts `ProtocolAddressOwn` (`dev32 : BitVec 32`) back into `CliAddressOwn` (`dev32.truncate 8`). -/
theorem protocolAddressOwn_to_cliAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (name : List (BitVec 8)) (dev32 : BitVec 32) :
    ProtocolAddressOwn block ptr dq name dev32 ⊢
      CliAddressOwn block ptr dq name (dev32.truncate 8) := by
  unfold ProtocolAddressOwn CliAddressOwn
  refine sepExists_elim fun pad4 => pure_sepConj_elim_left fun ⟨hbnd, hlen4⟩ => ?_
  let hi3 : List (BitVec 8) :=
    [dev32.extractLsb' 8 8, dev32.extractLsb' 16 8, dev32.extractLsb' 24 8]
  refine Entails.trans ?_ (sepExists_intro _ (hi3 ++ pad4))
  refine pure_sepConj_intro_left ⟨hbnd, by simp [hi3, hlen4]⟩ ?_
  have hsplit :
      (ptsToU32 (ptr + 24#64) dq dev32 ∗ ptsTo (ptr + 28#64) dq pad4) =
      (ptsToU8 (ptr + 24#64) dq (dev32.truncate 8) ∗ ptsTo (ptr + 25#64) dq (hi3 ++ pad4)) := by
    dsimp only [ptsToU32, ptsToU8]
    rw [leBytes32_head_tail dev32]
    change (ptsTo (ptr + 24#64) dq ([dev32.truncate 8] ++ hi3) ∗ _) = _
    have h1 := ptsTo_append (addr := ptr + 24#64) (dq := dq) (bs1 := [dev32.truncate 8])
      (bs2 := hi3) (by simp [hi3])
    have h2 := ptsTo_append (addr := ptr + 25#64) (dq := dq) (bs1 := hi3)
      (bs2 := pad4) (by simp [hi3, hlen4])
    simp only [hi3, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h1, Carbon.sepConj_assoc, ← h2]
  rw [hsplit]
  exact Entails.rfl

/-! ## 2. Curve25519, KeyPair, & `IdentityKey` `AbiSpec`s -/

/-- `PublicKey::eq` (`rfl`-aligned with `Protocol.CoreCurve.publicKeyEqSpec`). -/
@[expose] def publicKeyEqSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (pkA pkB : PublicKey) : AbiSpec :=
  { stackNeed := 80
    pre := fun rb =>
      ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB
    post := fun _ rb' =>
      ⌜rb'.x0 = if pkA == pkB then 1#64 else 0#64⌝ ∗
      PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB }

@[simp] theorem publicKeyEqSpec_frameX16 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (pkA pkB : PublicKey) : (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem publicKeyEqSpec_frameX30 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (pkA pkB : PublicKey) : (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PublicKey::deserialize` (`rfl`-aligned with `Protocol.CoreCurve.publicKeyDeserializeSpec`). -/
@[expose] def publicKeyDeserializeSpec (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs
    post := fun _ _ =>
      ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs) }

@[simp] theorem publicKeyDeserializeSpec_frameX16 (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : (publicKeyDeserializeSpec sretPtr slicePtr dq bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem publicKeyDeserializeSpec_frameX30 (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : (publicKeyDeserializeSpec sretPtr slicePtr dq bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PublicKey::serialize` (`rfl`-aligned with `Protocol.CoreCurve.publicKeySerializeSpec`). -/
@[expose] def publicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  { stackNeed := 32 + m.mallocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = pkPtr ∧ mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail⌝ ∗
      PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail
    post := fun _ rb' =>
      PublicKeyAt pkPtr dqPk pk ∗
      BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 pk.serialize ∗
      m.Heap (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33) }

@[simp] theorem publicKeySerializeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (publicKeySerializeSpec m pkPtr dqPk pk pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem publicKeySerializeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (publicKeySerializeSpec m pkPtr dqPk pk pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PublicKey::verify_signature(pk @ x0, msg @ x1/x2, sig @ x3/x4) -> bool`. -/
@[expose] def publicKeyVerifySigSpec
    (sigVerify : PublicKey → List (BitVec 8) → List (BitVec 8) → Bool)
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧
      rb.x1 = msgPtr ∧ rb.x2 = BitVec.ofNat 64 msgBs.length ∧
      rb.x3 = sigPtr ∧ rb.x4 = BitVec.ofNat 64 sigBs.length ∧
      msgBs.length < 2 ^ 61 ∧ sigBs.length < 2 ^ 61 ∧
      msgPtr.toNat + msgBs.length ≤ 2 ^ 64 ∧ sigPtr.toNat + sigBs.length ≤ 2 ^ 64⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗ ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗
    heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 = if sigVerify pk msgBs sigBs then 1#64 else 0#64⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗ ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗
    heap pa sa

@[simp] theorem publicKeyVerifySigSpec_frameX16
    (sigVerify : PublicKey → List (BitVec 8) → List (BitVec 8) → Bool)
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa sn : Nat) :
    (publicKeyVerifySigSpec sigVerify heap pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem publicKeyVerifySigSpec_frameX30
    (sigVerify : PublicKey → List (BitVec 8) → List (BitVec 8) → Bool)
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa sn : Nat) :
    (publicKeyVerifySigSpec sigVerify heap pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `curve25519::PrivateKey::derive_public_key_bytes(skPtr @ x0, sretPtr @ x8 : 32 B)`. -/
@[expose] def privateKeyDerivePubBytesSpec (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (skBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ skBs.length = 32 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo skPtr dqSk skBs
  post := fun _ _ =>
    ptsTo sretPtr .full (x25519Pubkey skBs) ∗ ptsTo skPtr dqSk skBs

@[simp] theorem privateKeyDerivePubBytesSpec_frameX16 (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (skBs : List (BitVec 8)) (sn : Nat) :
    (privateKeyDerivePubBytesSpec sretPtr skPtr dqSk skBs sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem privateKeyDerivePubBytesSpec_frameX30 (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (skBs : List (BitVec 8)) (sn : Nat) :
    (privateKeyDerivePubBytesSpec sretPtr skPtr dqSk skBs sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PrivateKey::calculate_agreement` (`rfl`-aligned with `Protocol.CoreCurve.privateKeyCalculateAgreementSpec`). -/
@[expose] def privateKeyCalculateAgreementSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec :=
  { stackNeed := 4256 + m.mallocStackNeed
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗
      m.Heap physAvail slotsAvail
    post := fun _ _ =>
      PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗
      CurveAgreementResultOwn m.Heap m.Block physAvail slotsAvail sretPtr sk pk }

@[simp] theorem privateKeyCalculateAgreementSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64)
    (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) :
    (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem privateKeyCalculateAgreementSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64)
    (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) :
    (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<curve::KeyPair as KeyPairSerde>::from_public_and_private`
(`rfl`-aligned with `Protocol.CoreCurve.curveKeyPairSerdeFromPubPrivSpec`). -/
@[expose] def curveKeyPairSerdeFromPubPrivSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac)
    (pubBs privBs : List (BitVec 8)) : AbiSpec :=
  { stackNeed := 304
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = pubPtr ∧ rb.x1 = BitVec.ofNat 64 pubBs.length ∧
        rb.x2 = privPtr ∧ rb.x3 = BitVec.ofNat 64 privBs.length ∧
        pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧
        sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧
        privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs
    post := fun _ _ =>
      CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗
      ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs }

@[simp] theorem curveKeyPairSerdeFromPubPrivSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) :
    (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem curveKeyPairSerdeFromPubPrivSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) :
    (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Option form of `kem::KeyPair::from_public_and_private` (`rfl`-aligned with `Protocol.CoreKeysAddr`). -/
@[expose] def kemKeyPairOpt (pubBs privBs : List (BitVec 8)) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  if pubBs.head? == some 8#8 && pubBs.length == 1569 &&
     privBs.head? == some 8#8 && privBs.length == 3169 then
    some (pubBs.drop 1, privBs.drop 1)
  else none

/-- Heap postcondition of `kem::KeyPair::from_public_and_private` (`rfl`-aligned with `Protocol.CoreKeysAddr`). -/
@[expose] def kemKeyPairHeapAfter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pubBs privBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : SepProp :=
  if pubBs.head? == some 8#8 && pubBs.length == 1569 then
    if privBs.head? == some 8#8 && privBs.length == 3169 then
      m.Heap (physAvail - mallocPhysCost 1568 - mallocPhysCost 3168)
        (slotsAvail - mallocSlotsCost 1568 - mallocSlotsCost 3168)
    else
      m.Heap (physAvail - mallocPhysCost 1568 + freePhysRefund 1568)
        (slotsAvail - mallocSlotsCost 1568)
  else
    m.Heap physAvail slotsAvail

/-- `<kem::KeyPair as KeyPairSerde>::from_public_and_private`
(`rfl`-aligned with `Protocol.CoreKeysAddr.kemKeyPairFromPubPrivSpec`). -/
@[expose] def kemKeyPairFromPubPrivSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac)
    (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 64 + m.mallocStackNeed + m.freeStackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pubPtr ∧ rb.x1 = BitVec.ofNat 64 pubBs.length ∧
      rb.x2 = privPtr ∧ rb.x3 = BitVec.ofNat 64 privBs.length ∧
      pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧
      privPtr.toNat + privBs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 1568 + mallocPhysCost 3168 ≤ physAvail ∧
      mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 32 (fun p dq (ek, dk) => KemKeyPairOwn m.Block p dq ek dk)
      sretPtr .full (kemKeyPairOpt pubBs privBs) ∗
    ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗
    kemKeyPairHeapAfter m pubBs privBs physAvail slotsAvail

@[simp] theorem kemKeyPairFromPubPrivSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64)
    (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (pa sa : Nat) :
    (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kemKeyPairFromPubPrivSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64)
    (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (pa sa : Nat) :
    (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `kem::Ciphertext::serialize` (`rfl`-aligned with `Protocol.CoreKeysAddr.kemCiphertextSerializeSpec`). -/
@[expose] def kemCiphertextSerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec :=
  { stackNeed := 48 + m.mallocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧
        mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
      RustBoxSliceOwn m.Block selfPtr dq ct ∗ m.Heap physAvail slotsAvail
    post := fun _ rb' =>
      RustBoxSliceOwn m.Block selfPtr dq ct ∗
      BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗
      m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569) }

@[simp] theorem kemCiphertextSerializeSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac)
    (ct : List (BitVec 8)) (pa sa : Nat) :
    (kemCiphertextSerializeSpec m selfPtr dq ct pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kemCiphertextSerializeSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac)
    (ct : List (BitVec 8)) (pa sa : Nat) :
    (kemCiphertextSerializeSpec m selfPtr dq ct pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `IdentityKey::decode` (`rfl`-aligned with `Protocol.CoreKeysAddr.identityKeyDecodeSpec`). -/
@[expose] def identityKeyDecodeSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs
  post := fun _ _ =>
    ptsTo slicePtr dqSlice bs ∗
    ResultNeg2Own block 32 IdentityKeyAt sretPtr .full (decodeIdentityKey bs)

@[simp] theorem identityKeyDecodeSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (identityKeyDecodeSpec block sretPtr slicePtr dq bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem identityKeyDecodeSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (identityKeyDecodeSpec block sretPtr slicePtr dq bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure `IdentityKey::is_same_account` (`rfl`-aligned with `Protocol.CoreKeysAddr.isSameAccountBool`). -/
@[expose] def isSameAccountBool (ikA : IdentityKey) (nameA : List (BitVec 8))
    (ikB : IdentityKey) (nameB : List (BitVec 8)) : Bool :=
  (ikA == ikB) &&
  match serviceIdParse uuidTryParse nameA, serviceIdParse uuidTryParse nameB with
  | some sidA, some sidB => sidA == sidB
  | _, _ => false

/-- `IdentityKey::is_same_account` (`rfl`-aligned with `Protocol.CoreKeysAddr.identityKeyIsSameAccountSpec`). -/
@[expose] def identityKeyIsSameAccountSpec (block : BitVec 64 → Nat → SepProp)
    (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac)
    (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) : AbiSpec where
  stackNeed := 1184
  pre := fun rb =>
    ⌜rb.x0 = ikAPtr ∧ rb.x1 = addrAPtr ∧ rb.x2 = ikBPtr ∧ rb.x3 = addrBPtr⌝ ∗
    IdentityKeyAt ikAPtr dqIkA ikA ∗ ProtocolAddressOwn block addrAPtr dqAddrA nameA devA ∗
    IdentityKeyAt ikBPtr dqIkB ikB ∗ ProtocolAddressOwn block addrBPtr dqAddrB nameB devB
  post := fun _ rb' =>
    ⌜rb'.x0 = if isSameAccountBool ikA nameA ikB nameB then 1#64 else 0#64⌝ ∗
    IdentityKeyAt ikAPtr dqIkA ikA ∗ ProtocolAddressOwn block addrAPtr dqAddrA nameA devA ∗
    IdentityKeyAt ikBPtr dqIkB ikB ∗ ProtocolAddressOwn block addrBPtr dqAddrB nameB devB

@[simp] theorem identityKeyIsSameAccountSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac)
    (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) :
    (identityKeyIsSameAccountSpec block ikAPtr addrAPtr ikBPtr addrBPtr
      dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem identityKeyIsSameAccountSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac)
    (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) :
    (identityKeyIsSameAccountSpec block ikAPtr addrAPtr ikBPtr addrBPtr
      dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PreKeyRecord::key_pair(recPtr @ x0, sretPtr @ x8 : 72 B)`. -/
@[expose] def preKeyRecordKeyPairSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 72 ∗ PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId
  post := fun _ _ =>
    CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId

@[simp] theorem preKeyRecordKeyPairSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (pubBs privBs : List (BitVec 8))
    (id : BitVec 32) (sn : Nat) :
    (preKeyRecordKeyPairSpec block sretPtr recPtr dq pubBs privBs id sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem preKeyRecordKeyPairSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (pubBs privBs : List (BitVec 8))
    (id : BitVec 32) (sn : Nat) :
    (preKeyRecordKeyPairSpec block sretPtr recPtr dq pubBs privBs id sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Wire Message (`SignalMessage` & `PreKeySignalMessage`) `AbiSpec`s -/

/-- `SignalMessage::try_from(slice @ x0/x1, sret @ x8 : 120 B)`. -/
@[expose] def signalMessageTryFromSpec (heap : Nat → Nat → SepProp)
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

/-- `SignalMessage::verify_mac_with_addresses(sm @ x0, senderAddr @ x1, recipientAddr @ x2,
senderIk @ x3, receiverIk @ x4, macKey @ x5/x6, sret @ x8 : 48 B)`. -/
@[expose] def signalMessageVerifyMacSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr smPtr senderAddrOptPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = smPtr ∧
      rb.x1 = senderAddrOptPtr ∧ rb.x2 = recipientAddrPtr ∧
      rb.x3 = senderIkPtr ∧ rb.x4 = receiverIkPtr ∧
      rb.x5 = macKeyPtr ∧ rb.x6 = 32#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      8 ≤ sm.serialized.length ∧ sm.serialized.length < 2 ^ 58 ∧
      smAddrs = sm.addresses ∧
      (senderAddrOptPtr = 0#64 ↔ serializedAddrs = none) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SignalMessageOwn block smPtr dqSm sm smAddrs ∗
    addrOwn ∗
    IdentityKeyAt senderIkPtr dqSik senderIk ∗
    IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let ok := sm.verifyMacWithAddresses F serializedAddrs senderIk receiverIk macKey
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ResultNeg2AnyErrOwn block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
        sretPtr .full (if ok then some true else some false) ∗
      SignalMessageOwn block smPtr dqSm sm smAddrs ∗
      addrOwn ∗
      IdentityKeyAt senderIkPtr dqSik senderIk ∗
      IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      heap pa sa

@[simp] theorem signalMessageVerifyMacSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256)
    (pa sa pn sln sn : Nat) :
    (signalMessageVerifyMacSpec F heap block sretPtr smPtr sAddr rAddr sIk rIk mPtr
      dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageVerifyMacSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256)
    (pa sa pn sln sn : Nat) :
    (signalMessageVerifyMacSpec F heap block sretPtr smPtr sAddr rAddr sIk rIk mPtr
      dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PreKeySignalMessage::try_from(slice @ x0/x1, sret @ x8 : 248 B)`. -/
@[expose] def pksmTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ 2097152 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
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

@[expose] def optKyberLen : Option KyberPayload → Nat
  | none => 0
  | some kp => kp.ciphertext.length

@[expose] def PksmNewBounded (kyberOpt : Option KyberPayload) (sm : SignalMessage) : Prop :=
  sm.serialized.length + optKyberLen kyberOpt + 256 ≤ 1100000

/-- `PreKeySignalMessage::new(ver @ w0, regId @ w1, opkTag @ w2, opkId @ w3, spkId @ w4,
kyberOptPtr @ x5, baseKeyPtr @ x6, ikPtr @ x7, [sp] = smPtr, sret @ x8 : 248 B)`. -/
@[expose] def pksmNewSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuild : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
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
      PksmNewBounded kyberOpt sm ∧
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
        ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
      ptsToU64 rb.sp .full smPtr ∗
      ptsToUninit kyberOptPtr 24 ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗
      ptsToUninit smPtr 120 ∗
      heap pa sa

@[simp] theorem pksmNewSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuild : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
      Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
      Except SignalProtocolError PreKeySignalMessage)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (pksmNewSpec heap block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
      ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem pksmNewSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuild : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
      Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
      Except SignalProtocolError PreKeySignalMessage)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (pksmNewSpec heap block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
      ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
