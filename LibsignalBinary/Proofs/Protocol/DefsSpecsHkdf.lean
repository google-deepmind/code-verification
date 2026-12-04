/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import

/-!
# Shared Cross-Module `AbiSpec` Interfaces (`Protocol.DefsSpecsHkdf`)

Shared `AbiSpec` interfaces decoupling `Protocol.CryptoHkdf`, `Protocol.CoreVerify`,
`Protocol.Pqxdh`, `Protocol.DoubleRatchet`, `Protocol.TripleRatchet`, and `Protocol.SessionBuild`
so all 6 subsystem proof modules compile in parallel in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (p25519 edOrderL leBytesToNat edZero edSmul)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtom
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonicalAtom
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState17with_sender_chainAtom
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_keyAtom
)
open LibsignalBinary.Proofs.Protocol.Placement (
  kyber1024DecapsulateSym subtleBlackBoxDalekSym subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PublicKeyAt KeyPairAt IdentityKeyAt ChainKeyAt
  ProtoChainData ProtoSessionData SessionStructureOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (montLiftEd)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (HmacSha256At)

abbrev hkdfExpandMultiInfoAtom :=
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtom

abbrev publicKeyIsCanonicalAtom :=
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonicalAtom

abbrev sessionWithSenderChainAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState17with_sender_chainAtom

abbrev sessionRemoteIkAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_keyAtom

/-! ## 1. `GenericHkdf<Hmac<Sha256>>::expand_multi_info` (`P127`) -/

/-- `AbiSpec` for the specialized `GenericHkdf<Hmac<Sha256>>::expand_multi_info`
(`hkdfExpandMultiInfoAtom`, `0x268274`, `302` live insns). -/
@[expose] def hkdfExpandMultiInfoSpec (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) : AbiSpec where
  stackNeed := 5120
  pre := fun rb =>
    ⌜rb.x0 = hkdfPtr ∧ rb.x1 = infoCellPtr ∧ rb.x2 = okmPtr ∧ rb.x3 = BitVec.ofNat 64 okmLen ∧
      1 ≤ okmLen ∧ okmLen ≤ 8160 ∧
      hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧
      infoCellPtr.toNat + 16 ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ info.length < 2 ^ 59 ∧
      okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
    HmacSha256At F hkdfPtr dqHkdf prk [] ∗
    ptsToU64 infoCellPtr dqCell infoPtr ∗
    ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
    ptsTo infoPtr dqInfo info ∗
    ptsToUninit okmPtr okmLen ∗
    shaInv
  post := fun _ _ =>
    HmacSha256At F hkdfPtr dqHkdf prk [] ∗
    ptsToU64 infoCellPtr dqCell infoPtr ∗
    ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
    ptsTo infoPtr dqInfo info ∗
    ptsTo okmPtr .full (hkdfExpand F prk info okmLen) ∗
    shaInv

@[simp] theorem hkdfExpandMultiInfoSpec_frameX16 (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen : Nat) :
    (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem hkdfExpandMultiInfoSpec_frameX30 (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen : Nat) :
    (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `PublicKey::is_canonical` (`P011`) -/

/-- Pure Curve25519 `PublicKey::is_canonical` specification: `montLiftEd pk.bytes 0#8` succeeds on
a torsion-free Edwards point and `leBytesToNat pk.bytes.toList < p25519`. -/
@[expose] def publicKeyIsCanonicalPure (pk : PublicKey) : Bool :=
  match montLiftEd pk.bytes 0#8 with
  | none => false
  | some P => (edSmul edOrderL P == edZero) && decide (leBytesToNat pk.bytes.toList < p25519)

/-- `PublicKey::is_canonical(pkPtr @ x0 : 32 B) -> w0 : bool` (`publicKeyIsCanonicalAtom`, `59i`). -/
@[expose] def publicKeyIsCanonicalSpec (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    AbiSpec where
  stackNeed := 400 + 8192
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ PublicKeyAt pkPtr dq pk
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = (if publicKeyIsCanonicalPure pk then 1#32 else 0#32)⌝ ∗
    PublicKeyAt pkPtr dq pk

@[simp] theorem publicKeyIsCanonicalSpec_frameX16 (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    (publicKeyIsCanonicalSpec pkPtr dq pk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem publicKeyIsCanonicalSpec_frameX30 (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    (publicKeyIsCanonicalSpec pkPtr dq pk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Shared `SessionState` Contracts (`P064` `with_sender_chain`, `P066` `remote_identity_key`) -/

/-- Pure `IdentityKey::decode` (`33` B DJB-prefixed Curve25519 public key; `rfl`-identical to
`Cli.ExtDepsProtocolLayout.decodeIdentityKey`). -/
@[expose] def decodeIdentityKey (bs : List (BitVec 8)) : Except SignalProtocolError IdentityKey :=
  (PublicKey.deserialize bs).map IdentityKey.mk

/-- `56`-byte `Result<IdentityKey, SignalProtocolError>` (`rfl`-identical to
`Cli.ExtDepsProtocolLayout.LocalIkResultOwn`). -/
@[expose] def LocalIkResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError IdentityKey) : SepProp :=
  match res with
  | .ok ik =>
    ∃ₛ pad23 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad23.length = 23⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      IdentityKeyAt (sretPtr + 1#64) dq ik ∗
      ptsTo (sretPtr + 0x21#64) dq pad23
  | .error err =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗
      ptsTo (sretPtr + 1#64) dq pad7 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err

/-- `56`-byte `Result<Option<IdentityKey>, SignalProtocolError>` (`rfl`-identical to
`Cli.ExtDepsProtocolLayout.RemoteIkResultOwn`). -/
@[expose] def RemoteIkResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (Option IdentityKey)) : SepProp :=
  match res with
  | .ok none =>
    ∃ₛ pad54 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad54.length = 54⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      ptsToU8 (sretPtr + 1#64) dq 0#8 ∗
      ptsTo (sretPtr + 2#64) dq pad54
  | .ok (some ik) =>
    ∃ₛ pad22 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      ptsToU8 (sretPtr + 1#64) dq 1#8 ∗
      IdentityKeyAt (sretPtr + 2#64) dq ik ∗
      ptsTo (sretPtr + 0x22#64) dq pad22
  | .error err =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗
      ptsTo (sretPtr + 1#64) dq pad7 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err

/-- `SessionState::with_sender_chain` (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateWithSenderChainSpec`). -/
@[expose] def sessionStateWithSenderChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = ourKpPtr ∧ rb.x2 = ckPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    SessionStructureOwn block selfPtr .full sd ∗
    KeyPairAt ourKpPtr dqKp ourKp ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourKp.publicKey.serialize
        senderRatchetKeyPrivate := ourKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full { sd with senderChain := some newSc } ∗
      ptsToUninit selfPtr 344 ∗
      KeyPairAt ourKpPtr dqKp ourKp ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa sa

@[simp] theorem sessionStateWithSenderChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64)
    (dqKp dqCk : Dfrac) (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (pa sa pn sln sn : Nat) :
    (sessionStateWithSenderChainSpec heap block sretPtr selfPtr ourKpPtr ckPtr
      dqKp dqCk sd ourKp ck pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateWithSenderChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64)
    (dqKp dqCk : Dfrac) (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (pa sa pn sln sn : Nat) :
    (sessionStateWithSenderChainSpec heap block sretPtr selfPtr ourKpPtr ckPtr
      dqKp dqCk sd ourKp ck pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::remote_identity_key` (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateRemoteIkSpec`). -/
@[expose] def sessionStateRemoteIkSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    let res : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    RemoteIkResultOwn block sretPtr .full res ∗
    SessionStructureOwn block selfPtr dq sd

@[simp] theorem sessionStateRemoteIkSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateRemoteIkSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 4. Terminating `ML-KEM-1024` Decaps & `subtle::black_box::<u8>` -/

/-- `libcrux_ml_kem::mlkem1024::kyber::decapsulate` (`kyber1024DecapsulateSym`) guarded by
`Kyber1024DecapsTerminates dk`. -/
@[expose] def kyberDecapsTermCallSpec
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧
      Kyber1024DecapsTerminates dk ∧
      dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo sretPtr .full (kyberDecaps dk ct)

@[simp] theorem kyberDecapsTermCallSpec_frameX16
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (sn : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8)) :
    (kyberDecapsTermCallSpec kyberDecaps sn dkPtr ctPtr sretPtr dqDk dqCt dk ct).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyberDecapsTermCallSpec_frameX30
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (sn : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8)) :
    (kyberDecapsTermCallSpec kyberDecaps sn dkPtr ctPtr sretPtr dqDk dqCt dk ct).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `subtle::black_box::<u8>` (`rfl`-identical to `Protocol.CoreCurve.subtleBlackBoxU8Spec`). -/
@[expose] def subtleBlackBoxU8Spec : AbiSpec :=
  { stackNeed := 16
    pre := fun _ => emp
    post := fun rb rb' => ⌜rb'.x0 = (rb.x0.truncate 8).zeroExtend 64⌝ }

@[simp] theorem subtleBlackBoxU8Spec_frameX16 : subtleBlackBoxU8Spec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem subtleBlackBoxU8Spec_frameX30 : subtleBlackBoxU8Spec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Supplemental external crypto/wire helpers (`subtle::black_box::<u8>` and terminating
`kyber1024::decapsulate`). -/
structure ProtocolExtSupplement (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) : Prop where
  subtle_black_box_dalek_ok :
    AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec
  subtle_black_box_hpke_ok :
    AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec
  kyber_decaps_term_ok : ∀ dkPtr ctPtr sretPtr dqDk dqCt dk ct,
    AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
      (kyberDecapsTermCallSpec kyberDecaps 65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct)

end LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
