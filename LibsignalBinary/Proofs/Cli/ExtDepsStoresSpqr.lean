/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.HkdfSalt
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Sibling `Stores`, `SpqrSend`, `Runtime`, & `Wire` Contracts (`Cli.ExtDepsStoresSpqr`)

Self-contained interface (`rfl`-aligned with `Cli.StoresDefs`, `Cli.StoresSessionPreKey1`, and
`Cli.SpqrSendExtDeps`) decoupling `Cli/Handshake*.lean` and `Cli/Ratchet*.lean` from in-flight
sibling `Cli/Stores*.lean` and `Cli/SpqrSend*.lean` modules in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches StackBelow
  emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey SignalProtocolError SignalMessage
  OutgoingTripleRatchet aesCbcEncrypt
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  spqrDeps spqrHkdfWith spqrV1 send sendPanicsB recv MlKem
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtocolAddressOwn ProstDecodeErrorInnerOwn OutgoingTripleRatchetOwn
  SignalMessageResultOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttStuckPost)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  loadSessionSym storeSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym isTrustedIdentitySym getIdentitySym getSignedPreKeySym
  getPreKeySym removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
  cliDropGlueGetIdentityClosureAtom
  getIdentityFutVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  loadSessionFutVtAtom storeSessionFutVtAtom getSignedPreKeyFutVtAtom
  getPreKeyFutVtAtom removePreKeyFutVtAtom getKyberPreKeyFutVtAtom
  markKyberPreKeyUsedFutVtAtom
  getIdentityPollAtom saveIdentityPollAtom isTrustedIdentityPollAtom
  getIdentityKeyPairPollAtom getLocalRegistrationIdPollAtom
  loadSessionPollAtom storeSessionPollAtom getSignedPreKeyPollAtom
  getPreKeyPollAtom removePreKeyPollAtom getKyberPreKeyPollAtom
  markKyberPreKeyUsedPollAtom
  DynFutureVtableLoaded noopRetSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec storeSessionSpec getIdentityKeyPairSpec getLocalRegistrationIdSpec
  saveIdentitySpec isTrustedIdentitySpec getIdentitySpec getSignedPreKeySpec
  getPreKeySpec removePreKeySpec getKyberPreKeySpec markKyberPreKeyUsedSpec
  loadSessionPollSpec storeSessionPollSpec getIdentityKeyPairPollSpec
  getLocalRegistrationIdPollSpec saveIdentityPollSpec isTrustedIdentityPollSpec
  getIdentityPollSpec getSignedPreKeyPollSpec getPreKeyPollSpec
  removePreKeyPollSpec getKyberPreKeyPollSpec markKyberPreKeyUsedPollSpec
)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom
  rINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1vAtom
)

/-! ## 1. Sibling `SpqrSend` `<OutgoingTripleRatchet>::encrypt::<Coins>` (`rfl`-Aligned) -/

abbrev otrEncryptCoinsAtom :=
  rINvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB3_21OutgoingTripleRatchet7encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1vAtom

@[expose] def coinsTapePad (tape : List (BitVec 8)) : List (BitVec 8) :=
  tape ++ List.replicate 64 0#8

@[expose] def spqrSendTapeAfter (F : ShaCompress) (K : MlKem)
    (stateBs tape : List (BitVec 8)) : List (BitVec 8) :=
  let padded := coinsTapePad tape
  let rem := (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).2
  tape.drop (padded.length - rem.length)

@[expose] def spqrSendNextPtrAfter (F : ShaCompress) (K : MlKem) (nextPtr : BitVec 64)
    (stateBs tape : List (BitVec 8)) : BitVec 64 :=
  let tape' := spqrSendTapeAfter F K stateBs tape
  nextPtr + BitVec.ofNat 64 (tape.length - tape'.length)

@[expose] def otrEncryptPure (F : ShaCompress) (K : MlKem)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (paddedTape : List (BitVec 8)) :
    Except SignalProtocolError
      (SignalMessage × OutgoingTripleRatchet (List (BitVec 8))) :=
  match (spqrV1 F K).send otr.pqrState paddedTape with
  | Option.none => .error .invalidState
  | Option.some (newPqrState, pqrKey, pqrMsg) =>
    let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
      otr.localIdentityKey otr.remoteIdentityKey pqrMsg
    let nextCk : ChainKey :=
      ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed),
       otr.senderChainKey.index + 1⟩
    .ok (sm, { otr with senderChainKey := nextCk, pqrState := newPqrState })

@[expose] def OtrValidAddrs (block : BitVec 64 → Nat → SepProp)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
    (localAddrOptPtr ≠ 0#64 ∧
      ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
        serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn block remoteAddrPtr dqR rName rDev))

@[expose] def otrEncryptCoinsSpec (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (otrPqrValid : List (BitVec 8) → Prop)
    (sendTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let padded := coinsTapePad tape
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧
      rb.x2 = ptPtr ∧ rb.x3 = BitVec.ofNat 64 ptext.length ∧
      rb.x4 = localAddrOptPtr ∧ rb.x5 = remoteAddrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 200 ≤ 2 ^ 64 ∧
      ptPtr.toNat + ptext.length < 2 ^ 64 ∧
      ptext.length < 2 ^ 30 ∧
      otr.pqrState.length ≤ 300000 ∧
      otrPqrValid otr.pqrState ∧
      otr.senderChainKey.index ≠ BitVec.allOnes 32 ∧
      sendTerminates otr.pqrState padded ∧
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded = false ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗
    OutgoingTripleRatchetOwn block selfPtr .full otr ∗
    ptsTo ptPtr dqPt ptext ∗
    addrOwn ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let padded := coinsTapePad tape
    ∃ₛ physAfter slotsAfter : Nat, ∃ₛ aesSt : BitVec 8,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter ∧
        (aesSt = 0xff#8 ∨ aesSt = 1#8)⌝ ∗
      (match otrEncryptPure F K otr ptext serializedAddrs padded with
       | .ok (sm, otr') =>
         SignalMessageResultOwn block sretPtr .full (.ok (sm, serializedAddrs)) ∗
         OutgoingTripleRatchetOwn block selfPtr .full otr'
       | .error err =>
         SignalMessageResultOwn block sretPtr .full (.error err) ∗
         OutgoingTripleRatchetOwn block selfPtr .full otr) ∗
      ptsTo ptPtr dqPt ptext ∗
      addrOwn ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (spqrSendTapeAfter F K otr.pqrState tape) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗
      SpqrOnceStorageInv pl ∗
      heap physAfter slotsAfter

@[simp] theorem otrEncryptCoinsSpec_frameX16 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (pv : List (BitVec 8) → Prop) (st : List (BitVec 8) → List (BitVec 8) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (otrEncryptCoinsSpec pl F K pv st heap block sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr
      nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem otrEncryptCoinsSpec_frameX30 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (pv : List (BitVec 8) → Prop) (st : List (BitVec 8) → List (BitVec 8) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (otrEncryptCoinsSpec pl F K pv st heap block sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr
      nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Combined `CliStoresSpqrOps` & `CliExtStoresSpqr` Contract Bundle -/

@[expose] def protocolAddressFmtSym : String :=
  "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

/-- `<ProtocolAddress as core::fmt::Display>::fmt(addrPtr @ x0, fmtPtr @ x1)` invoked on a stack
`<String as fmt::Write>` `Formatter` (`lanon_..._161Atom` in `Ratchet`, `lanon_..._115Atom` in
`Handshake`) right before `RatchetState::consume_message_key` in `try_decrypt_with_state<Coins>`. -/
@[expose] def protocolAddressFmtSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = addrPtr ∧ rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (vtPtr = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
        vtPtr = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) ∧
      nameBytes.length ≤ 1048576 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ProtocolAddressOwn block addrPtr dqAddr nameBytes dev32 ∗
    ptsToU64 fmtPtr .full strPtr ∗
    ptsToU64 (fmtPtr + 8#64) .full vtPtr ∗
    ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64 ∗
    ptsToU64 strPtr .full 0#64 ∗
    ptsToU64 (strPtr + 8#64) .full 1#64 ∗
    ptsToU64 (strPtr + 16#64) .full 0#64 ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ (pa sa : Nat) (fmtBytes : List (BitVec 8)),
      ⌜rb'.x0.truncate 32 = 0#32 ∧
        physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ProtocolAddressOwn block addrPtr dqAddr nameBytes dev32 ∗
      ptsToUninit fmtPtr 24 ∗
      RustVecU8Own block strPtr .full fmtBytes ∗
      heap pa sa

@[simp] theorem protocolAddressFmtSpec_frameX16 (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ap fp sp vp : BitVec 64) (dq : Dfrac) (nb : List (BitVec 8)) (dv : BitVec 32)
    (pa sa pn sln sn : Nat) :
    (protocolAddressFmtSpec pl heap block ap fp sp vp dq nb dv pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem protocolAddressFmtSpec_frameX30 (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ap fp sp vp : BitVec 64) (dq : Dfrac) (nb : List (BitVec 8)) (dv : BitVec 32)
    (pa sa pn sln sn : Nat) :
    (protocolAddressFmtSpec pl heap block ap fp sp vp dq nb dv pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

structure CliStoresSpqrOps where
  sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)
  sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))
  sessDeserBounded : List (BitVec 8) → Prop
  sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop
  spqrSendTerminates : List (BitVec 8) → List (BitVec 8) → Prop
  otrPqrValid : List (BitVec 8) → Prop
  sessPollPhys : Nat
  sessPollSlots : Nat
  spkPollPhys : Nat
  spkPollSlots : Nat
  kpkPollPhys : Nat
  kpkPollSlots : Nat
  keyPollPhys : Nat
  keyPollSlots : Nat
  pollPhys : Nat
  pollSlots : Nat
  pollStack : Nat
  otrPhys : Nat → Nat
  otrSlots : Nat → Nat
  otrStack : Nat

structure CliExtStoresSpqr (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortPre : SepProp) : Prop where
  runtime : RuntimeSatisfiesModule pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  wire : WireSatisfiesModule pl
  wireCtx : ctx ⊢ WireLoadedCtx pl
  decode_varint_slow_ok : ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr
        dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))
  protocol_addr_fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)
  fut_drop_noop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  vt_store_session : ctx ⊢ DynFutureVtableLoaded pl storeSessionFutVtAtom storeSessionPollAtom 32
  vt_get_id_kp : ctx ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16
  vt_get_local_reg :
    ctx ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16
  vt_save_identity : ctx ⊢ DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32
  vt_is_trusted_id :
    ctx ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32
  vt_get_identity : ctx ⊢ DynFutureVtableLoaded pl getIdentityFutVtAtom getIdentityPollAtom 24
  vt_get_spk : ctx ⊢ DynFutureVtableLoaded pl getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom 16
  vt_get_opk : ctx ⊢ DynFutureVtableLoaded pl getPreKeyFutVtAtom getPreKeyPollAtom 16
  vt_remove_opk : ctx ⊢ DynFutureVtableLoaded pl removePreKeyFutVtAtom removePreKeyPollAtom 16
  vt_get_kpk : ctx ⊢ DynFutureVtableLoaded pl getKyberPreKeyFutVtAtom getKyberPreKeyPollAtom 16
  vt_mark_kpk :
    ctx ⊢ DynFutureVtableLoaded pl markKyberPreKeyUsedFutVtAtom markKyberPreKeyUsedPollAtom 32
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  store_session_ok : ∀ s a r pa sa,
    AbiCallOk onExit (pl.symAddr storeSessionSym) ctx (storeSessionSpec m s a r pa sa)
  get_id_kp_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getIdentityKeyPairSym) ctx (getIdentityKeyPairSpec m s pa sa)
  get_local_reg_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getLocalRegistrationIdSym) ctx (getLocalRegistrationIdSpec m s pa sa)
  save_identity_ok : ∀ s a k pa sa,
    AbiCallOk onExit (pl.symAddr saveIdentitySym) ctx (saveIdentitySpec m s a k pa sa)
  is_trusted_id_ok : ∀ s a k d pa sa,
    AbiCallOk onExit (pl.symAddr isTrustedIdentitySym) ctx (isTrustedIdentitySpec m s a k d pa sa)
  get_identity_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr getIdentitySym) ctx (getIdentitySpec m s a pa sa)
  get_spk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getSignedPreKeySym) ctx (getSignedPreKeySpec m s id pa sa)
  get_opk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getPreKeySym) ctx (getPreKeySpec m s id pa sa)
  remove_opk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr removePreKeySym) ctx (removePreKeySpec m s id pa sa)
  get_kpk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getKyberPreKeySym) ctx (getKyberPreKeySpec m s id pa sa)
  mark_kpk_ok : ∀ s bk id sid pa sa,
    AbiCallOk onExit (pl.symAddr markKyberPreKeyUsedSym) ctx
      (markKyberPreKeyUsedSpec m s bk id sid pa sa)
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  poll_store_session_ok : ∀ sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa,
    AbiCallOk onExit (pl.atomAddr storeSessionPollAtom.id) ctx
      (storeSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp ap rp d1 d2 ch nm dv pr cu
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  poll_get_id_kp_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  poll_get_local_reg_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_save_identity_ok : ∀ sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_is_trusted_id_ok : ∀ sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_identity_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityPollAtom.id) ctx
      (getIdentityPollSpec m sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_spk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.spkPollPhys sops.spkPollSlots sops.pollStack)
  poll_get_opk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  poll_remove_opk_ok : ∀ sr fp sp id d1 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sr fp sp id d1 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_kpk_ok : ∀ sr fp sp id d1 d2 d3 e c1 c2 pa sa,
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2
        pa sa sops.kpkPollPhys sops.kpkPollSlots sops.pollStack)
  poll_mark_kpk_ok : ∀ sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa,
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sr fp sp bp id sid d1 d2 e c1 c2 bk
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  otr_encrypt_coins_ok : ∀ sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa,
    OtrValidAddrs m.Block lap rap sa_opt ao →
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K sops.otrPqrValid sops.spqrSendTerminates m.Heap m.Block
        sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape
        pa sa (sops.otrPhys pt.length) (sops.otrSlots pt.length) sops.otrStack)
  otr_encrypt_coins_stuck :
    ∀ rb sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa cap,
      rb.sp.toNat % 16 = 0 → sops.otrStack ≤ cap →
      rb.x0 = sr → rb.x1 = sfp →
      rb.x2 = ptp → rb.x3 = BitVec.ofNat 64 pt.length →
      rb.x4 = lap → rb.x5 = rap →
      sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 →
      sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
      ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 → otr.pqrState.length ≤ 300000 →
      sops.otrPqrValid otr.pqrState →
      ¬ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
      sops.otrPhys pt.length ≤ pa → sops.otrSlots pt.length ≤ sa →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sr 120 ∗ OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
          ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
          CliHwStorageInv pl ∗ m.Heap pa sa)
        (SampleNttStuckPost pl)
  otr_encrypt_coins_panic :
    ∀ rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap,
      OtrValidAddrs m.Block lap rap sa_opt ao →
      rb.sp.toNat % 16 = 0 → sops.otrStack ≤ cap →
      rb.x0 = sr → rb.x1 = sfp →
      rb.x2 = ptp → rb.x3 = BitVec.ofNat 64 pt.length →
      rb.x4 = lap → rb.x5 = rap →
      sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 →
      sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
      ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 → otr.pqrState.length ≤ 300000 →
      sops.otrPqrValid otr.pqrState →
      sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
      (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧
          otr.senderChainKey.index = BitVec.allOnes 32)) →
      sops.otrPhys pt.length ≤ pa → sops.otrSlots pt.length ≤ sa →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sr 120 ∗ OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
          ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
          CliHwStorageInv pl ∗ m.Heap pa sa ∗ abortPre)
        (fun _ => ⌜False⌝)
  spqr_recv_panic :
    ∀ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap,
      rb.sp.toNat % 16 = 0 → pops.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x30 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → pops.trPqrValid stBs → msgBs.length ≤ 2097152 →
      (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true →
      pops.spqrRecvTerminates stBs msgBs →
      pops.spqrRecvPhys ≤ pa → pops.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
          RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)
        (fun _ => ⌜False⌝)

end LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
