/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Sibling `Stores` Async Trait & Synchronous `poll` `AbiSpec`s (`Cli.ExtDepsStoresSpecs`)

`AbiSpec` contracts and `@[simp] FrameX16/FrameX30` lemmas for all 12 `Stores` async trait methods
and all 12 `{closure#0}` synchronous `Future::poll` functions invoked via `poll_once` in
`Cli/Handshake*.lean` and `Cli/Ratchet*.lean` (`rfl`-aligned with `Cli.StoresSessionPreKey*`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac AbiSpec ptsToUninit fdCredit fsEntries
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PublicKeyAt IdentityKeyAt SessionRecordRawOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes addressTextBytes
  CliAddressRef PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityFutVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  loadSessionFutVtAtom storeSessionFutVtAtom getSignedPreKeyFutVtAtom
  getPreKeyFutVtAtom removePreKeyFutVtAtom getKyberPreKeyFutVtAtom
  markKyberPreKeyUsedFutVtAtom
  dirUpsert DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded
  regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
  evalLoadSession evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
  evalGetSignedPreKey evalGetPreKey evalGetKyberPreKey evalMarkKyberUsed
  PollReadyIdentityKeyPairResultOwn PollReadyPreKeyResultOwn
  PollReadySignedPreKeyResultOwn LoadSessionPollResultOwn
  PollReadyBoolResultOwn PollReadyU32ResultOwn PollReadyOptIkResultOwn
  BoxedFuture16SelfOwn BoxedFuture16IdOwn BoxedFuture24AddrOwn
  BoxedFuture32Ptr3Own BoxedFuture32TrustOwn BoxedFuture32MarkKyberOwn
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)

/-! ## 1. Async Trait-Method `Box::new(Future)` `AbiSpec`s -/

@[expose] def boxed16SelfTraitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vtAtom : ObjDataAtom) (selfPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 32 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr vtAtom.id⌝ ∗
    BoxedFuture16SelfOwn m.Block rb'.x0 selfPtr 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)

@[expose] def boxed16IdTraitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vtAtom : ObjDataAtom) (selfPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 32 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = id ∧
      mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr vtAtom.id⌝ ∗
    BoxedFuture16IdOwn m.Block rb'.x0 selfPtr id 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)

@[expose] def boxed24AddrTraitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vtAtom : ObjDataAtom) (selfPtr addrPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 32 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = addrPtr ∧
      mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr vtAtom.id⌝ ∗
    BoxedFuture24AddrOwn m.Block rb'.x0 selfPtr addrPtr 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)

@[expose] def boxed32Ptr3TraitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vtAtom : ObjDataAtom) (selfPtr addrPtr arg2Ptr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = addrPtr ∧ rb.x2 = arg2Ptr ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr vtAtom.id⌝ ∗
    BoxedFuture32Ptr3Own m.Block rb'.x0 selfPtr addrPtr arg2Ptr 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)

@[expose] def isTrustedIdentitySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = addrPtr ∧ rb.x2 = keyPtr ∧ rb.x3.truncate 8 = dir ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr isTrustedIdentityFutVtAtom.id⌝ ∗
    BoxedFuture32TrustOwn m.Block rb'.x0 selfPtr addrPtr keyPtr dir 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)

@[expose] def markKyberPreKeyUsedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = id ∧ rb.x2.truncate 32 = signedId ∧
      rb.x3 = baseKeyPtr ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr markKyberPreKeyUsedFutVtAtom.id⌝ ∗
    BoxedFuture32MarkKyberOwn m.Block rb'.x0 selfPtr baseKeyPtr id signedId 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)

abbrev loadSessionSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed24AddrTraitSpec m loadSessionFutVtAtom
abbrev storeSessionSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed32Ptr3TraitSpec m storeSessionFutVtAtom
abbrev getIdentityKeyPairSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed16SelfTraitSpec m getIdentityKeyPairFutVtAtom
abbrev getLocalRegistrationIdSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed16SelfTraitSpec m getLocalRegistrationIdFutVtAtom
abbrev saveIdentitySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed32Ptr3TraitSpec m saveIdentityFutVtAtom
abbrev getIdentitySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed24AddrTraitSpec m getIdentityFutVtAtom
abbrev getSignedPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed16IdTraitSpec m getSignedPreKeyFutVtAtom
abbrev getPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed16IdTraitSpec m getPreKeyFutVtAtom
abbrev removePreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed16IdTraitSpec m removePreKeyFutVtAtom
abbrev getKyberPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxed16IdTraitSpec m getKyberPreKeyFutVtAtom

@[simp] theorem boxed16SelfTraitSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s : BitVec 64) (pa sa : Nat) :
    (boxed16SelfTraitSpec m vt s pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed16SelfTraitSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s : BitVec 64) (pa sa : Nat) :
    (boxed16SelfTraitSpec m vt s pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed16IdTraitSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (boxed16IdTraitSpec m vt s id pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed16IdTraitSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (boxed16IdTraitSpec m vt s id pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed24AddrTraitSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s a : BitVec 64) (pa sa : Nat) :
    (boxed24AddrTraitSpec m vt s a pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed24AddrTraitSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s a : BitVec 64) (pa sa : Nat) :
    (boxed24AddrTraitSpec m vt s a pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed32Ptr3TraitSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s a b : BitVec 64) (pa sa : Nat) :
    (boxed32Ptr3TraitSpec m vt s a b pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem boxed32Ptr3TraitSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vt : ObjDataAtom) (s a b : BitVec 64) (pa sa : Nat) :
    (boxed32Ptr3TraitSpec m vt s a b pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem isTrustedIdentitySpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s a k : BitVec 64) (d : BitVec 8) (pa sa : Nat) :
    (isTrustedIdentitySpec m s a k d pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem isTrustedIdentitySpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s a k : BitVec 64) (d : BitVec 8) (pa sa : Nat) :
    (isTrustedIdentitySpec m s a k d pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem markKyberPreKeyUsedSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s bk : BitVec 64) (id sid : BitVec 32) (pa sa : Nat) :
    (markKyberPreKeyUsedSpec m s bk id sid pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem markKyberPreKeyUsedSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s bk : BitVec 64) (id sid : BitVec 32) (pa sa : Nat) :
    (markKyberPreKeyUsedSpec m s bk id sid pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Synchronous `{closure#0}` `Future::poll` `AbiSpec`s -/

@[expose] def loadSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sretPtr futPtr selfPtr addrPtr : BitVec 64) (dqDir dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 368 ≤ 2 ^ 64 ∧
      nameBytes.length ≤ 8180 ∧
      DirValidRead entries sessionsDirBytes changed (addressTextBytes nameBytes devId) ∧
      (∀ bs, dirGetOpt entries sessionsDirBytes changed (addressTextBytes nameBytes devId) = some bs →
        bs ≠ [] → sessDeserBounded bs) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 368 ∗
    BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 0#8 ∗
    DirOwn m.Block selfPtr (pl.atomAddr cst8Atom.id) 8 dqDir changed ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      LoadSessionPollResultOwn m.Block sretPtr
        (evalLoadSession sessDec entries changed nameBytes devId) ∗
      BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 1#8 ∗
      DirOwn m.Block selfPtr (pl.atomAddr cst8Atom.id) 8 dqDir changed ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def storeSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr futPtr selfPtr addrPtr recPtr : BitVec 64) (dqAddr dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      nameBytes.length ≤ 8180 ∧ changed.length ≤ 64 ∧ sessSerBounded prev curr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr recPtr 0#8 ∗
    DirOwn m.Block selfPtr (pl.atomAddr cst8Atom.id) 8 .full changed ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match sessEnc prev curr with
       | some serBs =>
         PollReadyUnitResultOwn m.Block sretPtr true ∗
         DirOwn m.Block selfPtr (pl.atomAddr cst8Atom.id) 8 .full
           (dirUpsert changed (addressTextBytes nameBytes devId) serBs)
       | none =>
         PollReadyUnitResultOwn m.Block sretPtr false ∗
         DirOwn m.Block selfPtr (pl.atomAddr cst8Atom.id) 8 .full changed) ∗
      BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr recPtr 1#8 ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
      m.Heap pa sa

@[expose] def getIdentityKeyPairPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      DirValidRead entries [] chOwn idKeyPairFileBytes ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyIdentityKeyPairResultOwn m.Block sretPtr (evalGetIdentityKeyPair entries chOwn) ∗
      BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
      DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def getLocalRegistrationIdPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      DirValidRead entries [] chOwn regIdFileBytes ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyU32ResultOwn m.Block sretPtr (evalGetLocalRegId entries chOwn) ∗
      BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
      DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def saveIdentityPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dqAddr dqKey dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 80 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      chPeers.length ≤ 64 ∧
      DirValidRead entries identitiesDirBytes chPeers nameBytes ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr keyPtr 0#8 ∗
    DirOwn m.Block (selfPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chPeers ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    IdentityKeyAt keyPtr dqKey ik ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match evalPeerIdentity entries chPeers nameBytes with
       | some peerOpt =>
         let replaced := match peerOpt with | some known => known != ik | none => false
         PollReadyBoolResultOwn m.Block sretPtr (some replaced) ∗
         DirOwn m.Block (selfPtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
           (dirUpsert chPeers nameBytes ik.publicKey.serialize)
       | none =>
         PollReadyBoolResultOwn m.Block sretPtr none ∗
         DirOwn m.Block (selfPtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chPeers) ∗
      BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr keyPtr 1#8 ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      IdentityKeyAt keyPtr dqKey ik ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def isTrustedIdentityPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8)
    (dqPeers dqAddr dqKey dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 80 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      DirValidRead entries identitiesDirBytes chPeers nameBytes ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture32TrustOwn m.Block futPtr selfPtr addrPtr keyPtr dir 0#8 ∗
    DirOwn m.Block (selfPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqPeers chPeers ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    IdentityKeyAt keyPtr dqKey ik ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyBoolResultOwn m.Block sretPtr
        ((evalPeerIdentity entries chPeers nameBytes).map fun peerOpt =>
          match peerOpt with | none => true | some known => known == ik) ∗
      BoxedFuture32TrustOwn m.Block futPtr selfPtr addrPtr keyPtr dir 1#8 ∗
      DirOwn m.Block (selfPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqPeers chPeers ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      IdentityKeyAt keyPtr dqKey ik ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def getIdentityPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr addrPtr : BitVec 64) (dqPeers dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 80 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      DirValidRead entries identitiesDirBytes chPeers nameBytes ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 0#8 ∗
    DirOwn m.Block (selfPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqPeers chPeers ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyOptIkResultOwn m.Block sretPtr (evalPeerIdentity entries chPeers nameBytes) ∗
      BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 1#8 ∗
      DirOwn m.Block (selfPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqPeers chPeers ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def getSignedPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      DirValidRead entries signedPreKeysDirBytes changed (decimalBytes id.toNat) ∧
      SpkFileBounded entries signedPreKeysDirBytes changed (decimalBytes id.toNat) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗
    BoxedFuture16IdOwn m.Block futPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqDir changed ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadySignedPreKeyResultOwn m.Block sretPtr (evalGetSignedPreKey entries changed id) ∗
      BoxedFuture16IdOwn m.Block futPtr selfPtr id 1#8 ∗
      DirOwn m.Block selfPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqDir changed ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def getPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      DirValidRead entries oneTimePreKeysDirBytes changed (decimalBytes id.toNat) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗
    BoxedFuture16IdOwn m.Block futPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqDir changed ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyPreKeyResultOwn m.Block sretPtr (evalGetPreKey entries changed id) ∗
      BoxedFuture16IdOwn m.Block futPtr selfPtr id 1#8 ∗
      DirOwn m.Block selfPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqDir changed ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def removePreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let fn := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      changed.length ≤ 64 ∧
      DirValidRead entries oneTimePreKeysDirBytes changed fn ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture16IdOwn m.Block futPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full changed ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let fn := decimalBytes id.toNat
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match dirGetOpt entries oneTimePreKeysDirBytes changed fn with
       | none =>
         PollReadyUnitResultOwn m.Block sretPtr false ∗
         DirOwn m.Block selfPtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full changed
       | some [] =>
         PollReadyUnitResultOwn m.Block sretPtr true ∗
         DirOwn m.Block selfPtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full changed
       | some (_ :: _) =>
         PollReadyUnitResultOwn m.Block sretPtr true ∗
         DirOwn m.Block selfPtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full
           (dirUpsert changed fn [])) ∗
      BoxedFuture16IdOwn m.Block futPtr selfPtr id 1#8 ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def getKyberPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqOt dqLr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let fn := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      DirValidRead entries oneTimeKyberDirBytes chOt fn ∧
      DirValidRead entries lastResortKyberDirBytes chLr fn ∧
      SpkFileBounded entries oneTimeKyberDirBytes chOt fn ∧
      SpkFileBounded entries lastResortKyberDirBytes chLr fn ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗
    BoxedFuture16IdOwn m.Block futPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
    DirOwn m.Block (selfPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadySignedPreKeyResultOwn m.Block sretPtr (evalGetKyberPreKey entries chOt chLr id) ∗
      BoxedFuture16IdOwn m.Block futPtr selfPtr id 1#8 ∗
      DirOwn m.Block selfPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
      DirOwn m.Block (selfPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[expose] def markKyberPreKeyUsedPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr futPtr selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32)
    (dqBk dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (baseKey : PublicKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let fn := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      chOt.length ≤ 64 ∧
      chLr.length ≤ 64 ∧
      DirValidRead entries oneTimeKyberDirBytes chOt fn ∧
      DirValidRead entries lastResortKyberDirBytes chLr (fn ++ baseKeysSuffixBytes) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture32MarkKyberOwn m.Block futPtr selfPtr baseKeyPtr id signedId 0#8 ∗
    DirOwn m.Block selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt ∗
    DirOwn m.Block (selfPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let (ok, chOt', chLr') := evalMarkKyberUsed entries chOt chLr id signedId baseKey
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyUnitResultOwn m.Block sretPtr ok ∗
      BoxedFuture32MarkKyberOwn m.Block futPtr selfPtr baseKeyPtr id signedId 1#8 ∗
      DirOwn m.Block selfPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
      DirOwn m.Block (selfPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa

@[simp] theorem loadSessionPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sd : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sdb : List (BitVec 8) → Prop)
    (sr fp sp ap : BitVec 64) (d1 d2 d3 : Dfrac) (e : FsPath → Option FsEntry)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) (dv : BitVec 8)
    (pa sa pn sln sn : Nat) :
    (loadSessionPollSpec m sd sdb sr fp sp ap d1 d2 d3 e ch nm dv pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem loadSessionPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sd : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sdb : List (BitVec 8) → Prop)
    (sr fp sp ap : BitVec 64) (d1 d2 d3 : Dfrac) (e : FsPath → Option FsEntry)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) (dv : BitVec 8)
    (pa sa pn sln sn : Nat) :
    (loadSessionPollSpec m sd sdb sr fp sp ap d1 d2 d3 e ch nm dv pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem storeSessionPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (se : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (ssb : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sr fp sp ap rp : BitVec 64) (d1 d2 : Dfrac)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) (dv : BitVec 8)
    (pr : List (List (BitVec 8))) (cu : Option ProtoSessionData) (pa sa pn sln sn : Nat) :
    (storeSessionPollSpec m se ssb sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem storeSessionPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (se : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (ssb : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sr fp sp ap rp : BitVec 64) (d1 d2 : Dfrac)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) (dv : BitVec 8)
    (pr : List (List (BitVec 8))) (cu : Option ProtoSessionData) (pa sa pn sln sn : Nat) :
    (storeSessionPollSpec m se ssb sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem getIdentityKeyPairPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem getIdentityKeyPairPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem getLocalRegistrationIdPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem getLocalRegistrationIdPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem saveIdentityPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp ap kp : BitVec 64) (d1 d2 d3 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (nm : List (BitVec 8)) (dv : BitVec 8) (ik : IdentityKey) (pa sa pn sln sn : Nat) :
    (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem saveIdentityPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp ap kp : BitVec 64) (d1 d2 d3 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (nm : List (BitVec 8)) (dv : BitVec 8) (ik : IdentityKey) (pa sa pn sln sn : Nat) :
    (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem isTrustedIdentityPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp ap kp : BitVec 64) (dr : BitVec 8)
    (d1 d2 d3 d4 : Dfrac) (e : FsPath → Option FsEntry)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) (dv : BitVec 8)
    (ik : IdentityKey) (pa sa pn sln sn : Nat) :
    (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem isTrustedIdentityPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp ap kp : BitVec 64) (dr : BitVec 8)
    (d1 d2 d3 d4 : Dfrac) (e : FsPath → Option FsEntry)
    (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) (dv : BitVec 8)
    (ik : IdentityKey) (pa sa pn sln sn : Nat) :
    (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem getIdentityPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp ap : BitVec 64) (d1 d2 d3 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (nm : List (BitVec 8)) (dv : BitVec 8) (pa sa pn sln sn : Nat) :
    (getIdentityPollSpec m sr fp sp ap d1 d2 d3 e ch nm dv pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem getIdentityPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp ap : BitVec 64) (d1 d2 d3 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (nm : List (BitVec 8)) (dv : BitVec 8) (pa sa pn sln sn : Nat) :
    (getIdentityPollSpec m sr fp sp ap d1 d2 d3 e ch nm dv pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem getSignedPreKeyPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem getSignedPreKeyPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem getPreKeyPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getPreKeyPollSpec m sr fp sp id d1 d2 e ch pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem getPreKeyPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 d2 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getPreKeyPollSpec m sr fp sp id d1 d2 e ch pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem removePreKeyPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (removePreKeyPollSpec m sr fp sp id d1 e ch pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem removePreKeyPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 : Dfrac)
    (e : FsPath → Option FsEntry) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (removePreKeyPollSpec m sr fp sp id d1 e ch pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem getKyberPreKeyPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 d2 d3 : Dfrac)
    (e : FsPath → Option FsEntry) (c1 c2 : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2 pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem getKyberPreKeyPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp : BitVec 64) (id : BitVec 32) (d1 d2 d3 : Dfrac)
    (e : FsPath → Option FsEntry) (c1 c2 : List (List (BitVec 8) × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2 pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem markKyberPreKeyUsedPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp bp : BitVec 64) (id sid : BitVec 32)
    (d1 d2 : Dfrac) (e : FsPath → Option FsEntry)
    (c1 c2 : List (List (BitVec 8) × List (BitVec 8))) (bk : PublicKey)
    (pa sa pn sln sn : Nat) :
    (markKyberPreKeyUsedPollSpec m sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem markKyberPreKeyUsedPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sr fp sp bp : BitVec 64) (id sid : BitVec 32)
    (d1 d2 : Dfrac) (e : FsPath → Option FsEntry)
    (c1 c2 : List (List (BitVec 8) × List (BitVec 8))) (bk : PublicKey)
    (pa sa pn sln sn : Nat) :
    (markKyberPreKeyUsedPollSpec m sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
