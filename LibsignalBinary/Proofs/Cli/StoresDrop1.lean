/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.ABI.FrameAuto
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresDrop11Decomp
import GeneratedLean.VDec.CliV5StoresDrop12Decomp

/-!
# `libsignal_cli` `Stores` / `Drop` Layouts & Error/Waker `drop_glue` (`Cli.StoresDrop1`)

Defines `DirEntrySliceOwn`, `DirOwn`, `IdentityFilesOwn`, `StoresState`,
`StoresOwn`, and `PreKeySignalMessageOwn` (`rfl`-aligned with `Cli.ExtDepsTypes`), together with
`0-sorry` `AbiCallOk` contracts for `drop_glue<get_identity::{closure#0}>` (`1i`),
`drop_glue<prost::DecodeError>` (`41i`),
and `drop_glue<SignalProtocolError>` (`cli` & `handshake` `46i` instances) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDrop1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails
  Reaches ReachesAt regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add ptsTo_uninit_of_full sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  emp_sepConj sepConj_mono_left sepConj_mono_right bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noRelocs atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (SymId Val W envGet envGetList wpBlockTerm wpOps wpTerm)
open ProofLib.Core.V5 (MidFn MidProg progArch)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_add arm64ProgLinked_empty arm64ProgLinked_single
  wpProgOps_call_ext_gpr0_bupd wpProgTerm_tailCall_ext_gpr0_bupd
)
open GeneratedLean.VDec.CliV5StoresDrop11Decomp (
  cliStoresDrop11_ccTable cliStoresDrop11_l2 cliStoresDrop11_lowerSound
)
open GeneratedLean.VDec.CliV5StoresDrop12Decomp (
  cliStoresDrop12_ccTable cliStoresDrop12_hints cliStoresDrop12_l2 cliStoresDrop12_lowerSoundWith
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt
  SignalMessageOwn ProstStackEntry prostStackEntryBytes prostStackBytes ProstStackBufOwn
  ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
  libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLE0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLEs0_0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLE0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLEs0_0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
)

abbrev cliDropGlueGetIdentityClosureAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom
abbrev cliDropGlueSessionFilesAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom
abbrev cliDropGlueIdentityFilesAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom
abbrev cliDropGlueStoresAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom
abbrev cliDropGlueKemKeyPairAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDropGlueSpeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDropGlueSpeJtAtom :=
  libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
abbrev handshakeDropGlueSpeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
abbrev handshakeDropGlueSpeJtAtom :=
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
abbrev cliDropGlueSignalMessageAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDropGluePreKeySignalMessageAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDropGlueDecodeErrorAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDropGlueKyberPreKeyRecordAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDropGluePreKeyRecordAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom
abbrev ratchetNoopCloneAtom :=
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLE0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
abbrev ratchetNoopWakeAtom :=
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLEs0_0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
abbrev handshakeNoopCloneAtom :=
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLE0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
abbrev handshakeNoopWakeAtom :=
  rNvYNCNvNvMNtNtCs2kXltWtc1W_4core4task4wakeNtB9_8RawWaker4NOOP6VTABLEs0_0INtNtNtBd_3ops8function6FnOnceTPuEE9call_onceCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

/-! ## 1. `PreKeySignalMessage` (248B), `Dir` (40B), & `Stores` (320B) Ownership Predicates -/

/-- `8`-byte `Option<PreKeyId>` (`0#32` + `4` B tail when `None`; `1#32` at `+0`, `id` at `+4`). -/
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

/-- `24`-byte `Option<KyberPayload>` (`None` stores `0#64` at `+0x00` + `16` B tail; `Some kp` stores
`ciphertext: Box<[u8]>` at `+0x00..+0x10`, `pre_key_id: u32` at `+0x10..+0x14`, and `4` B pad). -/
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

/-- `248 = 0xf8`-byte `PreKeySignalMessage` (`rfl`-aligned with `Cli.ExtDepsTypes`). -/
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

/-- Contiguous slice of `48`-byte `(String, Vec<u8>)` entries in `Dir.changed`
(`rfl`-aligned with `Cli.ExtDepsTypes.DirEntrySliceOwn`). -/
@[expose] def DirEntrySliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List (List (BitVec 8) × List (BitVec 8)) → SepProp
  | [] => emp
  | (k, v) :: rest =>
    RustVecU8Own block basePtr dq k ∗
    RustVecU8Own block (basePtr + 24#64) dq v ∗
    DirEntrySliceOwn block (basePtr + 48#64) dq rest

/-- `40`-byte `stores::Dir` (`changed: Vec<(String, Vec<u8>)> @ +0x00..+0x18`,
`path: &'static str @ +0x18..+0x28`, `rfl`-aligned with `Cli.ExtDepsTypes.DirOwn`). -/
@[expose] def DirOwn (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 40 ≤ 2 ^ 64 ∧
      changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) dq bufPtr ∗
    ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 changed.length) ∗
    ptsToU64 (ptr + 24#64) dq pathPtr ∗
    ptsToU64 (ptr + 32#64) dq (BitVec.ofNat 64 pathLen) ∗
    (if cap = 0 then emp
     else DirEntrySliceOwn block bufPtr dq changed ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length))
            (48 * (cap - changed.length)) ∗
          block bufPtr (48 * cap)
        else emp))

/-- `80`-byte `IdentityFiles` (`own: Dir @ +0x00`, `peers: Dir @ +0x28`) / `KyberPreKeyFiles`
(`one_time: Dir @ +0x00`, `last_resort: Dir @ +0x28`). -/
@[expose] def IdentityFilesOwn (block : BitVec 64 → Nat → SepProp)
    (ptr p0 : BitVec 64) (l0 : Nat) (p1 : BitVec 64) (l1 : Nat) (dq : Dfrac)
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  ⌜ptr.toNat + 80 ≤ 2 ^ 64⌝ ∗
  DirOwn block ptr p0 l0 dq ch0 ∗
  DirOwn block (ptr + 40#64) p1 l1 dq ch1

/-- In-memory `changed` lists of the 8 `Dir`s inside `Stores` (`320` B). -/
structure StoresState where
  identityOwn : List (List (BitVec 8) × List (BitVec 8)) := []
  identityPeers : List (List (BitVec 8) × List (BitVec 8)) := []
  signed : List (List (BitVec 8) × List (BitVec 8)) := []
  kyberOneTime : List (List (BitVec 8) × List (BitVec 8)) := []
  kyberLastResort : List (List (BitVec 8) × List (BitVec 8)) := []
  oneTime : List (List (BitVec 8) × List (BitVec 8)) := []
  sessions : List (List (BitVec 8) × List (BitVec 8)) := []
  pubDir : List (List (BitVec 8) × List (BitVec 8)) := []

/-- `320 = 0x140`-byte `stores::Stores` (`rfl`-aligned with `Cli.ExtDepsTypes.StoresOwn`). -/
@[expose] def StoresOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : StoresState) : SepProp :=
  ⌜ptr.toNat + 320 ≤ 2 ^ 64⌝ ∗
  DirOwn block ptr 1#64 0 dq st.identityOwn ∗
  DirOwn block (ptr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dq st.identityPeers ∗
  DirOwn block (ptr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dq st.signed ∗
  DirOwn block (ptr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dq st.kyberOneTime ∗
  DirOwn block (ptr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dq st.kyberLastResort ∗
  DirOwn block (ptr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dq st.oneTime ∗
  DirOwn block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 dq st.sessions ∗
  DirOwn block (ptr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 dq st.pubDir

/-! ## 2. Static Placement & Loaded Context (`CliStoresDropPlacement`, `CliStoresDropLoadedCtx`) -/

structure CliStoresDropPlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl := by exact {}
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl

@[expose] def CliStoresDropLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded cliDropGlueGetIdentityClosureAtom pl ∗
  CodeAtomLoaded cliDropGlueSessionFilesAtom pl ∗
  CodeAtomLoaded cliDropGlueIdentityFilesAtom pl ∗
  CodeAtomLoaded cliDropGlueStoresAtom pl ∗
  CodeAtomLoaded cliDropGlueKemKeyPairAtom pl ∗
  CodeAtomLoaded cliDropGlueSpeAtom pl ∗
  CodeAtomLoaded handshakeDropGlueSpeAtom pl ∗
  CodeAtomLoaded cliDropGlueSignalMessageAtom pl ∗
  CodeAtomLoaded cliDropGluePreKeySignalMessageAtom pl ∗
  CodeAtomLoaded cliDropGlueDecodeErrorAtom pl ∗
  CodeAtomLoaded cliDropGlueKyberPreKeyRecordAtom pl ∗
  CodeAtomLoaded cliDropGluePreKeyRecordAtom pl ∗
  CodeAtomLoaded ratchetNoopCloneAtom pl ∗
  CodeAtomLoaded ratchetNoopWakeAtom pl ∗
  CodeAtomLoaded handshakeNoopCloneAtom pl ∗
  CodeAtomLoaded handshakeNoopWakeAtom pl ∗
  RODataAtomLoaded cliDropGlueSpeJtAtom pl ∗
  RODataAtomLoaded handshakeDropGlueSpeJtAtom pl

set_option synthInstance.maxSize 512 in
instance instSepPersistentCliStoresDropLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliStoresDropLoadedCtx pl) := by
  unfold CliStoresDropLoadedCtx; infer_instance

/-! ## 3. Shared Deallocation, Uninit-Reclamation, & Tail-Call Helpers -/

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames freeBlockNoRefundSpec

theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem pure_eq_true {P : Prop} (h : P) : (⌜P⌝ : SepProp) = ⌜True⌝ :=
  congrArg AtomSep.pure (propext ⟨fun _ => trivial, fun _ => h⟩)

theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ Frame) (hstep : ReachesAt onExit pc nextPc A Q)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)

theorem reaches_finish_tail_dealloc_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec heap block ptr req pa sa freeSN))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : freeSN ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, freeBlockNoRefundSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

theorem reaches_finish_tail_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hpl : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : m.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ m.Heap pa sa)) :=
  reaches_finish_tail_dealloc_gen m.Heap m.Block m.freeStackNeed rb0 rb1 ptr req pa sa stackCap
    (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm) hsp0 hcap hx30 hcs01 hpre hframe

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat)
    (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs))
      (bupd_frame_r _ R))) hk

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
    rw [show (leBytes64 w1).length = 8 by simp, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h
    exact h.symm
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0)
      (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp)
    rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  rw [h16, h24]
  exact (show (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 by simp) ▸
    ptsTo_uninit_of_full p _

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2))
      (bupd_frame_r _ R))) hk

theorem uninit_of_pair16 (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢ |==> ptsToUninit p 16 := by
  have h16 : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) (by simp)
    rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  rw [h16]; exact (show (leBytes64 w0 ++ leBytes64 w1).length = 16 by simp) ▸ ptsTo_uninit_of_full p _

theorem reaches_forget_pair16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_pair16 p w0 w1))
      (bupd_frame_r _ R))) hk

theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_)
  refine reaches_merge_uninit bufPtr bs.length (cap - bs.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rwa [show bs.length + (cap - bs.length) = cap by omega]

theorem reaches_forget_niche_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {tail : List (BitVec 8)} (p w0 : BitVec 64) (n : Nat)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (htail : tail.length + 8 = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) (hn : n ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc P post := by
  have heq : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w0 ++ tail) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail) (by simp; omega)
    rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [heq]; exact Entails.rfl))
    (reaches_forget_ptsTo p n Entails.rfl (by simp; omega) hk)

theorem reaches_forget_u32_pad4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (idx : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post := by
  have heq : (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) =
      ptsTo p .full (leBytes32 idx ++ pad) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 idx) (bs2 := pad) (by simp [hpad])
    rw [show (leBytes32 idx).length = 4 by simp] at h; exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [heq]; exact Entails.rfl))
    (reaches_forget_ptsTo p 8 Entails.rfl (by simp [hpad]) hk)

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

theorem ofNat64_eq_one_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 1#64) = true ↔ n = 1 := by
  simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h1 => h1 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, show (1#64 : BitVec 64).toNat = 1 from rfl] at ht

theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : 1#64 ≤ BitVec.ofNat 64 n := by rw [BitVec.le_def, htn]; exact h1
  rw [BitVec.toNat_sub_of_le hle, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

@[expose] def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } rb

@[expose] def CsAboveX19 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb

/-! ## 4. `drop_glue<get_identity::{closure#0}>` (`1i`) & `RawWaker::NOOP::VTABLE` Closures -/

@[expose] def noopRetSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames noopRetSpec

theorem drop_glue_get_identity_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueGetIdentityClosureAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded cliDropGlueGetIdentityClosureAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noRelocs rfl)
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr cliDropGlueGetIdentityClosureAtom.id
  let ext := Arm64EnvCtx.empty symAddr cliStoresDrop11_ccTable
  let P := MidProg.add MidProg.empty 0 { fn := cliStoresDrop11_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single (arm64ExtSound_empty symAddr _ _) rfl fun envCtx _ _ _ _ =>
      cliStoresDrop11_lowerSound onExit pl ctx envCtx hcode hven
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0) (nArgs := 0) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases List.eq_nil_of_length_eq_zero hlen with rfl
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps
  dsimp only [matchGprList]; sep_cancel

/-! ## 5. `drop_glue<prost::error::DecodeError>` (`cliDropGlueDecodeErrorAtom`, `41i`) -/

private theorem prostStackBytes_len : ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl
  | e :: es => by
    simp only [prostStackBytes, prostStackEntryBytes, List.length_append, List.length_cons,
      AtomSep.length_leBytes64, prostStackBytes_len es]; omega

private theorem speTag_cond_false {k : Nat} (hk : k < 11) :
    ((11#64 : BitVec 64).ule
      (if (speTagBaseWord + BitVec.ofNat 64 k).slt 0#64 = true then
        speTagBaseWord + BitVec.ofNat 64 k ^^^ 9223372036854775808#64
      else 11#64)) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | n + 11 => omega

private theorem uninit_of_decodeErrorBox72 (x0 stackPtr tag : BitVec 64) (cap len : Nat)
    (tail40 : List (BitVec 8)) (htail : tail40.length = 40) :
    (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full stackPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 len) ∗
      ptsToU64 (x0 + 24#64) .full tag ∗ ptsTo (x0 + 32#64) .full tail40) ⊢ |==> ptsToUninit x0 72 := by
  have h48 : (ptsToU64 (x0 + 24#64) .full tag ∗ ptsTo (x0 + 32#64) .full tail40) ⊢
      |==> ptsToUninit (x0 + 24#64) 48 := by
    have h := ptsTo_append (addr := x0 + 24#64) (dq := .full) (bs1 := leBytes64 tag) (bs2 := tail40) (by simp [htail])
    rw [show (leBytes64 tag).length = 8 by simp, show (x0 + 24#64) + 8#64 = x0 + 32#64 by bv_omega] at h
    dsimp only [ptsToU64]; rw [← h]
    exact (show (leBytes64 tag ++ tail40).length = 48 by simp [htail]) ▸ ptsTo_uninit_of_full _ _
  refine Entails.trans (by sep_perm)
    (Entails.trans (AtomSep.bupd_sep_pair
      (uninit_of_vecHdr24 x0 (BitVec.ofNat 64 cap) stackPtr (BitVec.ofNat 64 len)) h48) (AtomSep.bupd_mono ?_))
  rw [← ptsToUninit_add (addr := x0) (m := 24) (n := 48) (by decide)]; exact Entails.rfl

private theorem uninit_of_prostStackBuf (stackPtr : BitVec 64) (cap : Nat) (es : List ProstStackEntry)
    (hle : es.length ≤ cap) (hbnd : 32 * cap ≤ 2 ^ 64) :
    (ptsTo stackPtr .full (prostStackBytes es) ∗
      ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length)) ⊢
      |==> ptsToUninit stackPtr (32 * cap) := by
  refine Entails.trans (sepConj_mono_left _ (prostStackBytes_len es ▸ ptsTo_uninit_of_full stackPtr _))
    (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  rw [← ptsToUninit_add (addr := stackPtr) (m := 32 * es.length) (n := 32 * cap - 32 * es.length) (by omega),
    show 32 * es.length + (32 * cap - 32 * es.length) = 32 * cap by omega]; exact Entails.rfl

private theorem lsl5_mul32 {cap : Nat} (h : 32 * cap ≤ MAX_MALLOC_REQ) :
    BitVec.ofNat 64 cap <<< 5 = BitVec.ofNat 64 (32 * cap) := by
  have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heap pa sa
  post := fun _ _ => heap pa sa

private def freeAnyPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 64) → SepProp
  | [ptr, sz, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ block ptr sz.toNat ∗ heap pa sa
  | _ => ⌜False⌝

private theorem dealloc_any_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m.Heap m.Block pa sa m.freeStackNeed) := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre (by dsimp only [freeAnyNoRefundSpec, freeBlockNoRefundSpec]; sep_frame)
    (dealloc_no_refund_in_runtime_ctx m rb.x0 rb.x1.toNat pa sa hpl hrt hm rb cap hsp hcap)

@[expose] def dropGlueDecodeErrorInnerSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = boxPtr ∧ ProstKindNonOwning kindBytes⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

theorem cli_drop_glue_decode_error_inner_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded cliDropGlueDecodeErrorAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id) ctx
      (dropGlueDecodeErrorInnerSpec m.Heap m.Block boxPtr kindBytes cap es
        physAvail slotsAvail m.freeStackNeed) := by
  have hven : ctx ⊢ AtomVeneersLoaded cliDropGlueDecodeErrorAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers cliDropGlueDecodeErrorAtom.id))
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr rustDeallocSym
    | _ => pl.atomAddr cliDropGlueDecodeErrorAtom.id
  let stackOf : SymId → Nat
    | 0 => m.freeStackNeed
    | _ => 32 + m.freeStackNeed
  let deallocSpec := mkV4GprSpec 1 3 0 (freeAnyPre m.Heap m.Block physAvail slotsAvail)
    (fun _ _ => m.Heap physAvail slotsAvail)
  let ext := (Arm64EnvCtx.empty symAddr cliStoresDrop12_ccTable).withCall 0 1 deallocSpec
  let mf : MidFn :=
    { fn := cliStoresDrop12_l2, cc := 0
      abPred := FrameChunksAbLayout cliStoresDrop12_hints.frameSize cliStoresDrop12_hints.chunks }
  let P := MidProg.add MidProg.empty 1 mf
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr _ stackOf) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (dealloc_any_no_refund_in_runtime_ctx m physAvail slotsAvail hpl hrt hm)
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => by
      refine cliStoresDrop12_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed (fun _ => m.freeStackNeed)
        hcode hven (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hmem hcc hsig hcall => ?_
      simp only [cliStoresDrop12_hints, List.mem_singleton] at hmem; subst hmem
      refine ⟨rfl, ?_⟩
      have hfn := hCalls 0 1 calleeCc sig spec hcc hsig hcall
      dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] at hfn
      simpa only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
        rustDeallocSym, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] using hfn
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun | [x0] => ⌜x0 = boxPtr ∧ ProstKindNonOwning kindBytes⌝ ∗
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes cap es ∗ m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun _ _ => m.Heap physAvail slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  rw [AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0, hkind48, k, hk11, htake8⟩ => ?_
  subst hx0
  have hsplit_kind : ptsTo (x0 + 24#64) .full kindBytes =
      (ptsToU64 (x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗
       ptsTo (x0 + 32#64) .full (kindBytes.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 kindBytes, htake8]
    have h := ptsTo_append (addr := x0 + 24#64) (dq := .full)
      (bs1 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)) (bs2 := kindBytes.drop 8) (by simp [hkind48])
    rwa [show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)).length = 8 by simp,
      show (x0 + 24#64) + 8#64 = x0 + 32#64 by bv_omega] at h
  dsimp only [ProstDecodeErrorInnerOwn]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, AtomSep.sepConj_assoc]
  refine AtomSep.sepExists_elim fun stackPtr => ?_
  rw [AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0ne, _, _, _⟩ => ?_
  rw [hsplit_kind]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps_block
  rw [speTag_cond_false hk11]; simp only [Bool.false_eq_true, ↓reduceIte]
  let boxRes := ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full stackPtr ∗
    ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsToU64 (x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗
    ptsTo (x0 + 32#64) .full (kindBytes.drop 8)
  have htail : (boxRes ∗ m.Block x0 72 ∗ m.Heap physAvail slotsAvail) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o)) .erased ext {}
        cliStoresDrop12_l2 ab
        (fun rets => matchGprList 0 rets fun _ => m.Heap physAvail slotsAvail)
        (fun rets => matchGprList 0 rets fun _ => m.Heap physAvail slotsAvail)
        (fun o _ => onExit o) 3 [.int .w64 x0] := by
    prog_steps_block
    refine wpProgTerm_tailCall_ext_gpr0_bupd (F := emp) (xs := [x0, 72#64, 8#64]) rfl
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_
      (by dsimp only [matchGprList]; sep_cancel)
    dsimp only [freeAnyPre, BitVec.toNat_ofNat]
    refine Entails.trans
      (sepConj_mono_left _ (uninit_of_decodeErrorBox72 x0 stackPtr _ cap es.length _ (by simp [hkind48]))) ?_
    refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    rw [pure_eq_true hx0ne]; sep_frame
  prog_steps_block
  by_cases hcap_pos : 0 < cap
  · dsimp only [ProstStackBufOwn]; simp only [hcap_pos, ↓reduceIte, AtomSep.sepConj_assoc]
    refine Entails.trans (by dsimp only [boxRes]; sep_perm :
        _ ⊢ ⌜es.length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ ∧ stackPtr ≠ 0#64 ∧
              stackPtr.toNat % 16 = 0 ∧ stackPtr.toNat + 32 * cap ≤ USER_VA_LIMIT ∧
              stackPtr.toNat + 32 * cap ≤ 2 ^ 64⌝ ∗
            (boxRes ∗ m.Block x0 72 ∗ ptsTo stackPtr .full (prostStackBytes es) ∗
              ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length) ∗
              m.Block stackPtr (32 * cap) ∗ m.Heap physAvail slotsAvail)) ?_
    refine pure_sepConj_elim_left fun ⟨hesCap, h32Max, hstNe, _, _, hstBnd⟩ => ?_
    have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
    have hc_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
    simp only [hc_ne0, Bool.false_eq_true, ↓reduceIte]
    dsimp only [boxRes]; prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (F := boxRes ∗ m.Block x0 72)
      (xs := [stackPtr, BitVec.ofNat 64 (32 * cap), 8#64]) rfl
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (by simp [envGetList, lsl5_mul32 h32Max]) rfl ?_ ?_
    · dsimp only [freeAnyPre]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine Entails.trans (by dsimp only [boxRes]; sep_perm :
          _ ⊢ (ptsTo stackPtr .full (prostStackBytes es) ∗
                ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length)) ∗
              (m.Block stackPtr (32 * cap) ∗ m.Heap physAvail slotsAvail ∗ (boxRes ∗ m.Block x0 72))) ?_
      refine Entails.trans
        (sepConj_mono_left _ (uninit_of_prostStackBuf stackPtr cap es hesCap (by omega))) ?_
      refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      rw [pure_eq_true hstNe]; sep_frame
    · dsimp only [wpOps, wpTerm, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      exact Entails.trans (by sep_perm) htail
  · have hc0 : cap = 0 := by omega
    subst hc0; dsimp only [ProstStackBufOwn]; simp only [Nat.lt_irrefl, ↓reduceIte]
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
    exact Entails.trans (by dsimp only [boxRes]; sep_cancel) htail

theorem cli_drop_glue_decode_error_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id) ctx
      (dropGlueDecodeErrorInnerSpec m.Heap m.Block boxPtr kindBytes cap es
        physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_decode_error_inner_of_code m boxPtr kindBytes cap es physAvail slotsAvail hpl
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)) hrt hm

@[expose] def dropGlueDecodeErrorBoxSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64)
    (maxStackCap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = boxPtr⌝ ∗ ProstDecodeErrorBoxOwn block maxStackCap boxPtr ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames dropGlueDecodeErrorBoxSpec

theorem cli_drop_glue_decode_error_box_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDropGlueDecodeErrorAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id) ctx
      (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueDecodeErrorBoxSpec]
  refine Reaches.mono_pre (by
      dsimp only [ProstDecodeErrorBoxOwn]
      simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => by sep_perm :
      _ ⊢ ∃ₛ kindBytes, ∃ₛ cap, ∃ₛ es,
        ⌜rb0.x0 = boxPtr⌝ ∗ ⌜ProstKindNonOwning kindBytes ∧ cap ≤ maxStackCap⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes cap es ∗ m.Heap physAvail slotsAvail)) ?_
  refine AtomSep.Reaches.exists_left fun kindBytes => AtomSep.Reaches.exists_left fun cap =>
    AtomSep.Reaches.exists_left fun es => AtomSep.Reaches.pure_left fun hbox =>
    AtomSep.Reaches.pure_left fun ⟨hkind, _⟩ => ?_
  have hcall := cli_drop_glue_decode_error_inner_of_code m boxPtr kindBytes cap es
    physAvail slotsAvail hpl hcode hrt hm rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueDecodeErrorInnerSpec] at hcall
  rw [pure_eq_true ⟨hbox, hkind⟩] at hcall
  exact Reaches.mono_pre (by sep_frame) hcall

theorem cli_drop_glue_decode_error_box_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id) ctx
      (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_decode_error_box_of_code m boxPtr maxStackCap physAvail slotsAvail hpl
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Cli.StoresDrop1
