/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import

/-!
# Core Non-Mutable Ratchet/PQXDH & Session Sub-Contexts (`Protocol.RatchetCoreCtx`)

Factors the `7` rock-solid unchanged ratchet/codec code atoms of `ProtocolRatchetPqxdhCtx`
into `ProtocolRatchetCoreCtx` (zero `.rodata` atoms), and splits each mutable or
transitive-caller-prunable function together with its own exclusive `.rodata` atoms into a
focused sub-context:
- `ProtocolMkgGenCtx` (`MessageKeyGenerator::generate_keys` + `lanon_..._175`)
- `ProtocolHandshakeKeysDeriveCtx` (`HandshakeKeys::derive` + `lanon_..._362`)
- `ProtocolRootKeyCreateChainCtx` (`RootKey::create_chain` + `lanon_..._180`)
- `ProtocolPqxdhAcceptCtx` (`Pqxdh::accept` + `lanon_..._362` + `lanon_..._400`)
- `ProtocolInitBobSessionCtx` (`initialize_bob_session` + `cst16_off{470,490,4a0}`)
- `ProtocolFindRecvChainCtx` (`find_receiver_chain_{key,index}` + `cst16_off1b0`)
- `ProtocolConsumeMkCtx` (`consume_message_key` + `cst16_off{160,190}` + `lanon_..._292`)
- `ProtocolChainKeyMsgKeysCtx` (`ChainKey::message_keys`)
- `ProtocolChainKeyNextCtx` (`ChainKey::next_chain_key`)
- `ProtocolSetSessionStateCtx` (`SessionRecord::set_session_state`)
- `ProtocolSessionSerializeCoreCtx` (`SessionRecord::serialize` + `SessionStructure::clone`)
- `ProtocolChainCloneCtx` (`Chain::clone`)
- `ProtocolSessionSerializeCtx` (`SessionRecord::serialize` + `{SessionStructure,Chain}::clone`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetCoreCtx

open AtomSep (
  SepProp SepPersistent Entails CodeAtomLoaded RODataAtomLoaded
  ptsTo roDataAtomLoaded_noRelocs
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open LibsignalBinary.Generated.Protocol (
  rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_stateAtom
  rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_stateAtom
  rNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pbAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
  rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom
  rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_stateAtom
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_stateAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_stateAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom
  rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_paramsAtom
  rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
  rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
  rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  cst16_off160Atom
  cst16_off190Atom
  cst16_off1b0Atom
  cst8_off38Atom
  cst16_off470Atom
  cst16_off490Atom
  cst16_off4a0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolRatchetPqxdhCtx ProtocolCarvedCtx)

/-- Persistent context of the `7` unchanged ratchet/codec code atoms from
`ProtocolRatchetPqxdhCtx`. -/
@[expose] def ProtocolRatchetCoreCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_stateAtom pl ∗
  CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_stateAtom pl ∗
  CodeAtomLoaded rNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pbAtom pl ∗
  CodeAtomLoaded rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom pl ∗
  CodeAtomLoaded rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_stateAtom pl ∗
  CodeAtomLoaded rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_stateAtom pl ∗
  CodeAtomLoaded rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_paramsAtom pl

instance instSepPersistentProtocolRatchetCoreCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolRatchetCoreCtx pl) := by
  unfold ProtocolRatchetCoreCtx
  infer_instance

/-- Context for `MessageKeyGenerator::generate_keys` and its HKDF label `.rodata`. -/
@[expose] def ProtocolMkgGenCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom pl

instance instSepPersistentProtocolMkgGenCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolMkgGenCtx pl) := by
  unfold ProtocolMkgGenCtx
  infer_instance

/-- Context for `HandshakeKeys::derive` and its PQXDH label `.rodata`. -/
@[expose] def ProtocolHandshakeKeysDeriveCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl

instance instSepPersistentProtocolHandshakeKeysDeriveCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolHandshakeKeysDeriveCtx pl) := by
  unfold ProtocolHandshakeKeysDeriveCtx
  infer_instance

/-- Context for `RootKey::create_chain` and its HKDF label `.rodata`. -/
@[expose] def ProtocolRootKeyCreateChainCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom pl

instance instSepPersistentProtocolRootKeyCreateChainCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolRootKeyCreateChainCtx pl) := by
  unfold ProtocolRootKeyCreateChainCtx
  infer_instance

/-- Context for `Pqxdh::accept` and its exclusive `.rodata` atoms. -/
@[expose] def ProtocolPqxdhAcceptCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl

instance instSepPersistentProtocolPqxdhAcceptCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolPqxdhAcceptCtx pl) := by
  unfold ProtocolPqxdhAcceptCtx
  infer_instance

/-- Context for `initialize_bob_session` and its SIMD `.rodata` constants. -/
@[expose] def ProtocolInitBobSessionCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom pl ∗
  RODataAtomLoaded cst16_off470Atom pl ∗
  RODataAtomLoaded cst16_off490Atom pl ∗
  RODataAtomLoaded cst16_off4a0Atom pl

instance instSepPersistentProtocolInitBobSessionCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolInitBobSessionCtx pl) := by
  unfold ProtocolInitBobSessionCtx
  infer_instance

/-- Any 8-byte discarded `.rodata` slot at `cst8_off38Atom.id` (loaded into `d8` in block 1 of
`RatchetState::find_receiver_chain_index` for `log::warn!` line metadata, whose value is never read
on valid receiver chains; mutants whose `double_ratchet.rs` line numbers shift can discharge this
from their shifted 8-byte `.rodata.cst8` atom without matching clean line 375). -/
@[expose] def ProtocolFindRecvChainCst8Ctx (pl : LinkPlacement) : SepProp :=
  ∃ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ ∗
    ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded bs

instance instSepPersistentProtocolFindRecvChainCst8Ctx (pl : LinkPlacement) :
    SepPersistent (ProtocolFindRecvChainCst8Ctx pl) := by
  unfold ProtocolFindRecvChainCst8Ctx
  infer_instance

theorem roDataAtomLoaded_to_findRecvChainCst8 {pl : LinkPlacement} {a : ObjDataAtom}
    (hrel : a.relocs = []) (hsize : a.bytes.length = a.size) (hlen : a.bytes.length = 8)
    (haddr : pl.atomAddr cst8_off38Atom.id = pl.atomAddr a.id) :
    RODataAtomLoaded a pl ⊢ ProtocolFindRecvChainCst8Ctx pl := by
  unfold ProtocolFindRecvChainCst8Ctx
  rw [haddr]
  refine Entails.trans (roDataAtomLoaded_noRelocs hrel hsize) ?_
  exact Entails.trans (AtomSep.pure_sepConj_intro_left hlen Entails.rfl)
    (AtomSep.sepExists_intro (fun bs => ⌜bs.length = 8⌝ ∗ ptsTo (pl.atomAddr a.id) .discarded bs) a.bytes)

/-- Clean-atom bundle for `RatchetState::find_receiver_chain_{key,index}` (usable directly with
`extract_loaded_ctx` whenever clean `cst8_off38Atom` is placed). -/
@[expose] def ProtocolFindRecvChainCleanCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom pl ∗
  CodeAtomLoaded rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom pl ∗
  RODataAtomLoaded cst16_off1b0Atom pl ∗
  RODataAtomLoaded cst8_off38Atom pl

instance instSepPersistentProtocolFindRecvChainCleanCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolFindRecvChainCleanCtx pl) := by
  unfold ProtocolFindRecvChainCleanCtx
  infer_instance

/-- Context for `RatchetState::find_receiver_chain_{key,index}` and its exclusive `.rodata`
(accepting any 8-byte discarded `.rodata` slice at `cst8_off38Atom.id` via
`ProtocolFindRecvChainCst8Ctx`). -/
@[expose] def ProtocolFindRecvChainCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom pl ∗
  CodeAtomLoaded rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom pl ∗
  RODataAtomLoaded cst16_off1b0Atom pl ∗
  ProtocolFindRecvChainCst8Ctx pl

instance instSepPersistentProtocolFindRecvChainCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolFindRecvChainCtx pl) := by
  unfold ProtocolFindRecvChainCtx
  infer_instance

theorem protocolFindRecvChainCleanCtx_to_findRecvChain {pl : LinkPlacement} :
    ProtocolFindRecvChainCleanCtx pl ⊢ ProtocolFindRecvChainCtx pl := by
  unfold ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx
  have h38 : RODataAtomLoaded cst8_off38Atom pl ⊢ ProtocolFindRecvChainCst8Ctx pl :=
    roDataAtomLoaded_to_findRecvChainCst8 (by decide) (by decide) (by decide) rfl
  exact AtomSep.sepConj_mono Entails.rfl
    (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl h38))

/-- Context for `RatchetState::consume_message_key` and its exclusive `.rodata`. -/
@[expose] def ProtocolConsumeMkCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom pl ∗
  RODataAtomLoaded cst16_off160Atom pl ∗
  RODataAtomLoaded cst16_off190Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom pl

instance instSepPersistentProtocolConsumeMkCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolConsumeMkCtx pl) := by
  unfold ProtocolConsumeMkCtx
  infer_instance

/-- Singleton context for `ChainKey::message_keys`. -/
@[expose] def ProtocolChainKeyMsgKeysCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom pl

instance instSepPersistentProtocolChainKeyMsgKeysCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolChainKeyMsgKeysCtx pl) := by
  unfold ProtocolChainKeyMsgKeysCtx
  infer_instance

/-- Singleton context for `ChainKey::next_chain_key`. -/
@[expose] def ProtocolChainKeyNextCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom pl

instance instSepPersistentProtocolChainKeyNextCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolChainKeyNextCtx pl) := by
  unfold ProtocolChainKeyNextCtx
  infer_instance

/-- Singleton context for `SessionRecord::set_session_state`. -/
@[expose] def ProtocolSetSessionStateCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_stateAtom pl

instance instSepPersistentProtocolSetSessionStateCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolSetSessionStateCtx pl) := by
  unfold ProtocolSetSessionStateCtx
  infer_instance

/-- Context for `SessionRecord::serialize` and `SessionStructure::clone` (without `Chain::clone`). -/
@[expose] def ProtocolSessionSerializeCoreCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom pl ∗
  CodeAtomLoaded rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl

instance instSepPersistentProtocolSessionSerializeCoreCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolSessionSerializeCoreCtx pl) := by
  unfold ProtocolSessionSerializeCoreCtx
  infer_instance

/-- Singleton context for `<session_structure::Chain as Clone>::clone`. -/
@[expose] def ProtocolChainCloneCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl

instance instSepPersistentProtocolChainCloneCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolChainCloneCtx pl) := by
  unfold ProtocolChainCloneCtx
  infer_instance

/-- Context for `SessionRecord::serialize`, `SessionStructure::clone`, and `Chain::clone`. -/
@[expose] def ProtocolSessionSerializeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom pl ∗
  CodeAtomLoaded rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl ∗
  CodeAtomLoaded rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl

instance instSepPersistentProtocolSessionSerializeCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolSessionSerializeCtx pl) := by
  unfold ProtocolSessionSerializeCtx
  infer_instance

theorem protocolSessionSerializeCtx_to_core {pl : LinkPlacement} :
    ProtocolSessionSerializeCtx pl ⊢ ProtocolSessionSerializeCoreCtx pl := by
  unfold ProtocolSessionSerializeCtx ProtocolSessionSerializeCoreCtx
  sep_cancel

theorem protocolSessionSerializeCtx_to_chainClone {pl : LinkPlacement} :
    ProtocolSessionSerializeCtx pl ⊢ ProtocolChainCloneCtx pl := by
  unfold ProtocolSessionSerializeCtx ProtocolChainCloneCtx
  sep_cancel

/-- Projects `ProtocolRatchetCoreCtx pl` from `ProtocolRatchetPqxdhCtx pl`. -/
theorem protocolRatchetPqxdhCtx_to_core {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolRatchetCoreCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolRatchetCoreCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_mkgGen {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolMkgGenCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolMkgGenCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_handshakeKeysDerive {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolHandshakeKeysDeriveCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolHandshakeKeysDeriveCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_rootKeyCreateChain {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolRootKeyCreateChainCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolRootKeyCreateChainCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_pqxdhAccept {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolPqxdhAcceptCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolPqxdhAcceptCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_initBobSession {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolInitBobSessionCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolInitBobSessionCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_consumeMk {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolConsumeMkCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolConsumeMkCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_ckMsgKeys {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolChainKeyMsgKeysCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolChainKeyMsgKeysCtx
  sep_cancel

theorem protocolRatchetPqxdhCtx_to_ckNext {pl : LinkPlacement} :
    ProtocolRatchetPqxdhCtx pl ⊢ ProtocolChainKeyNextCtx pl := by
  unfold ProtocolRatchetPqxdhCtx ProtocolChainKeyNextCtx
  sep_cancel

theorem protocolCarvedCtx_to_findRecvChain {pl : LinkPlacement} :
    ProtocolCarvedCtx pl ⊢ ProtocolFindRecvChainCtx pl := by
  refine Entails.trans ?_ protocolFindRecvChainCleanCtx_to_findRecvChain
  unfold ProtocolCarvedCtx ProtocolRatchetPqxdhCtx ProtocolFindRecvChainCleanCtx
  sep_cancel

theorem protocolCarvedCtx_to_setSessionState {pl : LinkPlacement} :
    ProtocolCarvedCtx pl ⊢ ProtocolSetSessionStateCtx pl :=
  ProtocolCarvedCtx.toSetSessionState

theorem protocolCarvedCtx_to_sessionSerialize {pl : LinkPlacement} :
    ProtocolCarvedCtx pl ⊢ ProtocolSessionSerializeCtx pl :=
  ProtocolCarvedCtx.toSessionSerialize

end LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
