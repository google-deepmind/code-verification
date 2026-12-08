/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.SynSkipKey.CarveHelper
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug15` (`SynSkipKey.Bug15Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-skipped-key-replay`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the overlapping
`Runtime → RustStd`, `Cli → MutantAtoms`, and `Protocol → MutantAtoms` IDs into `bug15Pl`,
transfers all byte-identical recompiled code/`.rodata` atoms, and discharges:
- `bug15_parse_ok`, `bug15_carve_static`, `bug15TlsLayout`, `bug15FullPlacement`,
- `bug15_nonProtocol_loaded_ok` (`CliNonProtocolLoaded`),
- `bug15_cliRatchetDecrypt_loaded_ok` (`CliRatchetDecryptLoadedCtx`),
- `bug15_protocolCoreSubCtxs_ok` (`ProtocolCoreSubCtxs`),
- clean non-mutated `Protocol` sub-contexts (`findRecvChain`, `setSessionState`,
  `mkgGen`, `handshakeKeysDerive`, `rootKeyCreateChain`, `pqxdhAccept`, `initBobSession`,
  `ckMsgKeys`, `ckNext`, plus `SessionRecord::serialize` & `SessionStructure::clone`),
- mutant `Bug15` code atoms (`consume_message_key`, `try_decrypt_with_state`,
  `Protocol.Chain::clone`, `MessageKey::clone`), and
- `bug15_writable_ok` (`LibsignalCliStaticWritable`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool ptsTo)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded
)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx memsetAtom
  blockAppSigsCodeCtx
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  init_have_lse_atomicsAtom init_cpu_featuresAtom
  init_cpu_features_constructor_isra_0Atom
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolPqxdhCanonCtx ProtocolSessionCtx protocolSessionCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRatchetCoreCtx ProtocolMkgGenCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolRootKeyCreateChainCtx ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolChainKeyMsgKeysCtx
  ProtocolChainKeyNextCtx ProtocolSetSessionStateCtx ProtocolSessionSerializeCoreCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolFmtPrimaryRoCtx ProtocolPrimaryMergedRoCtx ProtocolExtRoCtx
  protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliHrmFmtHelpersCtx CliRatchetDecryptLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded
  LibsignalCliExtraLoaded LibsignalCliFullPlacement MuslRustWritableInit
  LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinPl mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomRelocsMatch codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.SynSkipKey.CarveHelper (
  rebindPl codeAtomLoaded_rebindPl roDataAtomLoaded_rebindPl
  rwDataAtomInit_rebindPl bssDataAtomInit_rebindPl gotSlotFrozen_rebindPl
  congr_sepConj dup_entails dataAtomRelocsMatch roDataAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk (
  bug15ConsumeMkAtom
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt (
  bug15TryDecryptAtom
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFull (
  bug15MkCloneFullAtom
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainClone (
  bug15ChainCloneAtom
)

set_option linter.style.nameCheck false in
elab_static_carve bug15Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug15Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug15Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug15Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug15` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug15_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241b10#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug15Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug15LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug15LoadedCtx : SepPersistent bug15LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug15WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug15` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug15_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug15LoadedCtx ∗ bug15WritableInit) :=
  __static_carve_proof% bug15Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug15Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the overlapping `Runtime → RustStd`, recompiled
`Cli → MutantAtoms`, and recompiled `Protocol → MutantAtoms` IDs to their canonical
`Bug15` `MutantPlacement` IDs. -/
@[expose] def bug15AliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    if id.idx == LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id.idx then
      some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
    else none
  else if id.unit == "libsignal_cli_handshake" then
    if id.idx == LibsignalBinary.Generated.Cli.cst8_off0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off10Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off2faAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off319Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off35Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off89Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
    else none
  else if id.unit == "libsignal_cli_ratchet" then
    if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off10Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off1fbAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off24fAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off5a8Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off682Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else none
  else if id.unit == "libsignal_protocol" then
    if id.idx == LibsignalBinary.Generated.Protocol.cst16_off150Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off160Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off170Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off180Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off180Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off190Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off190Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off20Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off28Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off30Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_42Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_42Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_291Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_607Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_606Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom.id
    else none
  else none

/-- Concrete `LinkPlacement` for `Bug15` `mutantCliElfBytes`. -/
@[expose] def bug15Pl : LinkPlacement :=
  rebindPl bug15AliasCanonId mutantCliBinPl

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let afn := Lean.mkConst ``bug15AliasCanonId
  let pl' := Lean.mkConst ``bug15Pl
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (a', ha) ← rebindSepTree a
    let (b', hb) ← rebindSepTree b
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a' b',
      Lean.mkAppN (Lean.mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE pl',
      Lean.mkAppN (Lean.mkConst ``codeAtomLoaded_rebindPl) #[afn, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkAppN (Lean.mkConst ``roDataAtomLoaded_rebindPl) #[afn, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkAppN (Lean.mkConst ``gotSlotFrozen_rebindPl) #[afn, plE, tgtE, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkAppN (Lean.mkConst ``rwDataAtomInit_rebindPl) #[afn, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkAppN (Lean.mkConst ``bssDataAtomInit_rebindPl) #[afn, atomE, plE, eqTrue])
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug15_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug15_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug15ReboundLoadedCtx : SepProp :=
  __rebind_bug15_prop% bug15LoadedCtx

private theorem bug15LoadedCtx_eq :
    bug15LoadedCtx = bug15ReboundLoadedCtx :=
  __rebind_bug15_eq% bug15LoadedCtx

private instance instSepPersistentBug15ReboundLoadedCtx :
    SepPersistent bug15ReboundLoadedCtx :=
  bug15LoadedCtx_eq ▸ instSepPersistentBug15LoadedCtx

private def bug15ReboundWritableInit : SepProp :=
  __rebind_bug15_prop% bug15WritableInit

private theorem bug15WritableInit_eq :
    bug15WritableInit = bug15ReboundWritableInit :=
  __rebind_bug15_eq% bug15WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug15Pl` (`0-sorry`). -/
theorem bug15FullPlacement :
    LibsignalCliFullPlacement bug15Pl 0x241b10#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug15` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug15TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private theorem ro_xfer {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary bug15Pl := by extract_loaded_ctx)
    (hm : dataAtomRelocsMatch secondary primary bug15Pl = true := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug15Pl :=
  Entails.trans hprim (roDataAtomLoaded_transfer hm)

private def bug15LoadedCtxPlus : SepProp :=
  bug15ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off89Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off2faAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom bug15Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom bug15Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug15Pl

private instance instSepPersistentBug15LoadedCtxPlus :
    SepPersistent bug15LoadedCtxPlus := by
  unfold bug15LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug15LoadedCtx_to_plus :
    bug15ReboundLoadedCtx ⊢ bug15LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug15ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug15Pl) →
      (codeAtomRelocsMatch secondary primary bug15Pl bug15Pl = true) →
      bug15ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug15Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold bug15LoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (ro_xfer VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom)
    (dup_entails
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom)
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom)
    (dup_entails
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom)
    (dup_entails
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom)
    (dup_entails
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom)
    (dup_entails
      (ro_xfer LibsignalBinary.Generated.Protocol.cst16_off1c0Atom)
      (ro_xfer CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom))))))))))))))))))))))

private theorem bug15_core_loaded_ok :
    bug15LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug15Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug15_panicHook_loaded_ok :
    bug15LoadedCtxPlus ⊢ PanicHookLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cryptoFull_loaded_ok :
    bug15LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolExtRo_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolExtRoCtx bug15Pl :=
  protocolExtRoCtx_of_siblings bug15FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug15_spqrFull_loaded_ok :
    bug15LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_spqrExtRo_loaded_ok :
    bug15LoadedCtxPlus ⊢ SpqrExtRoCtx bug15Pl := by
  unfold SpqrExtRoCtx
  exact dup_entails (ro_xfer LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Protocol.cst16_off1c0Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.cst8_off10Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.cst8_off68Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
      (ro_xfer LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)))))))))))))

private theorem bug15_wire_loaded_ok :
    bug15LoadedCtxPlus ⊢ WireLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliMainCore_loaded_plus_ok :
    bug15LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliHrmFmtHelpers_loaded_plus_ok :
    bug15LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliRatchetDecrypt_loaded_plus_ok :
    bug15LoadedCtxPlus ⊢ CliRatchetDecryptLoadedCtx bug15Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliRatchetDecryptLoadedCtx` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_cliRatchetDecrypt_loaded_ok :
    bug15LoadedCtx ⊢ CliRatchetDecryptLoadedCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_cliRatchetDecrypt_loaded_plus_ok

private def Bug15CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom pl

private theorem bug15_cliParsePrimary_loaded_ok :
    bug15LoadedCtxPlus ⊢ Bug15CliParsePrimaryCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliParse_loaded_ok :
    bug15LoadedCtxPlus ⊢ CliParseLoadedCtx bug15Pl := by
  refine Entails.trans (dup_entails bug15_cliParsePrimary_loaded_ok
    (ro_xfer LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug15CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug15_cliStoresDrop_loaded_ok :
    bug15LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliStores_loaded_ok :
    bug15LoadedCtxPlus ⊢ CliStoresLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliSpqrSend_loaded_ok :
    bug15LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliMisc_loaded_ok :
    bug15LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug15Pl ∗
      CodeAtomLoaded memsetAtom bug15Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug15Pl ∗
      MallocngExtCodeCtx bug15Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug15Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug15Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug15Pl := by
  extract_loaded_ctx

private theorem bug15_cliAll_loaded_ok :
    bug15LoadedCtxPlus ⊢ CliAllLoadedCtx bug15Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug15_cliMainCore_loaded_plus_ok
    (dup_entails bug15_cliHrmFmtHelpers_loaded_plus_ok
    (dup_entails bug15_cliParse_loaded_ok
    (dup_entails bug15_cliStoresDrop_loaded_ok
    (dup_entails bug15_cliStores_loaded_ok
    (dup_entails bug15_cliSpqrSend_loaded_ok
      bug15_cliMisc_loaded_ok)))))

private theorem bug15_extra_loaded_ok :
    bug15LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug15Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliNonProtocolLoaded` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_nonProtocol_loaded_ok :
    bug15LoadedCtx ⊢
      CliNonProtocolLoaded bug15Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug15LoadedCtx_eq]
  refine Entails.trans bug15LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug15_core_loaded_ok
    (dup_entails bug15_panicHook_loaded_ok
      (dup_entails bug15_cryptoFull_loaded_ok
        (dup_entails bug15_protocolExtRo_loaded_ok
          (dup_entails bug15_spqrFull_loaded_ok
            (dup_entails bug15_spqrExtRo_loaded_ok
              (dup_entails bug15_wire_loaded_ok
                (dup_entails bug15_cliAll_loaded_ok
                  bug15_extra_loaded_ok)))))))

private theorem bug15_protocolCore_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolCoreCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolCrypto_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolCryptoCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolCodecsCore_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolSession_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolSessionCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolAllocDrop_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolRatchetCore_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolRatchetCoreCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolExtra_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolExtraCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_protocolFmtPrimary_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_pqxdhCanon_loaded_ok :
    bug15LoadedCtxPlus ⊢ ProtocolPqxdhCanonCtx bug15Pl := by
  extract_loaded_ctx

private theorem bug15_edwardsTorsionFree_loaded_ok :
    bug15LoadedCtxPlus ⊢ EdwardsTorsionFreeCtx bug15Pl := by
  extract_loaded_ctx

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_protocolCodecsCore_ok :
    bug15LoadedCtx ⊢ ProtocolCodecsCoreCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_protocolSession_ok :
    bug15LoadedCtx ⊢ ProtocolSessionCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_pqxdhCanon_ok :
    bug15LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_pqxdhCanon_loaded_ok

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_edwardsTorsionFree_ok :
    bug15LoadedCtx ⊢ EdwardsTorsionFreeCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_edwardsTorsionFree_loaded_ok

/-- Spatial projection of `CliStoresDirPutCtx` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_cliStoresDirPut_ok :
    bug15LoadedCtx ⊢ CliStoresDirPutCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` from `bug15LoadedCtx` (`0-sorry`). -/
theorem bug15_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug15Pl bug15LoadedCtx :=
  { core := bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolCore_loaded_ok
    crypto := bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolCrypto_loaded_ok
    codecsCore := bug15_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug15_protocolSession_ok.trans protocolSessionCtx_to_core
    allocDrop := bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolAllocDrop_loaded_ok
    ratchetCore := bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolRatchetCore_loaded_ok
    extra := bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolExtra_loaded_ok
    fmtPrimary := bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus bug15_protocolFmtPrimary_loaded_ok }

theorem bug15_protocolCodecs_ok :
    bug15LoadedCtx ⊢ ProtocolCodecsCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_mkgGen_ok :
    bug15LoadedCtx ⊢ ProtocolMkgGenCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_handshakeKeysDerive_ok :
    bug15LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_rootKeyCreateChain_ok :
    bug15LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_pqxdhAccept_ok :
    bug15LoadedCtx ⊢ ProtocolPqxdhAcceptCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_initBobSession_ok :
    bug15LoadedCtx ⊢ ProtocolInitBobSessionCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_findRecvChain_ok :
    bug15LoadedCtx ⊢ ProtocolFindRecvChainCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug15LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug15Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug15_setSessionState_ok :
    bug15LoadedCtx ⊢ ProtocolSetSessionStateCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_ckMsgKeys_ok :
    bug15LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_ckNext_ok :
    bug15LoadedCtx ⊢ ProtocolChainKeyNextCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_sessionSerializeCore_ok :
    bug15LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx bug15Pl :=
  bug15LoadedCtx_eq ▸ Entails.trans bug15LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug15_consumeMk_loaded_ok :
    bug15LoadedCtx ⊢ CodeAtomLoaded bug15ConsumeMkAtom bug15Pl := by
  rw [bug15LoadedCtx_eq]; extract_loaded_ctx

theorem bug15_tryDecrypt_loaded_ok :
    bug15LoadedCtx ⊢ CodeAtomLoaded bug15TryDecryptAtom bug15Pl := by
  rw [bug15LoadedCtx_eq]; extract_loaded_ctx

theorem bug15_chainClone_loaded_ok :
    bug15LoadedCtx ⊢ CodeAtomLoaded bug15ChainCloneAtom bug15Pl := by
  rw [bug15LoadedCtx_eq]; extract_loaded_ctx

theorem bug15_mkCloneFull_loaded_ok :
    bug15LoadedCtx ⊢ CodeAtomLoaded bug15MkCloneFullAtom bug15Pl := by
  rw [bug15LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug15WritableInit` (`0-sorry`). -/
theorem bug15_writable_ok :
    bug15WritableInit ⊢ LibsignalCliStaticWritable bug15Pl := by
  rw [bug15WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynSkipKey.Bug15Carve
