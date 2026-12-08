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
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.CarveHelpers
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug11` (`SynRatchet.Bug11Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-dh-ratchet-no-send-step`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd` and 105
recompiled `Cli`/`Protocol` → `MutantAtoms` atoms into `bug11Pl`, transfers the byte-identical
code atoms (`decrypt_signal`, `Chain::clone`, `consume_message_key`, `find_receiver_chain_key`,
`find_receiver_chain_index`) via `codeAtomLoaded_transfer_adj`, and discharges
`CliNonProtocolLoaded`, `ProtocolFindRecvChainCtx` (at the shifted line-357 `cst8_off38Atom` via
`ProtocolFindRecvChainCst8Ctx`), clean `Protocol` sub-contexts, `StoresTraitVtablesLoaded`,
`CoinsCodeCtx`, `bug11TryDecryptAtom`, and `LibsignalCliStaticWritable`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug11Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  pure_intro
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice roDataAtomLoaded_bounds
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinEmptyConfig mutantCliBinCarveConfig mutantCliBinTlsVaddr mutantCliBinTlsIdx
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
  ProtocolPqxdhCanonCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx protocolSessionCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolRatchetPqxdhCtx_to_core roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPrimaryMergedRoCtx ProtocolFmtPrimaryRoCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmFmtHelpersCtx CliMainCoreLoadedCtx CliMainDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom loadSessionSym storeSessionSym
  getIdentityKeyPairSym getLocalRegistrationIdSym saveIdentitySym isTrustedIdentitySym
  getIdentitySym getPreKeySym removePreKeySym getSignedPreKeySym getKyberPreKeySym
  markKyberPreKeyUsedSym
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  chainCloneAtom decryptSignalAtom dropChainAtom dropSessionStructureAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.SynRatchet.CarveHelpers (
  codeAtomRelocsMatchAdj codeAtomLoaded_transfer_adj dup_entails
  rodata_reloc_sym64 roData_of_merged_at
)

/-- Patched `try_decrypt_with_state<Coins>` atom for `Synthetic/Bug11`. -/
abbrev bug11TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Shifted-line `cst8_off38` `.rodata` atom in `Synthetic/Bug11` (`8` B, line `357`). -/
abbrev bug11Cst8Off38Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom

set_option linter.style.nameCheck false in
elab_static_carve bug11Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug11Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug11Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug11Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug11` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug11_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug11Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug11LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug11LoadedCtx : SepPersistent bug11LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug11WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug11` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug11_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug11LoadedCtx ∗ bug11WritableInit) :=
  __static_carve_proof% bug11Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug11Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 4000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and the 105
recompiled `Cli`/`Protocol` → `MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug11AliasCanonId (id : AtomId) : Option AtomId :=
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
    if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_2AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_2AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_4AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_5AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_5AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_9AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_9AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_10AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_10AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_14AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_14AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_19AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_22AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_22AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_23AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_23AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_54AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_54AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_55AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_55AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_56AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_57AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_57AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_82AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_82AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_85AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_85AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_87AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_87AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_91AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_93AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_94AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_94AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0AtomId.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10AtomId.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off35AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off35AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off54AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off54AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off89AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off89AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off2faAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off319AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off319AtomId
    else none
  else if id.unit == "libsignal_cli_ratchet" then
    if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off1c6AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off1c6AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off1fbAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off1fbAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off24fAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off24fAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off5a8AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off5a8AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off682AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off682AtomId
    else none
  else if id.unit == "libsignal_protocol" then
    if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_297AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off20AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off28AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off30AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off38AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off150AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off160AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off170AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off180AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off180AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off190AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off190AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off1a0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off1b0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off4dAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off5d4AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off5d4AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off742AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off742AtomId
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off778AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off778AtomId
    else none
  else none

/-- Rebind aliased `Runtime`, `Cli`, and `Protocol` atom IDs in `pl`. -/
@[expose] def rebindBug11Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug11AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Bug11` `mutantCliElfBytes`. -/
@[expose] def bug11Pl : LinkPlacement :=
  rebindBug11Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug11AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug11Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug11AliasCanonId id).isNone = true) :
    (rebindBug11Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug11Pl
  cases hc : bug11AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug11Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug11Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug11Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug11Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug11Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug11Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug11Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug11Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug11Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug11Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug11Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug11Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug11Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug11Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug11Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug11Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug11Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug11Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug11Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug11Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug11Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug11Pl pl)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindBug11Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug11Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug11Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug11Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug11Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug11Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug11Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug11Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug11AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug11Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug11Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug11Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug11Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug11AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug11Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug11Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug11Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug11Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug11AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug11Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug11Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug11Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug11Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug11AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug11Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug11Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug11Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug11Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug11Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug11Pl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug11Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug11Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug11Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug11Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug11Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug11_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug11_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug11ReboundLoadedCtx : SepProp :=
  __rebind_bug11_prop% bug11LoadedCtx

private theorem bug11LoadedCtx_eq :
    bug11LoadedCtx = bug11ReboundLoadedCtx :=
  __rebind_bug11_eq% bug11LoadedCtx

private instance instSepPersistentBug11ReboundLoadedCtx :
    SepPersistent bug11ReboundLoadedCtx :=
  bug11LoadedCtx_eq ▸ instSepPersistentBug11LoadedCtx

private def bug11ReboundWritableInit : SepProp :=
  __rebind_bug11_prop% bug11WritableInit

private theorem bug11WritableInit_eq :
    bug11WritableInit = bug11ReboundWritableInit :=
  __rebind_bug11_eq% bug11WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug11Pl` (`0-sorry`). -/
theorem bug11FullPlacement :
    LibsignalCliFullPlacement bug11Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug11` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug11TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary bug11Pl := by extract_loaded_ctx)
    (haddr : bug11Pl.atomAddr secondary.id = bug11Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug11Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug11Pl :=
  roData_of_merged_at bug11Pl primary secondary hprim haddr hsz hbs hr1 hr2 hal

private def bug11LoadedCtxPlus : SepProp :=
  bug11ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug11Pl ∗
  CodeAtomLoaded decryptSignalAtom bug11Pl ∗
  CodeAtomLoaded chainCloneAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug11Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off150Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off160Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off180Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off190Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1a0Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off20Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off28Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off30Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off89Atom bug11Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off2faAtom bug11Pl

private instance instSepPersistentBug11LoadedCtxPlus :
    SepPersistent bug11LoadedCtxPlus := by
  unfold bug11LoadedCtxPlus; infer_instance

set_option maxHeartbeats 6000000 in
private theorem bug11LoadedCtx_to_plus :
    bug11ReboundLoadedCtx ⊢ bug11LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug11ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug11Pl) →
      (codeAtomRelocsMatchAdj secondary primary bug11Pl bug11Pl = true) →
      bug11ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug11Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer_adj hm)
  unfold bug11LoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160Atom)
    (dup_entails
      (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off1c0Atom)
    (dup_entails
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off50Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off190Atom)
    (dup_entails
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom))))))))))))))))))))))))))))))

private theorem bug11_core_loaded_ok :
    bug11LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug11Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug11_panicHook_loaded_ok :
    bug11LoadedCtxPlus ⊢ PanicHookLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cryptoFull_loaded_ok :
    bug11LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolExtRo_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolExtRoCtx bug11Pl :=
  protocolExtRoCtx_of_siblings bug11FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug11_spqrFull_loaded_ok :
    bug11LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_spqrExtRo_loaded_ok :
    bug11LoadedCtxPlus ⊢ SpqrExtRoCtx bug11Pl := by
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off1c0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off10Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off68Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)))))))))))))

private theorem bug11_wire_loaded_ok :
    bug11LoadedCtxPlus ⊢ WireLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliMainCore_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliHrmFmtHelpers_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug11Pl := by
  extract_loaded_ctx

private def Bug11CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem bug11_cliParsePrimary_loaded_ok :
    bug11LoadedCtxPlus ⊢ Bug11CliParsePrimaryCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliParse_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliParseLoadedCtx bug11Pl := by
  refine Entails.trans (dup_entails bug11_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug11CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug11_cliStoresDrop_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliStores_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliStoresLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliSpqrSend_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliMisc_loaded_ok :
    bug11LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug11Pl ∗
      CodeAtomLoaded memsetAtom bug11Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug11Pl ∗
      MallocngExtCodeCtx bug11Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug11Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug11Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug11Pl := by
  extract_loaded_ctx

private theorem bug11_cliAll_loaded_ok :
    bug11LoadedCtxPlus ⊢ CliAllLoadedCtx bug11Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug11_cliMainCore_loaded_ok
    (dup_entails bug11_cliHrmFmtHelpers_loaded_ok
    (dup_entails bug11_cliParse_loaded_ok
    (dup_entails bug11_cliStoresDrop_loaded_ok
    (dup_entails bug11_cliStores_loaded_ok
    (dup_entails bug11_cliSpqrSend_loaded_ok
      bug11_cliMisc_loaded_ok)))))

private theorem bug11_extra_loaded_ok :
    bug11LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug11Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliNonProtocolLoaded` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_nonProtocol_loaded_ok :
    bug11LoadedCtx ⊢
      CliNonProtocolLoaded bug11Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug11LoadedCtx_eq]
  refine Entails.trans bug11LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug11_core_loaded_ok
    (dup_entails bug11_panicHook_loaded_ok
      (dup_entails bug11_cryptoFull_loaded_ok
        (dup_entails bug11_protocolExtRo_loaded_ok
          (dup_entails bug11_spqrFull_loaded_ok
            (dup_entails bug11_spqrExtRo_loaded_ok
              (dup_entails bug11_wire_loaded_ok
                (dup_entails bug11_cliAll_loaded_ok
                  bug11_extra_loaded_ok)))))))

private theorem bug11_protocolCore_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolCoreCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolCrypto_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolCryptoCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolCodecsCore_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolCodecs_loaded_plus_ok :
    bug11LoadedCtxPlus ⊢ ProtocolCodecsCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolSession_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolSessionCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolAllocDrop_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolRatchetPqxdh_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolRatchetPqxdhCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_setSessionState_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_sessionSerialize_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_findRecvChain_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug11Pl := by
  have hcode : bug11LoadedCtxPlus ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug11Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug11Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug11Pl := by
    extract_loaded_ctx
  have hro : bug11LoadedCtxPlus ⊢ RODataAtomLoaded bug11Cst8Off38Atom bug11Pl := by
    extract_loaded_ctx
  have h38 : bug11LoadedCtxPlus ⊢ ProtocolFindRecvChainCst8Ctx bug11Pl :=
    Entails.trans hro (roDataAtomLoaded_to_findRecvChainCst8 (a := bug11Cst8Off38Atom)
      rfl rfl (by decide) (by decide))
  unfold ProtocolFindRecvChainCtx
  refine Entails.trans (dup_entails hcode h38) ?_
  sep_perm

private theorem bug11_protocolExtra_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolExtraCtx bug11Pl := by
  extract_loaded_ctx

private theorem bug11_protocolFmtPrimary_loaded_ok :
    bug11LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug11Pl := by
  extract_loaded_ctx

/-- Spatial projection of `ProtocolCodecsCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_protocolCodecs_loaded_ok :
    bug11LoadedCtx ⊢ ProtocolCodecsCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolCodecs_loaded_plus_ok

/-- Spatial projection of `ProtocolRatchetPqxdhCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_protocolRatchetPqxdh_ok :
    bug11LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolRatchetPqxdh_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_setSessionState_ok :
    bug11LoadedCtx ⊢ ProtocolSetSessionStateCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_sessionSerialize_ok :
    bug11LoadedCtx ⊢ ProtocolSessionSerializeCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_findRecvChain_ok :
    bug11LoadedCtx ⊢ ProtocolFindRecvChainCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_protocolCodecsCore_ok :
    bug11LoadedCtx ⊢ ProtocolCodecsCoreCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_protocolSession_ok :
    bug11LoadedCtx ⊢ ProtocolSessionCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_pqxdhCanon_ok :
    bug11LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_edwardsTorsionFree_ok :
    bug11LoadedCtx ⊢ EdwardsTorsionFreeCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliStoresDirPutCtx` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_cliStoresDirPut_ok :
    bug11LoadedCtx ⊢ CliStoresDirPutCtx bug11Pl :=
  bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` for `bug11Pl` (`0-sorry`). -/
theorem bug11_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug11Pl bug11LoadedCtx :=
  { core := bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolCore_loaded_ok
    crypto := bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolCrypto_loaded_ok
    codecsCore := bug11_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug11_protocolSession_ok.trans protocolSessionCtx_to_core
    allocDrop := bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolAllocDrop_loaded_ok
    ratchetCore := bug11_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolExtra_loaded_ok
    fmtPrimary := bug11LoadedCtx_eq ▸ Entails.trans bug11LoadedCtx_to_plus bug11_protocolFmtPrimary_loaded_ok }

/-- Spatial projection of clean `decrypt_signal`, `Chain::clone`, `drop_glue<SessionStructure>`,
`drop_glue<Chain>`, `CoinsCodeCtx`, and `bug11TryDecryptAtom` from `bug11LoadedCtx` (`0-sorry`). -/
theorem bug11_ratchetNarrow_loaded_ok :
    bug11LoadedCtx ⊢
      CodeAtomLoaded decryptSignalAtom bug11Pl ∗
      CodeAtomLoaded chainCloneAtom bug11Pl ∗
      CodeAtomLoaded dropSessionStructureAtom bug11Pl ∗
      CodeAtomLoaded dropChainAtom bug11Pl ∗
      CoinsCodeCtx bug11Pl ∗
      CodeAtomLoaded bug11TryDecryptAtom bug11Pl := by
  rw [bug11LoadedCtx_eq]; refine Entails.trans bug11LoadedCtx_to_plus ?_
  dsimp only [CoinsCodeCtx]
  extract_loaded_ctx

private theorem bug11_cliMainData1_loaded_ok :
    bug11LoadedCtx ⊢ CliMainDataCtxPart1 bug11Pl := by
  rw [bug11LoadedCtx_eq]; refine Entails.trans bug11LoadedCtx_to_plus ?_; extract_loaded_ctx

/-- Spatial projection of `StoresTraitVtablesLoaded` directly from `CliMainDataCtxPart1`
(zero `CliHrmLoadedCtx` dependency). -/
theorem bug11_storesTraitVtables_ok :
    bug11LoadedCtx ⊢ StoresTraitVtablesLoaded bug11Pl := by
  have hmain := bug11_cliMainData1_loaded_ok
  have h34 : bug11LoadedCtx ⊢ RODataAtomLoaded sessionStoreVtAtom bug11Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h35 : bug11LoadedCtx ⊢ RODataAtomLoaded identityStoreVtAtom bug11Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h36 : bug11LoadedCtx ⊢ RODataAtomLoaded preKeyStoreVtAtom bug11Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h37 : bug11LoadedCtx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom bug11Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h38 : bug11LoadedCtx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom bug11Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have hb34 := Entails.trans h34 (roDataAtomLoaded_bounds sessionStoreVtAtom bug11Pl)
  have hb35 := Entails.trans h35 (roDataAtomLoaded_bounds identityStoreVtAtom bug11Pl)
  have hb36 := Entails.trans h36 (roDataAtomLoaded_bounds preKeyStoreVtAtom bug11Pl)
  have hb37 := Entails.trans h37 (roDataAtomLoaded_bounds signedPreKeyStoreVtAtom bug11Pl)
  have hb38 := Entails.trans h38 (roDataAtomLoaded_bounds kyberPreKeyStoreVtAtom bug11Pl)
  have hbAll := dup_entails hb34 (dup_entails hb35 (dup_entails hb36 (dup_entails hb37 hb38)))
  have hbPure : bug11LoadedCtx ⊢ ⌜(bug11Pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug11Pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (bug11Pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug11Pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
      (bug11Pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug11Pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
      (bug11Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug11Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (bug11Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug11Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ := by
    refine Entails.trans hbAll ?_
    apply pure_sepConj_elim_left; intro p1
    apply pure_sepConj_elim_left; intro p2
    apply pure_sepConj_elim_left; intro p3
    apply pure_sepConj_elim_left; intro p4
    apply AtomSep.pure_elim; intro p5
    exact pure_intro ⟨p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2⟩
  unfold StoresTraitVtablesLoaded; dsimp only
  refine dup_entails hbPure ?_
  refine dup_entails (Entails.trans h34 (rodata_reloc_sym64 bug11Pl sessionStoreVtAtom 0x18 loadSessionSym)) ?_
  refine dup_entails (Entails.trans h34 (rodata_reloc_sym64 bug11Pl sessionStoreVtAtom 0x20 storeSessionSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug11Pl identityStoreVtAtom 0x18 getIdentityKeyPairSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug11Pl identityStoreVtAtom 0x20 getLocalRegistrationIdSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug11Pl identityStoreVtAtom 0x28 saveIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug11Pl identityStoreVtAtom 0x30 isTrustedIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug11Pl identityStoreVtAtom 0x38 getIdentitySym)) ?_
  refine dup_entails (Entails.trans h36 (rodata_reloc_sym64 bug11Pl preKeyStoreVtAtom 0x18 getPreKeySym)) ?_
  refine dup_entails (Entails.trans h36 (rodata_reloc_sym64 bug11Pl preKeyStoreVtAtom 0x28 removePreKeySym)) ?_
  refine dup_entails (Entails.trans h37 (rodata_reloc_sym64 bug11Pl signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym)) ?_
  refine dup_entails (Entails.trans h38 (rodata_reloc_sym64 bug11Pl kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym)) ?_
  exact Entails.trans h38 (rodata_reloc_sym64 bug11Pl kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug11WritableInit` (`0-sorry`). -/
theorem bug11_writable_ok :
    bug11WritableInit ⊢ LibsignalCliStaticWritable bug11Pl := by
  rw [bug11WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynRatchet.Bug11Carve
