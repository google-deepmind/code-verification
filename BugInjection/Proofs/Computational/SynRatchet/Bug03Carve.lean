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
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug03` (`SynRatchet.Bug03Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-recv-chain-priv-retained`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd` and 31
recompiled `libsignal_cli_ratchet → MutantAtoms` atoms into `bug03Pl`, transfers the 2
byte-identical code atoms (`decrypt_signal` and `Chain::clone`) via `codeAtomLoaded_transfer`,
and discharges all non-HRM loaded contexts, `ProtocolFullLoadedCtx`, `StoresTraitVtablesLoaded`,
`CoinsCodeCtx`, `bug03TryDecryptAtom`, and `LibsignalCliStaticWritable`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug03Carve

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
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain protocolRatchetPqxdhCtx_to_core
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
  CliAllLoadedCtx LibsignalCliFullPlacement
  LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.SynRatchet.CarveHelpers (
  codeAtomRelocsMatchAdj codeAtomLoaded_transfer_adj dup_entails
  rodata_reloc_sym64 roData_of_merged_at
)

/-- Patched `try_decrypt_with_state<Coins>` atom for `Synthetic/Bug03`. -/
abbrev bug03TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

set_option linter.style.nameCheck false in
elab_static_carve bug03Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug03Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug03Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug03Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug03` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug03_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug03Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug03LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug03LoadedCtx : SepPersistent bug03LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug03WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug03` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug03_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug03LoadedCtx ∗ bug03WritableInit) :=
  __static_carve_proof% bug03Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug03Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and the 31
recompiled `libsignal_cli_ratchet → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug03AliasCanonId (id : AtomId) : Option AtomId :=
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
    if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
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
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_10Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_10Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_14Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_14Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_19Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_22Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_22Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_23Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_23Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_2Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_2Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_4Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_54Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_54Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_55Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_55Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_56Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_57Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_57Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_5Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_5Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_82Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_82Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_85Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_85Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_87Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_87Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_91Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_93Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_94Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_94Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_9Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_9Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off2faAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off319Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off35Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off54Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off89Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id.idx then
      some LibsignalBinary.Generated.Cli.cst16_off110Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id.idx then
      some LibsignalBinary.Generated.Cli.cst16_offf0Atom.id
    else none
  else if id.unit == "libsignal_cli_ratchet" then
    if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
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
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom.id.idx then
      some LibsignalBinary.Generated.Cli.cst16_off110Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom.id.idx then
      some LibsignalBinary.Generated.Cli.cst16_offf0Atom.id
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
    else none
  else none

/-- Rebind aliased `Runtime` and `libsignal_cli_ratchet` atom IDs in `pl`. -/
@[expose] def rebindBug03Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug03AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Bug03` `mutantCliElfBytes`. -/
@[expose] def bug03Pl : LinkPlacement :=
  rebindBug03Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug03AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug03Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug03AliasCanonId id).isNone = true) :
    (rebindBug03Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug03Pl
  cases hc : bug03AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug03Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug03Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug03Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug03Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug03Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug03Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug03Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug03Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug03Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug03Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug03Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug03Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug03Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug03Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug03Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug03Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug03Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug03Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug03Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug03Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug03Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug03Pl pl)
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
              exact singleRelocRealizesWord_rebindBug03Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug03Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug03Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug03Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug03Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug03Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug03Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug03Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug03AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug03Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug03Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug03Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug03Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug03AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug03Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug03Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug03Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug03Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug03AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug03Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug03Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug03Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug03Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug03AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug03Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug03Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug03Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug03Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug03Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug03Pl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug03Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug03Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug03Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug03Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug03Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug03_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug03_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug03ReboundLoadedCtx : SepProp :=
  __rebind_bug03_prop% bug03LoadedCtx

private theorem bug03LoadedCtx_eq :
    bug03LoadedCtx = bug03ReboundLoadedCtx :=
  __rebind_bug03_eq% bug03LoadedCtx

private instance instSepPersistentBug03ReboundLoadedCtx :
    SepPersistent bug03ReboundLoadedCtx :=
  bug03LoadedCtx_eq ▸ instSepPersistentBug03LoadedCtx

private def bug03ReboundWritableInit : SepProp :=
  __rebind_bug03_prop% bug03WritableInit

private theorem bug03WritableInit_eq :
    bug03WritableInit = bug03ReboundWritableInit :=
  __rebind_bug03_eq% bug03WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug03Pl` (`0-sorry`). -/
theorem bug03FullPlacement :
    LibsignalCliFullPlacement bug03Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug03` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug03TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary bug03Pl := by extract_loaded_ctx)
    (haddr : bug03Pl.atomAddr secondary.id = bug03Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug03Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug03Pl :=
  roData_of_merged_at bug03Pl primary secondary hprim haddr hsz hbs hr1 hr2 hal

private def bug03LoadedCtxPlus : SepProp :=
  bug03ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug03Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug03Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug03Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug03Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug03Pl ∗
  CodeAtomLoaded decryptSignalAtom bug03Pl ∗
  CodeAtomLoaded chainCloneAtom bug03Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug03Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off89Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off2faAtom bug03Pl

private instance instSepPersistentBug03LoadedCtxPlus :
    SepPersistent bug03LoadedCtxPlus := by
  unfold bug03LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug03LoadedCtx_to_plus :
    bug03ReboundLoadedCtx ⊢ bug03LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug03ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug03Pl) →
      (codeAtomRelocsMatchAdj secondary primary bug03Pl bug03Pl = true) →
      bug03ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug03Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer_adj hm)
  unfold bug03LoadedCtxPlus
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
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom)))))))))))))

private theorem bug03_core_loaded_ok :
    bug03LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug03Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug03_panicHook_loaded_ok :
    bug03LoadedCtxPlus ⊢ PanicHookLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cryptoFull_loaded_ok :
    bug03LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolExtRo_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolExtRoCtx bug03Pl :=
  protocolExtRoCtx_of_siblings bug03FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug03_spqrFull_loaded_ok :
    bug03LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_spqrExtRo_loaded_ok :
    bug03LoadedCtxPlus ⊢ SpqrExtRoCtx bug03Pl := by
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off170Atom)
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

private theorem bug03_wire_loaded_ok :
    bug03LoadedCtxPlus ⊢ WireLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliMainCore_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliHrmFmtHelpers_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug03Pl := by
  extract_loaded_ctx

private def Bug03CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem bug03_cliParsePrimary_loaded_ok :
    bug03LoadedCtxPlus ⊢ Bug03CliParsePrimaryCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliParse_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliParseLoadedCtx bug03Pl := by
  refine Entails.trans (dup_entails bug03_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug03CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug03_cliStoresDrop_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliStores_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliStoresLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliSpqrSend_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliMisc_loaded_ok :
    bug03LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug03Pl ∗
      CodeAtomLoaded memsetAtom bug03Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug03Pl ∗
      MallocngExtCodeCtx bug03Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug03Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug03Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cliAll_loaded_ok :
    bug03LoadedCtxPlus ⊢ CliAllLoadedCtx bug03Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug03_cliMainCore_loaded_ok
    (dup_entails bug03_cliHrmFmtHelpers_loaded_ok
    (dup_entails bug03_cliParse_loaded_ok
    (dup_entails bug03_cliStoresDrop_loaded_ok
    (dup_entails bug03_cliStores_loaded_ok
    (dup_entails bug03_cliSpqrSend_loaded_ok
      bug03_cliMisc_loaded_ok)))))

private theorem bug03_extra_loaded_ok :
    bug03LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug03Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliNonProtocolLoaded` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_nonProtocol_loaded_ok :
    bug03LoadedCtx ⊢
      CliNonProtocolLoaded bug03Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug03LoadedCtx_eq]
  refine Entails.trans bug03LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug03_core_loaded_ok
    (dup_entails bug03_panicHook_loaded_ok
      (dup_entails bug03_cryptoFull_loaded_ok
        (dup_entails bug03_protocolExtRo_loaded_ok
          (dup_entails bug03_spqrFull_loaded_ok
            (dup_entails bug03_spqrExtRo_loaded_ok
              (dup_entails bug03_wire_loaded_ok
                (dup_entails bug03_cliAll_loaded_ok
                  bug03_extra_loaded_ok)))))))

private theorem bug03_protocolCore_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolCoreCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolCrypto_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolCryptoCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolCodecsCore_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolCodecs_loaded_plus_ok :
    bug03LoadedCtxPlus ⊢ ProtocolCodecsCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolSession_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolSessionCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolAllocDrop_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolRatchetPqxdh_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolRatchetPqxdhCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_setSessionState_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_sessionSerialize_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_findRecvChain_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug03Pl :=
  Entails.trans (by extract_loaded_ctx : bug03LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug03Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug03_ratchetPanicLoc_loaded_ok :
    bug03LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug03Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem bug03_protocolExtra_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolExtraCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_protocolFmtPrimary_loaded_ok :
    bug03LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug03Pl := by
  extract_loaded_ctx

/-- Spatial projection of `ProtocolCodecsCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_protocolCodecs_loaded_ok :
    bug03LoadedCtx ⊢ ProtocolCodecsCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolCodecs_loaded_plus_ok

/-- Spatial projection of `ProtocolRatchetPqxdhCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_protocolRatchetPqxdh_ok :
    bug03LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolRatchetPqxdh_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_setSessionState_ok :
    bug03LoadedCtx ⊢ ProtocolSetSessionStateCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_sessionSerialize_ok :
    bug03LoadedCtx ⊢ ProtocolSessionSerializeCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_findRecvChain_ok :
    bug03LoadedCtx ⊢ ProtocolFindRecvChainCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_ratchetPanicLoc_ok :
    bug03LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_protocolCodecsCore_ok :
    bug03LoadedCtx ⊢ ProtocolCodecsCoreCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_protocolSession_ok :
    bug03LoadedCtx ⊢ ProtocolSessionCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_pqxdhCanon_ok :
    bug03LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_edwardsTorsionFree_ok :
    bug03LoadedCtx ⊢ EdwardsTorsionFreeCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliStoresDirPutCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_cliStoresDirPut_ok :
    bug03LoadedCtx ⊢ CliStoresDirPutCtx bug03Pl :=
  bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` for `bug03Pl` (`0-sorry`). -/
theorem bug03_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug03Pl bug03LoadedCtx :=
  { core := bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolCore_loaded_ok
    crypto := bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolCrypto_loaded_ok
    codecsCore := bug03_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug03_protocolSession_ok.trans protocolSessionCtx_to_core
    allocDrop := bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolAllocDrop_loaded_ok
    ratchetCore := bug03_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolExtra_loaded_ok
    fmtPrimary := bug03LoadedCtx_eq ▸ Entails.trans bug03LoadedCtx_to_plus bug03_protocolFmtPrimary_loaded_ok }

/-- Spatial projection of clean `decrypt_signal`, `Chain::clone`, `drop_glue<SessionStructure>`,
`drop_glue<Chain>`, and `CoinsCodeCtx` from `bug03LoadedCtx` (`0-sorry`). -/
theorem bug03_ratchetNarrow_loaded_ok :
    bug03LoadedCtx ⊢
      CodeAtomLoaded decryptSignalAtom bug03Pl ∗
      CodeAtomLoaded chainCloneAtom bug03Pl ∗
      CodeAtomLoaded dropSessionStructureAtom bug03Pl ∗
      CodeAtomLoaded dropChainAtom bug03Pl ∗
      CoinsCodeCtx bug03Pl ∗
      CodeAtomLoaded bug03TryDecryptAtom bug03Pl := by
  rw [bug03LoadedCtx_eq]; refine Entails.trans bug03LoadedCtx_to_plus ?_
  dsimp only [CoinsCodeCtx]
  extract_loaded_ctx

private theorem bug03_cliMainData1_loaded_ok :
    bug03LoadedCtx ⊢ CliMainDataCtxPart1 bug03Pl := by
  rw [bug03LoadedCtx_eq]; refine Entails.trans bug03LoadedCtx_to_plus ?_; extract_loaded_ctx

/-- Spatial projection of `StoresTraitVtablesLoaded` directly from `CliMainDataCtxPart1`
(zero `CliHrmLoadedCtx` dependency). -/
theorem bug03_storesTraitVtables_ok :
    bug03LoadedCtx ⊢ StoresTraitVtablesLoaded bug03Pl := by
  have hmain := bug03_cliMainData1_loaded_ok
  have h34 : bug03LoadedCtx ⊢ RODataAtomLoaded sessionStoreVtAtom bug03Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h35 : bug03LoadedCtx ⊢ RODataAtomLoaded identityStoreVtAtom bug03Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h36 : bug03LoadedCtx ⊢ RODataAtomLoaded preKeyStoreVtAtom bug03Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h37 : bug03LoadedCtx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom bug03Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h38 : bug03LoadedCtx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom bug03Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have hb34 := Entails.trans h34 (roDataAtomLoaded_bounds sessionStoreVtAtom bug03Pl)
  have hb35 := Entails.trans h35 (roDataAtomLoaded_bounds identityStoreVtAtom bug03Pl)
  have hb36 := Entails.trans h36 (roDataAtomLoaded_bounds preKeyStoreVtAtom bug03Pl)
  have hb37 := Entails.trans h37 (roDataAtomLoaded_bounds signedPreKeyStoreVtAtom bug03Pl)
  have hb38 := Entails.trans h38 (roDataAtomLoaded_bounds kyberPreKeyStoreVtAtom bug03Pl)
  have hbAll := dup_entails hb34 (dup_entails hb35 (dup_entails hb36 (dup_entails hb37 hb38)))
  have hbPure : bug03LoadedCtx ⊢ ⌜(bug03Pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug03Pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (bug03Pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug03Pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
      (bug03Pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug03Pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
      (bug03Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug03Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (bug03Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug03Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ := by
    refine Entails.trans hbAll ?_
    apply pure_sepConj_elim_left; intro p1
    apply pure_sepConj_elim_left; intro p2
    apply pure_sepConj_elim_left; intro p3
    apply pure_sepConj_elim_left; intro p4
    apply AtomSep.pure_elim; intro p5
    exact pure_intro ⟨p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2⟩
  unfold StoresTraitVtablesLoaded; dsimp only
  refine dup_entails hbPure ?_
  refine dup_entails (Entails.trans h34 (rodata_reloc_sym64 bug03Pl sessionStoreVtAtom 0x18 loadSessionSym)) ?_
  refine dup_entails (Entails.trans h34 (rodata_reloc_sym64 bug03Pl sessionStoreVtAtom 0x20 storeSessionSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug03Pl identityStoreVtAtom 0x18 getIdentityKeyPairSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug03Pl identityStoreVtAtom 0x20 getLocalRegistrationIdSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug03Pl identityStoreVtAtom 0x28 saveIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug03Pl identityStoreVtAtom 0x30 isTrustedIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug03Pl identityStoreVtAtom 0x38 getIdentitySym)) ?_
  refine dup_entails (Entails.trans h36 (rodata_reloc_sym64 bug03Pl preKeyStoreVtAtom 0x18 getPreKeySym)) ?_
  refine dup_entails (Entails.trans h36 (rodata_reloc_sym64 bug03Pl preKeyStoreVtAtom 0x28 removePreKeySym)) ?_
  refine dup_entails (Entails.trans h37 (rodata_reloc_sym64 bug03Pl signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym)) ?_
  refine dup_entails (Entails.trans h38 (rodata_reloc_sym64 bug03Pl kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym)) ?_
  exact Entails.trans h38 (rodata_reloc_sym64 bug03Pl kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug03WritableInit` (`0-sorry`). -/
theorem bug03_writable_ok :
    bug03WritableInit ⊢ LibsignalCliStaticWritable bug03Pl := by
  rw [bug03WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynRatchet.Bug03Carve
