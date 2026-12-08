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
public import BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug12` (`SynRatchet.Bug12Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-decrypt-clone-not-persisted`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd` and 158
recompiled `libsignal_cli_{handshake,ratchet} → MutantAtoms` atoms into `bug12Pl`, transfers the
byte-identical `try_decrypt_with_state<Coins>` and helper atoms via `codeAtomLoaded_transfer_adj`,
and discharges all non-HRM loaded contexts, clean `Protocol` sub-contexts (excluding dead-code-
eliminated `set_session_state`), `StoresTraitVtablesLoaded`, `RatchetTryDecryptNarrowCtx`,
`bug12DecryptSignalAtom`, `bug12ChainCloneAtom`, and `LibsignalCliStaticWritable`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug12Carve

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
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx ProtocolSessionSerializeCtx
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
  dropChainAtom dropSessionStructureAtom tryDecryptWithStateAtom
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
open BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow (
  RatchetTryDecryptNarrowCtx
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal (
  bug12ChainCloneAtom bug12DecryptSignalAtom bug12TryDecryptAtom
)

set_option linter.style.nameCheck false in
elab_static_carve bug12Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug12Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug12Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug12Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug12` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug12_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241aa0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug12Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug12LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug12LoadedCtx : SepPersistent bug12LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug12WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug12` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug12_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug12LoadedCtx ∗ bug12WritableInit) :=
  __static_carve_proof% bug12Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug12Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and the 158
recompiled `libsignal_cli_{handshake,ratchet} → MutantAtoms` atoms to their canonical IDs. -/
@[expose] def bug12AliasCanonId (id : AtomId) : Option AtomId :=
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
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRReNtB6_5Debug3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRReNtB6_5Debug3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_4AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_12AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_12AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_14AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_14AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_17AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_17AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_19AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_20AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_20AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_21AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_21AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_22AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_22AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_23AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_23AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_41AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_41AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_42AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_42AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_44AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_44AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_45AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_45AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_51AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_51AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_52AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_52AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_55AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_55AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_56AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_67AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_67AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_68AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_68AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_71AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_71AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_72AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_72AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_73AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_73AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_74AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_74AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_75AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_75AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_76AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_76AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_77AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_77AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_78AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_78AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_81AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_81AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_82AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_82AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_83AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_83AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_84AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_84AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_85AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_85AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_86AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_86AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_87AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_87AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_88AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_88AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_89AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_91AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_93AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_94AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_94AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_113AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_113AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_114AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_114AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off40AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off60AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off80AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offc0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offc0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offd0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offd0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offe0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offe0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off8AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off8AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off10AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off10AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off18AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off18AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off20AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off28AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off30AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off38AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off50AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off50AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off60AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off60AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off68AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off68AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_offd8AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_offd8AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off11fAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off11fAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off121AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off121AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off169AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off169AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off1c8AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off1c8AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off226AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off226AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off47bAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off47bAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off49dAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off49dAtomId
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
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRReNtB6_5Debug3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRReNtB6_5Debug3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_35AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_35AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_44AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_44AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_68AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_68AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_69AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_69AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_71AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_71AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_72AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_72AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_78AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_78AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_95AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_95AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_97AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_97AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_107AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_107AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_108AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_108AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_111AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_111AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_112AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_112AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_114AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_114AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_115AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_115AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_116AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_116AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_117AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_117AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_118AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_118AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_126AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_126AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_160AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_160AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offb0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offb0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offc0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offc0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offd0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offd0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offe0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offe0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offf0AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offf0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_off100AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off100AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_off140AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off140AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_off150AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off150AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_off160AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off160AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off30AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off30AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off18AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off68AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off68AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off78AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off78AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off80AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off80AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off2f7AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2f7AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_str1_1_off33eAtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_str1_1_off33eAtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off340AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off340AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off388AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off388AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off3e7AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off3e7AtomId
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off445AtomId.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off445AtomId
    else none
  else none

/-- Rebind aliased `Runtime` and `libsignal_cli_ratchet` atom IDs in `pl`. -/
@[expose] def rebindBug12Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug12AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Bug12` `mutantCliElfBytes`. -/
@[expose] def bug12Pl : LinkPlacement :=
  rebindBug12Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug12AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug12Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug12AliasCanonId id).isNone = true) :
    (rebindBug12Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug12Pl
  cases hc : bug12AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug12Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug12Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug12Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug12Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug12Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug12Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug12Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug12Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug12Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug12Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug12Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug12Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug12Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug12Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug12Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug12Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug12Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug12Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug12Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug12Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug12Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug12Pl pl)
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
              exact singleRelocRealizesWord_rebindBug12Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug12Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug12Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug12Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug12Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug12Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug12Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug12Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug12AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug12Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug12Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug12Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug12Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug12AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug12Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug12Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug12Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug12Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug12AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug12Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug12Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug12Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug12Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug12AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug12Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug12Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug12Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug12Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug12Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug12Pl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug12Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug12Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug12Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug12Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug12Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug12_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug12_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug12ReboundLoadedCtx : SepProp :=
  __rebind_bug12_prop% bug12LoadedCtx

private theorem bug12LoadedCtx_eq :
    bug12LoadedCtx = bug12ReboundLoadedCtx :=
  __rebind_bug12_eq% bug12LoadedCtx

private instance instSepPersistentBug12ReboundLoadedCtx :
    SepPersistent bug12ReboundLoadedCtx :=
  bug12LoadedCtx_eq ▸ instSepPersistentBug12LoadedCtx

private def bug12ReboundWritableInit : SepProp :=
  __rebind_bug12_prop% bug12WritableInit

private theorem bug12WritableInit_eq :
    bug12WritableInit = bug12ReboundWritableInit :=
  __rebind_bug12_eq% bug12WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug12Pl` (`0-sorry`). -/
theorem bug12FullPlacement :
    LibsignalCliFullPlacement bug12Pl 0x241aa0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug12` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug12TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary bug12Pl := by extract_loaded_ctx)
    (haddr : bug12Pl.atomAddr secondary.id = bug12Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug12Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug12Pl :=
  roData_of_merged_at bug12Pl primary secondary hprim haddr hsz hbs hr1 hr2 hal

private def bug12LoadedCtxPlus : SepProp :=
  bug12ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug12Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug12Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug12Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug12Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug12Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug12Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug12Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug12Pl ∗
  CodeAtomLoaded tryDecryptWithStateAtom bug12Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug12Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom bug12Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom bug12Pl

private instance instSepPersistentBug12LoadedCtxPlus :
    SepPersistent bug12LoadedCtxPlus := by
  unfold bug12LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug12LoadedCtx_to_plus :
    bug12ReboundLoadedCtx ⊢ bug12LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug12ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug12Pl) →
      (codeAtomRelocsMatchAdj secondary primary bug12Pl bug12Pl = true) →
      bug12ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug12Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer_adj hm)
  unfold bug12LoadedCtxPlus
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer bug12TryDecryptAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom))))))))))))

private theorem bug12_core_loaded_ok :
    bug12LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug12Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug12_panicHook_loaded_ok :
    bug12LoadedCtxPlus ⊢ PanicHookLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cryptoFull_loaded_ok :
    bug12LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolExtRo_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolExtRoCtx bug12Pl :=
  protocolExtRoCtx_of_siblings bug12FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug12_spqrFull_loaded_ok :
    bug12LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_spqrExtRo_loaded_ok :
    bug12LoadedCtxPlus ⊢ SpqrExtRoCtx bug12Pl := by
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off170Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)))))))))))))

private theorem bug12_wire_loaded_ok :
    bug12LoadedCtxPlus ⊢ WireLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliMainCore_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliHrmFmtHelpers_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug12Pl := by
  extract_loaded_ctx

private def Bug12CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem bug12_cliParsePrimary_loaded_ok :
    bug12LoadedCtxPlus ⊢ Bug12CliParsePrimaryCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliParse_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliParseLoadedCtx bug12Pl := by
  refine Entails.trans (dup_entails bug12_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug12CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug12_cliStoresDrop_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliStores_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliStoresLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliSpqrSend_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliMisc_loaded_ok :
    bug12LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug12Pl ∗
      CodeAtomLoaded memsetAtom bug12Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug12Pl ∗
      MallocngExtCodeCtx bug12Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug12Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug12Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug12Pl := by
  extract_loaded_ctx

private theorem bug12_cliAll_loaded_ok :
    bug12LoadedCtxPlus ⊢ CliAllLoadedCtx bug12Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug12_cliMainCore_loaded_ok
    (dup_entails bug12_cliHrmFmtHelpers_loaded_ok
    (dup_entails bug12_cliParse_loaded_ok
    (dup_entails bug12_cliStoresDrop_loaded_ok
    (dup_entails bug12_cliStores_loaded_ok
    (dup_entails bug12_cliSpqrSend_loaded_ok
      bug12_cliMisc_loaded_ok)))))

private theorem bug12_extra_loaded_ok :
    bug12LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug12Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliNonProtocolLoaded` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_nonProtocol_loaded_ok :
    bug12LoadedCtx ⊢
      CliNonProtocolLoaded bug12Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug12LoadedCtx_eq]
  refine Entails.trans bug12LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug12_core_loaded_ok
    (dup_entails bug12_panicHook_loaded_ok
      (dup_entails bug12_cryptoFull_loaded_ok
        (dup_entails bug12_protocolExtRo_loaded_ok
          (dup_entails bug12_spqrFull_loaded_ok
            (dup_entails bug12_spqrExtRo_loaded_ok
              (dup_entails bug12_wire_loaded_ok
                (dup_entails bug12_cliAll_loaded_ok
                  bug12_extra_loaded_ok)))))))

private theorem bug12_protocolCore_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolCoreCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolCrypto_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolCryptoCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolCodecsCore_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolCodecs_loaded_plus_ok :
    bug12LoadedCtxPlus ⊢ ProtocolCodecsCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolSession_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolSessionCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolAllocDrop_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolRatchetPqxdh_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolRatchetPqxdhCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_sessionSerialize_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_findRecvChain_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug12Pl :=
  Entails.trans (by extract_loaded_ctx : bug12LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug12Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug12_ratchetPanicLoc_loaded_ok :
    bug12LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug12Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem bug12_protocolExtra_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolExtraCtx bug12Pl := by
  extract_loaded_ctx

private theorem bug12_protocolFmtPrimary_loaded_ok :
    bug12LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug12Pl := by
  extract_loaded_ctx

/-- Spatial projection of `ProtocolCodecsCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_protocolCodecs_loaded_ok :
    bug12LoadedCtx ⊢ ProtocolCodecsCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolCodecs_loaded_plus_ok

/-- Spatial projection of `ProtocolRatchetPqxdhCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_protocolRatchetPqxdh_ok :
    bug12LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolRatchetPqxdh_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_sessionSerialize_ok :
    bug12LoadedCtx ⊢ ProtocolSessionSerializeCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_findRecvChain_ok :
    bug12LoadedCtx ⊢ ProtocolFindRecvChainCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_ratchetPanicLoc_ok :
    bug12LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_protocolCodecsCore_ok :
    bug12LoadedCtx ⊢ ProtocolCodecsCoreCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_protocolSession_ok :
    bug12LoadedCtx ⊢ ProtocolSessionCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_pqxdhCanon_ok :
    bug12LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_edwardsTorsionFree_ok :
    bug12LoadedCtx ⊢ EdwardsTorsionFreeCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliStoresDirPutCtx` from `bug12LoadedCtx` (`0-sorry`). -/
theorem bug12_cliStoresDirPut_ok :
    bug12LoadedCtx ⊢ CliStoresDirPutCtx bug12Pl :=
  bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` for `bug12Pl` (`0-sorry`). -/
theorem bug12_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug12Pl bug12LoadedCtx :=
  { core := bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolCore_loaded_ok
    crypto := bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolCrypto_loaded_ok
    codecsCore := bug12_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug12_protocolSession_ok.trans protocolSessionCtx_to_core
    allocDrop := bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolAllocDrop_loaded_ok
    ratchetCore := bug12_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolExtra_loaded_ok
    fmtPrimary := bug12LoadedCtx_eq ▸ Entails.trans bug12LoadedCtx_to_plus bug12_protocolFmtPrimary_loaded_ok }

/-- Spatial projection of `bug12DecryptSignalAtom`, `bug12ChainCloneAtom`,
`dropSessionStructureAtom`, `dropChainAtom`, and `RatchetTryDecryptNarrowCtx` (`0-sorry`). -/
theorem bug12_ratchetNarrow_loaded_ok :
    bug12LoadedCtx ⊢
      CodeAtomLoaded bug12DecryptSignalAtom bug12Pl ∗
      CodeAtomLoaded bug12ChainCloneAtom bug12Pl ∗
      CodeAtomLoaded dropSessionStructureAtom bug12Pl ∗
      CodeAtomLoaded dropChainAtom bug12Pl ∗
      RatchetTryDecryptNarrowCtx bug12Pl := by
  rw [bug12LoadedCtx_eq]; refine Entails.trans bug12LoadedCtx_to_plus ?_
  dsimp only [RatchetTryDecryptNarrowCtx, CoinsCodeCtx]
  extract_loaded_ctx

private theorem bug12_cliMainData1_loaded_ok :
    bug12LoadedCtx ⊢ CliMainDataCtxPart1 bug12Pl := by
  rw [bug12LoadedCtx_eq]; refine Entails.trans bug12LoadedCtx_to_plus ?_; extract_loaded_ctx

/-- Spatial projection of `StoresTraitVtablesLoaded` directly from `CliMainDataCtxPart1`
(zero `CliHrmLoadedCtx` dependency). -/
theorem bug12_storesTraitVtables_ok :
    bug12LoadedCtx ⊢ StoresTraitVtablesLoaded bug12Pl := by
  have hmain := bug12_cliMainData1_loaded_ok
  have h34 : bug12LoadedCtx ⊢ RODataAtomLoaded sessionStoreVtAtom bug12Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h35 : bug12LoadedCtx ⊢ RODataAtomLoaded identityStoreVtAtom bug12Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h36 : bug12LoadedCtx ⊢ RODataAtomLoaded preKeyStoreVtAtom bug12Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h37 : bug12LoadedCtx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom bug12Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h38 : bug12LoadedCtx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom bug12Pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have hb34 := Entails.trans h34 (roDataAtomLoaded_bounds sessionStoreVtAtom bug12Pl)
  have hb35 := Entails.trans h35 (roDataAtomLoaded_bounds identityStoreVtAtom bug12Pl)
  have hb36 := Entails.trans h36 (roDataAtomLoaded_bounds preKeyStoreVtAtom bug12Pl)
  have hb37 := Entails.trans h37 (roDataAtomLoaded_bounds signedPreKeyStoreVtAtom bug12Pl)
  have hb38 := Entails.trans h38 (roDataAtomLoaded_bounds kyberPreKeyStoreVtAtom bug12Pl)
  have hbAll := dup_entails hb34 (dup_entails hb35 (dup_entails hb36 (dup_entails hb37 hb38)))
  have hbPure : bug12LoadedCtx ⊢ ⌜(bug12Pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug12Pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (bug12Pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug12Pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
      (bug12Pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug12Pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
      (bug12Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug12Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (bug12Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (bug12Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ := by
    refine Entails.trans hbAll ?_
    apply pure_sepConj_elim_left; intro p1
    apply pure_sepConj_elim_left; intro p2
    apply pure_sepConj_elim_left; intro p3
    apply pure_sepConj_elim_left; intro p4
    apply AtomSep.pure_elim; intro p5
    exact pure_intro ⟨p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2⟩
  unfold StoresTraitVtablesLoaded; dsimp only
  refine dup_entails hbPure ?_
  refine dup_entails (Entails.trans h34 (rodata_reloc_sym64 bug12Pl sessionStoreVtAtom 0x18 loadSessionSym)) ?_
  refine dup_entails (Entails.trans h34 (rodata_reloc_sym64 bug12Pl sessionStoreVtAtom 0x20 storeSessionSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug12Pl identityStoreVtAtom 0x18 getIdentityKeyPairSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug12Pl identityStoreVtAtom 0x20 getLocalRegistrationIdSym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug12Pl identityStoreVtAtom 0x28 saveIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug12Pl identityStoreVtAtom 0x30 isTrustedIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (rodata_reloc_sym64 bug12Pl identityStoreVtAtom 0x38 getIdentitySym)) ?_
  refine dup_entails (Entails.trans h36 (rodata_reloc_sym64 bug12Pl preKeyStoreVtAtom 0x18 getPreKeySym)) ?_
  refine dup_entails (Entails.trans h36 (rodata_reloc_sym64 bug12Pl preKeyStoreVtAtom 0x28 removePreKeySym)) ?_
  refine dup_entails (Entails.trans h37 (rodata_reloc_sym64 bug12Pl signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym)) ?_
  refine dup_entails (Entails.trans h38 (rodata_reloc_sym64 bug12Pl kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym)) ?_
  exact Entails.trans h38 (rodata_reloc_sym64 bug12Pl kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug12WritableInit` (`0-sorry`). -/
theorem bug12_writable_ok :
    bug12WritableInit ⊢ LibsignalCliStaticWritable bug12Pl := by
  rw [bug12WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynRatchet.Bug12Carve
