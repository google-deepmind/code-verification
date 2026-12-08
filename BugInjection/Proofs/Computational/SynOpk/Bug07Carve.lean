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
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug07` (`SynOpk.Bug07Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-implicit-reject-mac`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd`,
31 `libsignal_cli_handshake → MutantAtoms`, and 10 `libsignal_cli_ratchet → MutantAtoms`
atoms into `bug07Pl`, transfers the 5 byte-identical recompiled code atoms and 4 `.rodata`
constants, and projects all static loaded/writable contexts needed for `Bug07/DisproofComputational`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug07Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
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
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookWritableInit)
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
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliHrmFmtHelpersCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueChainAtom handshakeDropGlueSpeJtAtom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (codeAtomLoaded_transfer)
open BugInjection.Proofs.Computational.SynOpk.Bug07Atoms (
  bug07Cst16Off40Atom bug07DropPpiAtom bug07DropSpeAtom bug07DropSpeJtAtom bug07Lanon20Atom
  bug07MdpAtom bug07OuterAtom bug07TryDecRecAtom
)

abbrev bug07ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

set_option linter.style.nameCheck false in
elab_static_carve bug07Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug07Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug07Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug07Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug07` `mutantCliElfBytes`. -/
theorem bug07_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug07Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug07LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug07LoadedCtx : SepPersistent bug07LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug07WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug07` `mutantCliElfBytes`. -/
theorem bug07_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug07LoadedCtx ∗ bug07WritableInit) :=
  __static_carve_proof% bug07Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug07Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd`, 31 recompiled
`libsignal_cli_handshake → MutantAtoms`, and 10 recompiled `libsignal_cli_ratchet → MutantAtoms`
atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug07AliasCanonId (id : AtomId) : Option AtomId :=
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
    if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off70Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offc0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offc0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offd0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offd0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offe0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offe0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off8Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off8Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off10Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off18Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off18Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off20Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off20Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off28Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off28Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off30Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off30Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off38Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off38Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off40Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off40Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off50Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off60Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off60Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off68Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off226Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off226Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_4Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8Atom.id
    else none
  else if id.unit == "libsignal_cli_ratchet" then
    if id.idx == LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off20Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off20Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off38Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off40Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off58Atom.id
    else none
  else none

/-- Rebind the aliased `Runtime`, `libsignal_cli_handshake`, and `libsignal_cli_ratchet` atom IDs
in `pl` to their canonical mutant addresses while leaving `symAddr`, `undefWeak`, `gotSlot`,
`veneerAt`, and all other `atomAddr` entries identical. -/
@[expose] def rebindBug07Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug07AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Bug07` `mutantCliElfBytes`. -/
@[expose] def bug07Pl : LinkPlacement :=
  rebindBug07Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug07AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug07Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug07AliasCanonId id).isNone = true) :
    (rebindBug07Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug07Pl
  cases hc : bug07AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug07Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug07Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug07Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug07Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug07Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug07Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug07Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug07Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug07Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug07Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug07Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug07Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug07Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug07Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug07Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug07Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug07Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug07Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug07Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug07Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug07Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug07Pl pl)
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
              exact singleRelocRealizesWord_rebindBug07Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug07Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug07Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug07Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug07Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug07Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug07Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug07Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug07AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug07Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug07Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug07Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug07Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug07AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug07Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug07Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug07Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug07Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug07AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug07Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug07Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug07Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug07Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug07AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug07Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug07Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug07Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug07Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug07Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug07Pl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug07Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug07Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug07Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug07Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug07Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug07_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug07_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug07ReboundLoadedCtx : SepProp :=
  __rebind_bug07_prop% bug07LoadedCtx

private theorem bug07LoadedCtx_eq :
    bug07LoadedCtx = bug07ReboundLoadedCtx :=
  __rebind_bug07_eq% bug07LoadedCtx

private instance instSepPersistentBug07ReboundLoadedCtx :
    SepPersistent bug07ReboundLoadedCtx :=
  bug07LoadedCtx_eq ▸ instSepPersistentBug07LoadedCtx

private def bug07ReboundWritableInit : SepProp :=
  __rebind_bug07_prop% bug07WritableInit

private theorem bug07WritableInit_eq :
    bug07WritableInit = bug07ReboundWritableInit :=
  __rebind_bug07_eq% bug07WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug07Pl`. -/
theorem bug07FullPlacement :
    LibsignalCliFullPlacement bug07Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug07` `mutantCliElfBytes`. -/
theorem bug07TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary bug07Pl := by extract_loaded_ctx)
    (haddr : bug07Pl.atomAddr secondary.id = bug07Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug07Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug07Pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary bug07Pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr bug07Pl (bug07Pl.atomAddr primary.id)
      hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary bug07Pl s = true⌝ ∗
      ptsTo (bug07Pl.atomAddr secondary.id) .discarded s) slice)

private def bug07LoadedCtxPlus : SepProp :=
  bug07ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug07Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug07Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom bug07Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom bug07Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40Atom bug07Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom bug07Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom bug07Pl

private instance instSepPersistentBug07LoadedCtxPlus :
    SepPersistent bug07LoadedCtxPlus := by
  unfold bug07LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug07LoadedCtx_to_plus :
    bug07ReboundLoadedCtx ⊢ bug07LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug07ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug07Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary bug07Pl bug07Pl = true) →
      bug07ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug07Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold bug07LoadedCtxPlus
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom)))))))))))))))

private theorem bug07_core_loaded_ok :
    bug07LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug07Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug07_panicHook_loaded_ok :
    bug07LoadedCtxPlus ⊢ PanicHookLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cryptoFull_loaded_ok :
    bug07LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolExtRo_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolExtRoCtx bug07Pl :=
  protocolExtRoCtx_of_siblings bug07FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug07_spqrFull_loaded_ok :
    bug07LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_spqrExtRo_loaded_ok :
    bug07LoadedCtxPlus ⊢ SpqrExtRoCtx bug07Pl := by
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

private theorem bug07_wire_loaded_ok :
    bug07LoadedCtxPlus ⊢ WireLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliMainCore_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliHrmFmtHelpers_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug07Pl := by
  extract_loaded_ctx

private def Bug07CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem bug07_cliParsePrimary_loaded_ok :
    bug07LoadedCtxPlus ⊢ Bug07CliParsePrimaryCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliParse_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliParseLoadedCtx bug07Pl := by
  refine Entails.trans (dup_entails bug07_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug07CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug07_cliStoresDrop_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliStores_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliStoresLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliSpqrSend_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliMisc_loaded_ok :
    bug07LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug07Pl ∗
      CodeAtomLoaded memsetAtom bug07Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug07Pl ∗
      MallocngExtCodeCtx bug07Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug07Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug07Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug07Pl := by
  extract_loaded_ctx

private theorem bug07_cliAll_loaded_ok :
    bug07LoadedCtxPlus ⊢ CliAllLoadedCtx bug07Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug07_cliMainCore_loaded_ok
    (dup_entails bug07_cliHrmFmtHelpers_loaded_ok
    (dup_entails bug07_cliParse_loaded_ok
    (dup_entails bug07_cliStoresDrop_loaded_ok
    (dup_entails bug07_cliStores_loaded_ok
    (dup_entails bug07_cliSpqrSend_loaded_ok
      bug07_cliMisc_loaded_ok)))))

private def Bug07ExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

private theorem bug07_extraPrimary_loaded_ok :
    bug07LoadedCtxPlus ⊢ Bug07ExtraPrimaryCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_extra_loaded_ok :
    bug07LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug07Pl := by
  refine Entails.trans (dup_entails bug07_extraPrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
      (secondary := LibsignalBinary.Generated.Protocol.str1_1_off4dAtom))) ?_
  unfold Bug07ExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` from `bug07LoadedCtx`. -/
theorem bug07_nonProtocol_loaded_ok :
    bug07LoadedCtx ⊢
      CliNonProtocolLoaded bug07Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug07LoadedCtx_eq]
  refine Entails.trans bug07LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug07_core_loaded_ok
    (dup_entails bug07_panicHook_loaded_ok
      (dup_entails bug07_cryptoFull_loaded_ok
        (dup_entails bug07_protocolExtRo_loaded_ok
          (dup_entails bug07_spqrFull_loaded_ok
            (dup_entails bug07_spqrExtRo_loaded_ok
              (dup_entails bug07_wire_loaded_ok
                (dup_entails bug07_cliAll_loaded_ok
                  bug07_extra_loaded_ok)))))))

private theorem bug07_protocolCore_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolCoreCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolCrypto_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolCryptoCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolCodecsCore_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolCodecs_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolCodecsCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolSession_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolSessionCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolAllocDrop_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolRatchetPqxdh_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolRatchetPqxdhCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_setSessionState_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_sessionSerialize_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_ratchetPanicLoc_loaded_ok :
    bug07LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug07Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem bug07_findRecvChain_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug07Pl :=
  Entails.trans (by extract_loaded_ctx : bug07LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug07Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug07_protocolExtra_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolExtraCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_protocolFmtPrimary_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_tryDecrypt_loaded_plus_ok :
    bug07LoadedCtxPlus ⊢ TryDecryptLoadedCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_pqxdhCanon_loaded_ok :
    bug07LoadedCtxPlus ⊢ ProtocolPqxdhCanonCtx bug07Pl := by
  extract_loaded_ctx

private theorem bug07_edwardsTorsionFree_loaded_ok :
    bug07LoadedCtxPlus ⊢ EdwardsTorsionFreeCtx bug07Pl := by
  extract_loaded_ctx

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug07LoadedCtx`. -/
theorem bug07_protocolCodecsCore_ok :
    bug07LoadedCtx ⊢ ProtocolCodecsCoreCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug07LoadedCtx`. -/
theorem bug07_protocolSession_ok :
    bug07LoadedCtx ⊢ ProtocolSessionCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug07LoadedCtx`. -/
theorem bug07_pqxdhCanon_ok :
    bug07LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_pqxdhCanon_loaded_ok

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug07LoadedCtx`. -/
theorem bug07_edwardsTorsionFree_ok :
    bug07LoadedCtx ⊢ EdwardsTorsionFreeCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_edwardsTorsionFree_loaded_ok

/-- Spatial projection of `CliStoresDirPutCtx` from `bug07LoadedCtx`. -/
theorem bug07_cliStoresDirPut_ok :
    bug07LoadedCtx ⊢ CliStoresDirPutCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCtx` from `bug07LoadedCtx`. -/
theorem bug07_protocolCodecs_ok :
    bug07LoadedCtx ⊢ ProtocolCodecsCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolRatchetPqxdhCtx` from `bug07LoadedCtx`. -/
theorem bug07_protocolRatchetPqxdh_ok :
    bug07LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolRatchetPqxdh_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `bug07LoadedCtx`. -/
theorem bug07_setSessionState_ok :
    bug07LoadedCtx ⊢ ProtocolSetSessionStateCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `bug07LoadedCtx`. -/
theorem bug07_sessionSerialize_ok :
    bug07LoadedCtx ⊢ ProtocolSessionSerializeCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `bug07LoadedCtx`. -/
theorem bug07_findRecvChain_ok :
    bug07LoadedCtx ⊢ ProtocolFindRecvChainCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `bug07LoadedCtx`. -/
theorem bug07_ratchetPanicLoc_ok :
    bug07LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolCoreSubCtxs` from `bug07LoadedCtx`. -/
theorem bug07_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug07Pl bug07LoadedCtx :=
  { core := bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolCore_loaded_ok
    crypto := bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolCrypto_loaded_ok
    codecsCore := bug07_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug07_protocolSession_ok.trans protocolSessionCtx_to_core
    allocDrop := bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolAllocDrop_loaded_ok
    ratchetCore := bug07_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolExtra_loaded_ok
    fmtPrimary := bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_protocolFmtPrimary_loaded_ok }

/-- Spatial projection of `TryDecryptLoadedCtx` from `bug07LoadedCtx`. -/
theorem bug07_tryDecrypt_loaded_ok :
    bug07LoadedCtx ⊢ TryDecryptLoadedCtx bug07Pl :=
  bug07LoadedCtx_eq ▸ Entails.trans bug07LoadedCtx_to_plus bug07_tryDecrypt_loaded_plus_ok

/-- Spatial projection of mutated `decrypt_prekey` outer atom from `bug07LoadedCtx`. -/
theorem bug07_outerAtom_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07OuterAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `message_decrypt_prekey::{closure#0}` atom from `bug07LoadedCtx`. -/
theorem bug07_mdpAtom_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07MdpAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `drop_glue<process_prekey_impl>` atom from `bug07LoadedCtx`. -/
theorem bug07_dropPpiAtom_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07DropPpiAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `try_decrypt_from_record::{closure#0}` atom from `bug07LoadedCtx`. -/
theorem bug07_tryDecRecAtom_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07TryDecRecAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `drop_glue<SignalProtocolError>` atom from `bug07LoadedCtx`. -/
theorem bug07_dropSpeAtom_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07DropSpeAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of `bug07DropSpeJtAtom` via merged clean jump-table `.rodata`. -/
theorem bug07_dropSpeJtAtom_loaded_ok :
    bug07LoadedCtx ⊢ RODataAtomLoaded bug07DropSpeJtAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]
  exact roData_of_merged handshakeDropGlueSpeJtAtom

/-- Spatial projection of `bug07Lanon20Atom` from `bug07LoadedCtx`. -/
theorem bug07_lanon20Atom_loaded_ok :
    bug07LoadedCtx ⊢ RODataAtomLoaded bug07Lanon20Atom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of `bug07Cst16Off40Atom` from `bug07LoadedCtx`. -/
theorem bug07_cst16Off40Atom_loaded_ok :
    bug07LoadedCtx ⊢ RODataAtomLoaded bug07Cst16Off40Atom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `Chain::clone` atom from `bug07LoadedCtx`. -/
theorem bug07_chainClone_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded bug07ChainCloneAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of clean `drop_glue<SessionStructure>` atom from `bug07LoadedCtx`. -/
theorem bug07_dropSs_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of clean `drop_glue<Chain>` atom from `bug07LoadedCtx`. -/
theorem bug07_dropChain_loaded_ok :
    bug07LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug07Pl := by
  rw [bug07LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug07WritableInit`. -/
theorem bug07_writable_ok :
    bug07WritableInit ⊢ LibsignalCliStaticWritable bug07Pl := by
  rw [bug07WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynOpk.Bug07Carve
