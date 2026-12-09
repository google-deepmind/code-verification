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
public import BugInjection.Proofs.Computational.SynPqxdh.CarveCommon
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug10` (`SynPqxdh.Bug10Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-pqxdh-kem-ss-omitted`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd`, 7
`Cli → MutantAtoms`, and 10 `Protocol → MutantAtoms` atoms into `bug10Pl`, transfers the
byte-identical recompiled code and `.rodata` atoms, and discharges all clean `Cli`/`Protocol`
loaded contexts (everything except the mutated `CliHandshakeInitCodeCtx` and `Pqxdh::accept`)
plus the mutated `Pqxdh::accept` code atom (`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolPqxdhCanonCtx
  ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolRatchetCoreCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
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
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliTryDecryptCodeCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (codeAtomLoaded_transfer)
open BugInjection.Proofs.Computational.SynPqxdh.CarveCommon (
  CliParsePrimaryCtx ExtraPrimaryCtx SpqrExtPrimaryRoCtx
  cliAllLoadedCtx_of_parts cliNonProtocolLoaded_of_parts cliParseLoadedCtx_of_primary
  dup_entails extraLoadedCtx_of_primary protocolCoreSubCtxs_of_parts
  rebindPl roData_of_merged runtimeRustStdAliasCanonId spqrExtRoCtx_of_primary
)

abbrev bug10AcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

set_option linter.style.nameCheck false in
elab_static_carve bug10Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug10Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug10Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug10Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Synthetic/Bug10` (`0-sorry`). -/
theorem bug10_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug10Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug10LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug10LoadedCtx : SepPersistent bug10LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug10WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Synthetic/Bug10` (`0-sorry`). -/
theorem bug10_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug10LoadedCtx ∗ bug10WritableInit) :=
  __static_carve_proof% bug10Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug10Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd`, 7 recompiled
`Cli → MutantAtoms`, and 10 recompiled `Protocol → MutantAtoms` atoms to their canonical
`MutantPlacement` IDs. -/
@[expose] def bug10AliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    runtimeRustStdAliasCanonId id
  else if id.unit == "libsignal_cli_handshake" then
    if id.idx == LibsignalBinary.Generated.Cli.cst8_off48Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_64Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_64Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off3d5Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off43eAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else none
  else if id.unit == "libsignal_protocol" then
    if id.idx == LibsignalBinary.Generated.Protocol.cst16_off470Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off480Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off480Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off490Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off4a0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off4d0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off62aAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id
    else none
  else none

/-- Concrete `LinkPlacement` for `Synthetic/Bug10` `mutantCliElfBytes`. -/
@[expose] def bug10Pl : LinkPlacement :=
  rebindPl bug10AliasCanonId mutantCliBinPl

private def bug10ReboundLoadedCtx : SepProp :=
  __rebind_sep_prop% bug10AliasCanonId bug10Pl bug10LoadedCtx

private theorem bug10LoadedCtx_eq :
    bug10LoadedCtx = bug10ReboundLoadedCtx :=
  __rebind_sep_eq% bug10AliasCanonId bug10Pl bug10LoadedCtx

private instance instSepPersistentBug10ReboundLoadedCtx :
    SepPersistent bug10ReboundLoadedCtx :=
  bug10LoadedCtx_eq ▸ instSepPersistentBug10LoadedCtx

private def bug10ReboundWritableInit : SepProp :=
  __rebind_sep_prop% bug10AliasCanonId bug10Pl bug10WritableInit

private theorem bug10WritableInit_eq :
    bug10WritableInit = bug10ReboundWritableInit :=
  __rebind_sep_eq% bug10AliasCanonId bug10Pl bug10WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug10Pl` (`0-sorry`). -/
theorem bug10FullPlacement :
    LibsignalCliFullPlacement bug10Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Synthetic/Bug10` (`0-sorry`). -/
theorem bug10TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def bug10LoadedCtxPlus : SepProp :=
  bug10ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom bug10Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom bug10Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom bug10Pl

private instance instSepPersistentBug10LoadedCtxPlus :
    SepPersistent bug10LoadedCtxPlus := by
  unfold bug10LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug10LoadedCtx_to_plus :
    bug10ReboundLoadedCtx ⊢ bug10LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug10ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug10Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary bug10Pl bug10Pl = true) →
      bug10ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug10Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold bug10LoadedCtxPlus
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom)
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom))))))))))))))))))

private theorem bug10_core_loaded_ok :
    bug10LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug10Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug10_panicHook_loaded_ok :
    bug10LoadedCtxPlus ⊢ PanicHookLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_cryptoFull_loaded_ok :
    bug10LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolExtRo_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolExtRoCtx bug10Pl :=
  protocolExtRoCtx_of_siblings bug10FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug10_spqrFull_loaded_ok :
    bug10LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_spqrExtRo_loaded_ok :
    bug10LoadedCtxPlus ⊢ SpqrExtRoCtx bug10Pl :=
  spqrExtRoCtx_of_primary (by extract_loaded_ctx : bug10LoadedCtxPlus ⊢ SpqrExtPrimaryRoCtx bug10Pl)

private theorem bug10_wire_loaded_ok :
    bug10LoadedCtxPlus ⊢ WireLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_cliHrm_loaded_plus_ok :
    bug10LoadedCtxPlus ⊢ CliHrmLoadedCtx bug10Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_cliHrm_loaded_ok :
    bug10LoadedCtx ⊢ CliHrmLoadedCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_cliHrm_loaded_plus_ok

/-- Spatial projection of `CliTryDecryptCodeCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_cliTryDecrypt_loaded_ok :
    bug10LoadedCtx ⊢ CliTryDecryptCodeCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug10_cliParse_loaded_ok :
    bug10LoadedCtxPlus ⊢ CliParseLoadedCtx bug10Pl :=
  cliParseLoadedCtx_of_primary
    (by extract_loaded_ctx : bug10LoadedCtxPlus ⊢ CliParsePrimaryCtx bug10Pl)

private theorem bug10_cliStoresDrop_loaded_ok :
    bug10LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_cliStores_loaded_ok :
    bug10LoadedCtxPlus ⊢ CliStoresLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_cliSpqrSend_loaded_ok :
    bug10LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_cliMisc_loaded_ok :
    bug10LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug10Pl ∗
      CodeAtomLoaded memsetAtom bug10Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug10Pl ∗
      MallocngExtCodeCtx bug10Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug10Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug10Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug10Pl := by
  extract_loaded_ctx

private theorem bug10_cliAll_loaded_ok :
    bug10LoadedCtxPlus ⊢ CliAllLoadedCtx bug10Pl :=
  cliAllLoadedCtx_of_parts bug10_cliHrm_loaded_plus_ok bug10_cliParse_loaded_ok
    bug10_cliStoresDrop_loaded_ok bug10_cliStores_loaded_ok bug10_cliSpqrSend_loaded_ok
    bug10_cliMisc_loaded_ok

private theorem bug10_extra_loaded_ok :
    bug10LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug10Pl :=
  extraLoadedCtx_of_primary
    (by extract_loaded_ctx : bug10LoadedCtxPlus ⊢ ExtraPrimaryCtx bug10Pl)
    (by extract_loaded_ctx)

/-- Spatial projection of `CliNonProtocolLoaded` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_nonProtocol_loaded_ok :
    bug10LoadedCtx ⊢
      CliNonProtocolLoaded bug10Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus
    (cliNonProtocolLoaded_of_parts bug10_core_loaded_ok bug10_panicHook_loaded_ok
      bug10_cryptoFull_loaded_ok bug10_protocolExtRo_loaded_ok bug10_spqrFull_loaded_ok
      bug10_spqrExtRo_loaded_ok bug10_wire_loaded_ok bug10_cliAll_loaded_ok
      bug10_extra_loaded_ok)

private theorem bug10_protocolCore_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolCoreCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolCrypto_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolCryptoCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolCodecsCore_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolCodecs_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolCodecsCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolSession_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolSessionCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolAllocDrop_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolRatchetCore_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolRatchetCoreCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_derive_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_initBobSession_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolInitBobSessionCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_rootKeyCreateChain_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolRootKeyCreateChainCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_findRecvChain_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug10Pl :=
  Entails.trans (by extract_loaded_ctx : bug10LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug10Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug10_ratchetPanicLoc_loaded_ok :
    bug10LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug10Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem bug10_consumeMk_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolConsumeMkCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_setSessionState_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_sessionSerialize_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_ckMsgKeys_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolChainKeyMsgKeysCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_mkgGen_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolMkgGenCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_ckNext_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolChainKeyNextCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolExtra_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolExtraCtx bug10Pl := by
  extract_loaded_ctx

private theorem bug10_protocolFmtPrimary_loaded_ok :
    bug10LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug10Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliStoresDirPutCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_cliStoresDirPut_ok :
    bug10LoadedCtx ⊢ CliStoresDirPutCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_protocolCodecsCore_ok :
    bug10LoadedCtx ⊢ ProtocolCodecsCoreCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_protocolSession_ok :
    bug10LoadedCtx ⊢ ProtocolSessionCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_pqxdhCanon_ok :
    bug10LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_edwardsTorsionFree_ok :
    bug10LoadedCtx ⊢ EdwardsTorsionFreeCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug10Pl bug10LoadedCtx :=
  protocolCoreSubCtxs_of_parts bug10LoadedCtx_eq bug10LoadedCtx_to_plus
    bug10_protocolCore_loaded_ok bug10_protocolCrypto_loaded_ok
    bug10_protocolCodecsCore_ok bug10_protocolSession_ok
    bug10_protocolAllocDrop_loaded_ok bug10_protocolRatchetCore_loaded_ok
    bug10_protocolExtra_loaded_ok bug10_protocolFmtPrimary_loaded_ok

/-- Spatial projection of `ProtocolCodecsCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_codecs_ok :
    bug10LoadedCtx ⊢ ProtocolCodecsCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolHandshakeKeysDeriveCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_derive_ok :
    bug10LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_derive_loaded_ok

/-- Spatial projection of `ProtocolInitBobSessionCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_initBobSession_ok :
    bug10LoadedCtx ⊢ ProtocolInitBobSessionCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_initBobSession_loaded_ok

/-- Spatial projection of `ProtocolRootKeyCreateChainCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_rootKeyCreateChain_ok :
    bug10LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_rootKeyCreateChain_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_findRecvChain_ok :
    bug10LoadedCtx ⊢ ProtocolFindRecvChainCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_ratchetPanicLoc_ok :
    bug10LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolConsumeMkCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_consumeMk_ok :
    bug10LoadedCtx ⊢ ProtocolConsumeMkCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_consumeMk_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_setSessionState_ok :
    bug10LoadedCtx ⊢ ProtocolSetSessionStateCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_sessionSerialize_ok :
    bug10LoadedCtx ⊢ ProtocolSessionSerializeCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolChainKeyMsgKeysCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_ckMsgKeys_ok :
    bug10LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_ckMsgKeys_loaded_ok

/-- Spatial projection of `ProtocolMkgGenCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_mkgGen_ok :
    bug10LoadedCtx ⊢ ProtocolMkgGenCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_mkgGen_loaded_ok

/-- Spatial projection of `ProtocolChainKeyNextCtx` from `bug10LoadedCtx` (`0-sorry`). -/
theorem bug10_ckNext_ok :
    bug10LoadedCtx ⊢ ProtocolChainKeyNextCtx bug10Pl :=
  bug10LoadedCtx_eq ▸ Entails.trans bug10LoadedCtx_to_plus bug10_ckNext_loaded_ok

/-- Spatial projection of the mutated `Pqxdh::accept` `MutantAtoms` code atom (`0-sorry`). -/
theorem bug10_mutantAccept_loaded_ok :
    bug10LoadedCtx ⊢ CodeAtomLoaded bug10AcceptAtom bug10Pl := by
  rw [bug10LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the `INFO_PQXDH` `.rodata` atom (`_362Atom`) (`0-sorry`). -/
theorem bug10_ro362_loaded_ok :
    bug10LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
        bug10Pl := by
  rw [bug10LoadedCtx_eq]
  refine Entails.trans bug10LoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of the `Pqxdh::accept` `.rodata` atom (`_400Atom`) (`0-sorry`). -/
theorem bug10_ro400_loaded_ok :
    bug10LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
        bug10Pl := by
  rw [bug10LoadedCtx_eq]
  refine Entails.trans bug10LoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug10WritableInit` (`0-sorry`). -/
theorem bug10_writable_ok :
    bug10WritableInit ⊢ LibsignalCliStaticWritable bug10Pl := by
  rw [bug10WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve
