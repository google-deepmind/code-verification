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
# Static ELF64 Carving & Placement Projection for `Natural/Bug01` (`SynPqxdh.NaturalBug01Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`natural-01-pqxdh-pqr-chain-key-alias`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd` and 11
recompiled `Protocol → MutantAtoms` atoms into `natBug01Pl`, transfers the 1 byte-identical
recompiled `Protocol` helper (`Vec<u8>::append_elements`) and 2 `.rodata` atoms (`cst16_off4d0`,
`lanon_..._362`), and discharges all clean `Cli`/`Protocol` loaded contexts plus the mutated
`HandshakeKeys::derive` atom (`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Carve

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
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolFindRecvChainCleanCtx
  ProtocolFindRecvChainCtx ProtocolMkgGenCtx ProtocolRatchetCoreCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx protocolFindRecvChainCleanCtx_to_findRecvChain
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
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
)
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

abbrev natBug01DeriveAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom

set_option linter.style.nameCheck false in
elab_static_carve natBug01Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __natBug01Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __natBug01Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __natBug01Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug01` (`0-sorry`). -/
theorem natBug01_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  natBug01Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug01LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentNatBug01LoadedCtx : SepPersistent natBug01LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug01WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Natural/Bug01` (`0-sorry`). -/
theorem natBug01_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (natBug01LoadedCtx ∗ natBug01WritableInit) :=
  __static_carve_proof% natBug01Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes natBug01Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and the 11
recompiled `Protocol → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def natBug01AliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    runtimeRustStdAliasCanonId id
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
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off62aAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id
    else none
  else none

/-- Concrete `LinkPlacement` for `Natural/Bug01` `mutantCliElfBytes`. -/
@[expose] def natBug01Pl : LinkPlacement :=
  rebindPl natBug01AliasCanonId mutantCliBinPl

private def natBug01ReboundLoadedCtx : SepProp :=
  __rebind_sep_prop% natBug01AliasCanonId natBug01Pl natBug01LoadedCtx

private theorem natBug01LoadedCtx_eq :
    natBug01LoadedCtx = natBug01ReboundLoadedCtx :=
  __rebind_sep_eq% natBug01AliasCanonId natBug01Pl natBug01LoadedCtx

private instance instSepPersistentNatBug01ReboundLoadedCtx :
    SepPersistent natBug01ReboundLoadedCtx :=
  natBug01LoadedCtx_eq ▸ instSepPersistentNatBug01LoadedCtx

private def natBug01ReboundWritableInit : SepProp :=
  __rebind_sep_prop% natBug01AliasCanonId natBug01Pl natBug01WritableInit

private theorem natBug01WritableInit_eq :
    natBug01WritableInit = natBug01ReboundWritableInit :=
  __rebind_sep_eq% natBug01AliasCanonId natBug01Pl natBug01WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `natBug01Pl` (`0-sorry`). -/
theorem natBug01FullPlacement :
    LibsignalCliFullPlacement natBug01Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Natural/Bug01` (`0-sorry`). -/
theorem natBug01TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def natBug01LoadedCtxPlus : SepProp :=
  natBug01ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom natBug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom natBug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom natBug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom natBug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom natBug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom natBug01Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom natBug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom natBug01Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom natBug01Pl

private instance instSepPersistentNatBug01LoadedCtxPlus :
    SepPersistent natBug01LoadedCtxPlus := by
  unfold natBug01LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug01LoadedCtx_to_plus :
    natBug01ReboundLoadedCtx ⊢ natBug01LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (natBug01ReboundLoadedCtx ⊢ CodeAtomLoaded primary natBug01Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary natBug01Pl natBug01Pl = true) →
      natBug01ReboundLoadedCtx ⊢ CodeAtomLoaded secondary natBug01Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold natBug01LoadedCtxPlus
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)))))))))

private theorem natBug01_core_loaded_ok :
    natBug01LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded natBug01Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem natBug01_panicHook_loaded_ok :
    natBug01LoadedCtxPlus ⊢ PanicHookLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_cryptoFull_loaded_ok :
    natBug01LoadedCtxPlus ⊢ CryptoFullLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolExtRo_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolExtRoCtx natBug01Pl :=
  protocolExtRoCtx_of_siblings natBug01FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem natBug01_spqrFull_loaded_ok :
    natBug01LoadedCtxPlus ⊢ SpqrFullLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_spqrExtRo_loaded_ok :
    natBug01LoadedCtxPlus ⊢ SpqrExtRoCtx natBug01Pl :=
  spqrExtRoCtx_of_primary
    (by extract_loaded_ctx : natBug01LoadedCtxPlus ⊢ SpqrExtPrimaryRoCtx natBug01Pl)

private theorem natBug01_wire_loaded_ok :
    natBug01LoadedCtxPlus ⊢ WireLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_cliHrm_loaded_plus_ok :
    natBug01LoadedCtxPlus ⊢ CliHrmLoadedCtx natBug01Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_cliHrm_loaded_ok :
    natBug01LoadedCtx ⊢ CliHrmLoadedCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_cliHrm_loaded_plus_ok

/-- Spatial projection of `CliHandshakeInitCodeCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_cliHandshakeInit_loaded_ok :
    natBug01LoadedCtx ⊢ CliHandshakeInitCodeCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliTryDecryptCodeCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_cliTryDecrypt_loaded_ok :
    natBug01LoadedCtx ⊢ CliTryDecryptCodeCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem natBug01_cliParse_loaded_ok :
    natBug01LoadedCtxPlus ⊢ CliParseLoadedCtx natBug01Pl :=
  cliParseLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug01LoadedCtxPlus ⊢ CliParsePrimaryCtx natBug01Pl)

private theorem natBug01_cliStoresDrop_loaded_ok :
    natBug01LoadedCtxPlus ⊢ CliStoresDropLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_cliStores_loaded_ok :
    natBug01LoadedCtxPlus ⊢ CliStoresLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_cliSpqrSend_loaded_ok :
    natBug01LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_cliMisc_loaded_ok :
    natBug01LoadedCtxPlus ⊢
      MuslAllocDepsCtx natBug01Pl ∗
      CodeAtomLoaded memsetAtom natBug01Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom natBug01Pl ∗
      MallocngExtCodeCtx natBug01Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom natBug01Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom natBug01Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_cliAll_loaded_ok :
    natBug01LoadedCtxPlus ⊢ CliAllLoadedCtx natBug01Pl :=
  cliAllLoadedCtx_of_parts natBug01_cliHrm_loaded_plus_ok natBug01_cliParse_loaded_ok
    natBug01_cliStoresDrop_loaded_ok natBug01_cliStores_loaded_ok natBug01_cliSpqrSend_loaded_ok
    natBug01_cliMisc_loaded_ok

private theorem natBug01_extra_loaded_ok :
    natBug01LoadedCtxPlus ⊢ LibsignalCliExtraLoaded natBug01Pl :=
  extraLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug01LoadedCtxPlus ⊢ ExtraPrimaryCtx natBug01Pl)
    (by extract_loaded_ctx)

/-- Spatial projection of `CliNonProtocolLoaded` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_nonProtocol_loaded_ok :
    natBug01LoadedCtx ⊢
      CliNonProtocolLoaded natBug01Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus
    (cliNonProtocolLoaded_of_parts natBug01_core_loaded_ok natBug01_panicHook_loaded_ok
      natBug01_cryptoFull_loaded_ok natBug01_protocolExtRo_loaded_ok natBug01_spqrFull_loaded_ok
      natBug01_spqrExtRo_loaded_ok natBug01_wire_loaded_ok natBug01_cliAll_loaded_ok
      natBug01_extra_loaded_ok)

private theorem natBug01_protocolCore_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolCoreCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolCrypto_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolCryptoCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolCodecsCore_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolCodecs_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolCodecsCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolSession_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolSessionCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolAllocDrop_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolAllocDropCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolRatchetCore_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolRatchetCoreCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_rootKeyCreateChain_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolRootKeyCreateChainCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_findRecvChain_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx natBug01Pl :=
  Entails.trans (by extract_loaded_ctx : natBug01LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug01Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem natBug01_sessionSerialize_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_ckMsgKeys_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolChainKeyMsgKeysCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_mkgGen_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolMkgGenCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_ckNext_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolChainKeyNextCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolExtra_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolExtraCtx natBug01Pl := by
  extract_loaded_ctx

private theorem natBug01_protocolFmtPrimary_loaded_ok :
    natBug01LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx natBug01Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliStoresDirPutCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_cliStoresDirPut_ok :
    natBug01LoadedCtx ⊢ CliStoresDirPutCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_protocolCodecsCore_ok :
    natBug01LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_protocolSession_ok :
    natBug01LoadedCtx ⊢ ProtocolSessionCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolCoreSubCtxs` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs natBug01Pl natBug01LoadedCtx :=
  protocolCoreSubCtxs_of_parts natBug01LoadedCtx_eq natBug01LoadedCtx_to_plus
    natBug01_protocolCore_loaded_ok natBug01_protocolCrypto_loaded_ok
    natBug01_protocolCodecsCore_ok natBug01_protocolSession_ok
    natBug01_protocolAllocDrop_loaded_ok natBug01_protocolRatchetCore_loaded_ok
    natBug01_protocolExtra_loaded_ok natBug01_protocolFmtPrimary_loaded_ok

/-- Spatial projection of `ProtocolCodecsCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_codecs_ok :
    natBug01LoadedCtx ⊢ ProtocolCodecsCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolRootKeyCreateChainCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_rootKeyCreateChain_ok :
    natBug01LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_rootKeyCreateChain_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_findRecvChain_ok :
    natBug01LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_sessionSerialize_ok :
    natBug01LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolChainKeyMsgKeysCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_ckMsgKeys_ok :
    natBug01LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_ckMsgKeys_loaded_ok

/-- Spatial projection of `ProtocolMkgGenCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_mkgGen_ok :
    natBug01LoadedCtx ⊢ ProtocolMkgGenCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_mkgGen_loaded_ok

/-- Spatial projection of `ProtocolChainKeyNextCtx` from `natBug01LoadedCtx` (`0-sorry`). -/
theorem natBug01_ckNext_ok :
    natBug01LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug01Pl :=
  natBug01LoadedCtx_eq ▸ Entails.trans natBug01LoadedCtx_to_plus natBug01_ckNext_loaded_ok

/-- Spatial projection of the mutated `HandshakeKeys::derive` `MutantAtoms` code atom (`0-sorry`). -/
theorem natBug01_mutantDerive_loaded_ok :
    natBug01LoadedCtx ⊢ CodeAtomLoaded natBug01DeriveAtom natBug01Pl := by
  rw [natBug01LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the `INFO_PQXDH` `.rodata` atom (`_362Atom`) (`0-sorry`). -/
theorem natBug01_ro362_loaded_ok :
    natBug01LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
        natBug01Pl := by
  rw [natBug01LoadedCtx_eq]
  refine Entails.trans natBug01LoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `natBug01WritableInit` (`0-sorry`). -/
theorem natBug01_writable_ok :
    natBug01WritableInit ⊢ LibsignalCliStaticWritable natBug01Pl := by
  rw [natBug01WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Carve
