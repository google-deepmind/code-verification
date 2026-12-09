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
# Static ELF64 Carving & Placement Projection for `Natural/Bug16` (`SynPqxdh.NaturalBug16Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`natural-16-spqr-message-key-salt-omitted`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd` and 4
recompiled `Protocol → MutantAtoms` atoms into `natBug16Pl`, transfers the `.rodata` label
(`lanon_..._175`), and discharges all clean `Cli`/`Protocol` loaded contexts plus the mutated
`MessageKeyGenerator::generate_keys` atom (`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Carve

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
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolRatchetCoreCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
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

abbrev natBug16MkgGenAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom

set_option linter.style.nameCheck false in
elab_static_carve natBug16Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __natBug16Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __natBug16Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __natBug16Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug16` (`0-sorry`). -/
theorem natBug16_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  natBug16Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug16LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentNatBug16LoadedCtx : SepPersistent natBug16LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug16WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Natural/Bug16` (`0-sorry`). -/
theorem natBug16_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (natBug16LoadedCtx ∗ natBug16WritableInit) :=
  __static_carve_proof% natBug16Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes natBug16Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and the 4
recompiled `Protocol → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def natBug16AliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    runtimeRustStdAliasCanonId id
  else if id.unit == "libsignal_protocol" then
    if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_373Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_373Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_374Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_374Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.id
    else none
  else none

/-- Concrete `LinkPlacement` for `Natural/Bug16` `mutantCliElfBytes`. -/
@[expose] def natBug16Pl : LinkPlacement :=
  rebindPl natBug16AliasCanonId mutantCliBinPl

private def natBug16ReboundLoadedCtx : SepProp :=
  __rebind_sep_prop% natBug16AliasCanonId natBug16Pl natBug16LoadedCtx

private theorem natBug16LoadedCtx_eq :
    natBug16LoadedCtx = natBug16ReboundLoadedCtx :=
  __rebind_sep_eq% natBug16AliasCanonId natBug16Pl natBug16LoadedCtx

private instance instSepPersistentNatBug16ReboundLoadedCtx :
    SepPersistent natBug16ReboundLoadedCtx :=
  natBug16LoadedCtx_eq ▸ instSepPersistentNatBug16LoadedCtx

private def natBug16ReboundWritableInit : SepProp :=
  __rebind_sep_prop% natBug16AliasCanonId natBug16Pl natBug16WritableInit

private theorem natBug16WritableInit_eq :
    natBug16WritableInit = natBug16ReboundWritableInit :=
  __rebind_sep_eq% natBug16AliasCanonId natBug16Pl natBug16WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `natBug16Pl` (`0-sorry`). -/
theorem natBug16FullPlacement :
    LibsignalCliFullPlacement natBug16Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Natural/Bug16` (`0-sorry`). -/
theorem natBug16TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def natBug16LoadedCtxPlus : SepProp :=
  natBug16ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom natBug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom natBug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom natBug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom natBug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom natBug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom natBug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom natBug16Pl

private instance instSepPersistentNatBug16LoadedCtxPlus :
    SepPersistent natBug16LoadedCtxPlus := by
  unfold natBug16LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug16LoadedCtx_to_plus :
    natBug16ReboundLoadedCtx ⊢ natBug16LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (natBug16ReboundLoadedCtx ⊢ CodeAtomLoaded primary natBug16Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary natBug16Pl natBug16Pl = true) →
      natBug16ReboundLoadedCtx ⊢ CodeAtomLoaded secondary natBug16Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold natBug16LoadedCtxPlus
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
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom)))))))

private theorem natBug16_core_loaded_ok :
    natBug16LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded natBug16Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem natBug16_panicHook_loaded_ok :
    natBug16LoadedCtxPlus ⊢ PanicHookLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_cryptoFull_loaded_ok :
    natBug16LoadedCtxPlus ⊢ CryptoFullLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolExtRo_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolExtRoCtx natBug16Pl :=
  protocolExtRoCtx_of_siblings natBug16FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem natBug16_spqrFull_loaded_ok :
    natBug16LoadedCtxPlus ⊢ SpqrFullLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_spqrExtRo_loaded_ok :
    natBug16LoadedCtxPlus ⊢ SpqrExtRoCtx natBug16Pl :=
  spqrExtRoCtx_of_primary
    (by extract_loaded_ctx : natBug16LoadedCtxPlus ⊢ SpqrExtPrimaryRoCtx natBug16Pl)

private theorem natBug16_wire_loaded_ok :
    natBug16LoadedCtxPlus ⊢ WireLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_cliHrm_loaded_plus_ok :
    natBug16LoadedCtxPlus ⊢ CliHrmLoadedCtx natBug16Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_cliHrm_loaded_ok :
    natBug16LoadedCtx ⊢ CliHrmLoadedCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_cliHrm_loaded_plus_ok

/-- Spatial projection of `CliHandshakeInitCodeCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_cliHandshakeInit_loaded_ok :
    natBug16LoadedCtx ⊢ CliHandshakeInitCodeCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliTryDecryptCodeCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_cliTryDecrypt_loaded_ok :
    natBug16LoadedCtx ⊢ CliTryDecryptCodeCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem natBug16_cliParse_loaded_ok :
    natBug16LoadedCtxPlus ⊢ CliParseLoadedCtx natBug16Pl :=
  cliParseLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug16LoadedCtxPlus ⊢ CliParsePrimaryCtx natBug16Pl)

private theorem natBug16_cliStoresDrop_loaded_ok :
    natBug16LoadedCtxPlus ⊢ CliStoresDropLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_cliStores_loaded_ok :
    natBug16LoadedCtxPlus ⊢ CliStoresLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_cliSpqrSend_loaded_ok :
    natBug16LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_cliMisc_loaded_ok :
    natBug16LoadedCtxPlus ⊢
      MuslAllocDepsCtx natBug16Pl ∗
      CodeAtomLoaded memsetAtom natBug16Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom natBug16Pl ∗
      MallocngExtCodeCtx natBug16Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom natBug16Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom natBug16Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_cliAll_loaded_ok :
    natBug16LoadedCtxPlus ⊢ CliAllLoadedCtx natBug16Pl :=
  cliAllLoadedCtx_of_parts natBug16_cliHrm_loaded_plus_ok natBug16_cliParse_loaded_ok
    natBug16_cliStoresDrop_loaded_ok natBug16_cliStores_loaded_ok natBug16_cliSpqrSend_loaded_ok
    natBug16_cliMisc_loaded_ok

private theorem natBug16_extra_loaded_ok :
    natBug16LoadedCtxPlus ⊢ LibsignalCliExtraLoaded natBug16Pl :=
  extraLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug16LoadedCtxPlus ⊢ ExtraPrimaryCtx natBug16Pl)
    (by extract_loaded_ctx)

/-- Spatial projection of `CliNonProtocolLoaded` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_nonProtocol_loaded_ok :
    natBug16LoadedCtx ⊢
      CliNonProtocolLoaded natBug16Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus
    (cliNonProtocolLoaded_of_parts natBug16_core_loaded_ok natBug16_panicHook_loaded_ok
      natBug16_cryptoFull_loaded_ok natBug16_protocolExtRo_loaded_ok natBug16_spqrFull_loaded_ok
      natBug16_spqrExtRo_loaded_ok natBug16_wire_loaded_ok natBug16_cliAll_loaded_ok
      natBug16_extra_loaded_ok)

private theorem natBug16_protocolCore_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolCoreCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolCrypto_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolCryptoCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolCodecsCore_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolCodecs_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolCodecsCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolSession_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolSessionCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolAllocDrop_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolAllocDropCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolRatchetCore_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolRatchetCoreCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_derive_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolHandshakeKeysDeriveCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_rootKeyCreateChain_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolRootKeyCreateChainCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_findRecvChain_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx natBug16Pl :=
  Entails.trans (by extract_loaded_ctx : natBug16LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug16Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem natBug16_sessionSerialize_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_ckMsgKeys_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolChainKeyMsgKeysCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_ckNext_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolChainKeyNextCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolExtra_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolExtraCtx natBug16Pl := by
  extract_loaded_ctx

private theorem natBug16_protocolFmtPrimary_loaded_ok :
    natBug16LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx natBug16Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliStoresDirPutCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_cliStoresDirPut_ok :
    natBug16LoadedCtx ⊢ CliStoresDirPutCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_protocolCodecsCore_ok :
    natBug16LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_protocolSession_ok :
    natBug16LoadedCtx ⊢ ProtocolSessionCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolCoreSubCtxs` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs natBug16Pl natBug16LoadedCtx :=
  protocolCoreSubCtxs_of_parts natBug16LoadedCtx_eq natBug16LoadedCtx_to_plus
    natBug16_protocolCore_loaded_ok natBug16_protocolCrypto_loaded_ok
    natBug16_protocolCodecsCore_ok natBug16_protocolSession_ok
    natBug16_protocolAllocDrop_loaded_ok natBug16_protocolRatchetCore_loaded_ok
    natBug16_protocolExtra_loaded_ok natBug16_protocolFmtPrimary_loaded_ok

/-- Spatial projection of `ProtocolCodecsCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_codecs_ok :
    natBug16LoadedCtx ⊢ ProtocolCodecsCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolHandshakeKeysDeriveCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_derive_ok :
    natBug16LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_derive_loaded_ok

/-- Spatial projection of `ProtocolRootKeyCreateChainCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_rootKeyCreateChain_ok :
    natBug16LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_rootKeyCreateChain_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_findRecvChain_ok :
    natBug16LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_sessionSerialize_ok :
    natBug16LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolChainKeyMsgKeysCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_ckMsgKeys_ok :
    natBug16LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_ckMsgKeys_loaded_ok

/-- Spatial projection of `ProtocolChainKeyNextCtx` from `natBug16LoadedCtx` (`0-sorry`). -/
theorem natBug16_ckNext_ok :
    natBug16LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug16Pl :=
  natBug16LoadedCtx_eq ▸ Entails.trans natBug16LoadedCtx_to_plus natBug16_ckNext_loaded_ok

/-- Spatial projection of the mutated `MessageKeyGenerator::generate_keys` code atom (`0-sorry`). -/
theorem natBug16_mutantMkgGen_loaded_ok :
    natBug16LoadedCtx ⊢ CodeAtomLoaded natBug16MkgGenAtom natBug16Pl := by
  rw [natBug16LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the `WhisperMessageKeys` `.rodata` atom (`_175Atom`) (`0-sorry`). -/
theorem natBug16_ro175_loaded_ok :
    natBug16LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
        natBug16Pl := by
  rw [natBug16LoadedCtx_eq]
  refine Entails.trans natBug16LoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `natBug16WritableInit` (`0-sorry`). -/
theorem natBug16_writable_ok :
    natBug16WritableInit ⊢ LibsignalCliStaticWritable natBug16Pl := by
  rw [natBug16WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Carve
