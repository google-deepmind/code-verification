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
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug17` (`SynPqxdh.NaturalBug17Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes`
(`natural-17-spqr-initial-min-version-v0-downgrade`) against
`GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd`, 7
`Cli → MutantAtoms`, and 6 `Protocol → MutantAtoms` atoms into `natBug17Pl`, transfers the
byte-identical recompiled code and `.rodata` atoms, and discharges all clean `Cli`/`Protocol`
loaded contexts (including clean `ProtocolPqxdhAcceptCtx`; everything except
`CliHandshakeInitCodeCtx` and the mutated `cst16_off470Atom`) plus `natBug17_initBobCode_loaded_ok`,
`natBug17_ro470_loaded_ok`, and `natBug17_ro490_loaded_ok` (`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool ptsTo)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs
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
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolPqxdhCanonCtx
  ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx ProtocolRatchetCoreCtx ProtocolRootKeyCreateChainCtx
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
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliTryDecryptCodeCtx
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
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob (natBug17Cst470Bytes)

set_option linter.style.nameCheck false in
elab_static_carve natBug17Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __natBug17Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __natBug17Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __natBug17Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug17` (`0-sorry`). -/
theorem natBug17_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  natBug17Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug17LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentNatBug17LoadedCtx : SepPersistent natBug17LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug17WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Natural/Bug17` (`0-sorry`). -/
theorem natBug17_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (natBug17LoadedCtx ∗ natBug17WritableInit) :=
  __static_carve_proof% natBug17Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes natBug17Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd`, 7 recompiled
`Cli → MutantAtoms`, and 6 recompiled `Protocol → MutantAtoms` atoms to their canonical
`MutantPlacement` IDs. -/
@[expose] def natBug17AliasCanonId (id : AtomId) : Option AtomId :=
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
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off62aAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id
    else none
  else none

/-- Concrete `LinkPlacement` for `Natural/Bug17` `mutantCliElfBytes`. -/
@[expose] def natBug17Pl : LinkPlacement :=
  rebindPl natBug17AliasCanonId mutantCliBinPl

private def natBug17ReboundLoadedCtx : SepProp :=
  __rebind_sep_prop% natBug17AliasCanonId natBug17Pl natBug17LoadedCtx

private theorem natBug17LoadedCtx_eq :
    natBug17LoadedCtx = natBug17ReboundLoadedCtx :=
  __rebind_sep_eq% natBug17AliasCanonId natBug17Pl natBug17LoadedCtx

private instance instSepPersistentNatBug17ReboundLoadedCtx :
    SepPersistent natBug17ReboundLoadedCtx :=
  natBug17LoadedCtx_eq ▸ instSepPersistentNatBug17LoadedCtx

private def natBug17ReboundWritableInit : SepProp :=
  __rebind_sep_prop% natBug17AliasCanonId natBug17Pl natBug17WritableInit

private theorem natBug17WritableInit_eq :
    natBug17WritableInit = natBug17ReboundWritableInit :=
  __rebind_sep_eq% natBug17AliasCanonId natBug17Pl natBug17WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `natBug17Pl` (`0-sorry`). -/
theorem natBug17FullPlacement :
    LibsignalCliFullPlacement natBug17Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Natural/Bug17` (`0-sorry`). -/
theorem natBug17TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def natBug17LoadedCtxPlus : SepProp :=
  natBug17ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom natBug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom natBug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom natBug17Pl

private instance instSepPersistentNatBug17LoadedCtxPlus :
    SepPersistent natBug17LoadedCtxPlus := by
  unfold natBug17LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug17LoadedCtx_to_plus :
    natBug17ReboundLoadedCtx ⊢ natBug17LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (natBug17ReboundLoadedCtx ⊢ CodeAtomLoaded primary natBug17Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary natBug17Pl natBug17Pl = true) →
      natBug17ReboundLoadedCtx ⊢ CodeAtomLoaded secondary natBug17Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold natBug17LoadedCtxPlus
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom))))))))))))))

private theorem natBug17_core_loaded_ok :
    natBug17LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded natBug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem natBug17_panicHook_loaded_ok :
    natBug17LoadedCtxPlus ⊢ PanicHookLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_cryptoFull_loaded_ok :
    natBug17LoadedCtxPlus ⊢ CryptoFullLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolExtRo_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolExtRoCtx natBug17Pl :=
  protocolExtRoCtx_of_siblings natBug17FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem natBug17_spqrFull_loaded_ok :
    natBug17LoadedCtxPlus ⊢ SpqrFullLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_spqrExtRo_loaded_ok :
    natBug17LoadedCtxPlus ⊢ SpqrExtRoCtx natBug17Pl :=
  spqrExtRoCtx_of_primary
    (by extract_loaded_ctx : natBug17LoadedCtxPlus ⊢ SpqrExtPrimaryRoCtx natBug17Pl)

private theorem natBug17_wire_loaded_ok :
    natBug17LoadedCtxPlus ⊢ WireLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_cliHrm_loaded_plus_ok :
    natBug17LoadedCtxPlus ⊢ CliHrmLoadedCtx natBug17Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_cliHrm_loaded_ok :
    natBug17LoadedCtx ⊢ CliHrmLoadedCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_cliHrm_loaded_plus_ok

/-- Spatial projection of `CliTryDecryptCodeCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_cliTryDecrypt_loaded_ok :
    natBug17LoadedCtx ⊢ CliTryDecryptCodeCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem natBug17_cliParse_loaded_ok :
    natBug17LoadedCtxPlus ⊢ CliParseLoadedCtx natBug17Pl :=
  cliParseLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug17LoadedCtxPlus ⊢ CliParsePrimaryCtx natBug17Pl)

private theorem natBug17_cliStoresDrop_loaded_ok :
    natBug17LoadedCtxPlus ⊢ CliStoresDropLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_cliStores_loaded_ok :
    natBug17LoadedCtxPlus ⊢ CliStoresLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_cliSpqrSend_loaded_ok :
    natBug17LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_cliMisc_loaded_ok :
    natBug17LoadedCtxPlus ⊢
      MuslAllocDepsCtx natBug17Pl ∗
      CodeAtomLoaded memsetAtom natBug17Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom natBug17Pl ∗
      MallocngExtCodeCtx natBug17Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom natBug17Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom natBug17Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_cliAll_loaded_ok :
    natBug17LoadedCtxPlus ⊢ CliAllLoadedCtx natBug17Pl :=
  cliAllLoadedCtx_of_parts natBug17_cliHrm_loaded_plus_ok natBug17_cliParse_loaded_ok
    natBug17_cliStoresDrop_loaded_ok natBug17_cliStores_loaded_ok natBug17_cliSpqrSend_loaded_ok
    natBug17_cliMisc_loaded_ok

private theorem natBug17_extra_loaded_ok :
    natBug17LoadedCtxPlus ⊢ LibsignalCliExtraLoaded natBug17Pl :=
  extraLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug17LoadedCtxPlus ⊢ ExtraPrimaryCtx natBug17Pl)
    (by extract_loaded_ctx)

/-- Spatial projection of `CliNonProtocolLoaded` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_nonProtocol_loaded_ok :
    natBug17LoadedCtx ⊢
      CliNonProtocolLoaded natBug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus
    (cliNonProtocolLoaded_of_parts natBug17_core_loaded_ok natBug17_panicHook_loaded_ok
      natBug17_cryptoFull_loaded_ok natBug17_protocolExtRo_loaded_ok natBug17_spqrFull_loaded_ok
      natBug17_spqrExtRo_loaded_ok natBug17_wire_loaded_ok natBug17_cliAll_loaded_ok
      natBug17_extra_loaded_ok)

private theorem natBug17_protocolCore_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolCoreCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolCrypto_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolCryptoCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolCodecsCore_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolCodecs_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolCodecsCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolSession_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolSessionCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolAllocDrop_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolAllocDropCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolRatchetCore_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolRatchetCoreCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_derive_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolHandshakeKeysDeriveCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_pqxdhAccept_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolPqxdhAcceptCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_rootKeyCreateChain_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolRootKeyCreateChainCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_findRecvChain_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx natBug17Pl :=
  Entails.trans (by extract_loaded_ctx : natBug17LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug17Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem natBug17_ratchetPanicLoc_loaded_ok :
    natBug17LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx natBug17Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem natBug17_consumeMk_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolConsumeMkCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_setSessionState_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_sessionSerialize_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_ckMsgKeys_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolChainKeyMsgKeysCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_mkgGen_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolMkgGenCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_ckNext_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolChainKeyNextCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolExtra_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolExtraCtx natBug17Pl := by
  extract_loaded_ctx

private theorem natBug17_protocolFmtPrimary_loaded_ok :
    natBug17LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx natBug17Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliStoresDirPutCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_cliStoresDirPut_ok :
    natBug17LoadedCtx ⊢ CliStoresDirPutCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_protocolCodecsCore_ok :
    natBug17LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_protocolSession_ok :
    natBug17LoadedCtx ⊢ ProtocolSessionCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_pqxdhCanon_ok :
    natBug17LoadedCtx ⊢ ProtocolPqxdhCanonCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_edwardsTorsionFree_ok :
    natBug17LoadedCtx ⊢ EdwardsTorsionFreeCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs natBug17Pl natBug17LoadedCtx :=
  protocolCoreSubCtxs_of_parts natBug17LoadedCtx_eq natBug17LoadedCtx_to_plus
    natBug17_protocolCore_loaded_ok natBug17_protocolCrypto_loaded_ok
    natBug17_protocolCodecsCore_ok natBug17_protocolSession_ok
    natBug17_protocolAllocDrop_loaded_ok natBug17_protocolRatchetCore_loaded_ok
    natBug17_protocolExtra_loaded_ok natBug17_protocolFmtPrimary_loaded_ok

/-- Spatial projection of `ProtocolCodecsCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_codecs_ok :
    natBug17LoadedCtx ⊢ ProtocolCodecsCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolHandshakeKeysDeriveCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_derive_ok :
    natBug17LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_derive_loaded_ok

/-- Spatial projection of clean `ProtocolPqxdhAcceptCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_pqxdhAccept_ok :
    natBug17LoadedCtx ⊢ ProtocolPqxdhAcceptCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_pqxdhAccept_loaded_ok

/-- Spatial projection of `ProtocolRootKeyCreateChainCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_rootKeyCreateChain_ok :
    natBug17LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_rootKeyCreateChain_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_findRecvChain_ok :
    natBug17LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_ratchetPanicLoc_ok :
    natBug17LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolConsumeMkCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_consumeMk_ok :
    natBug17LoadedCtx ⊢ ProtocolConsumeMkCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_consumeMk_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_setSessionState_ok :
    natBug17LoadedCtx ⊢ ProtocolSetSessionStateCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_sessionSerialize_ok :
    natBug17LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolChainKeyMsgKeysCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_ckMsgKeys_ok :
    natBug17LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_ckMsgKeys_loaded_ok

/-- Spatial projection of `ProtocolMkgGenCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_mkgGen_ok :
    natBug17LoadedCtx ⊢ ProtocolMkgGenCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_mkgGen_loaded_ok

/-- Spatial projection of `ProtocolChainKeyNextCtx` from `natBug17LoadedCtx` (`0-sorry`). -/
theorem natBug17_ckNext_ok :
    natBug17LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug17Pl :=
  natBug17LoadedCtx_eq ▸ Entails.trans natBug17LoadedCtx_to_plus natBug17_ckNext_loaded_ok

/-- Spatial projection of clean `initialize_bob_session` code atom (`0-sorry`). -/
theorem natBug17_initBobCode_loaded_ok :
    natBug17LoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
        natBug17Pl := by
  rw [natBug17LoadedCtx_eq]
  refine Entails.trans natBug17LoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of the mutated `cst16_off470Atom` bytes (`min_version = V0 = 0#32`)
at `natBug17Pl.atomAddr cst16_off470AtomId` (`0-sorry`). -/
theorem natBug17_ro470_loaded_ok :
    natBug17LoadedCtx ⊢
      ptsTo (natBug17Pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off470AtomId)
        .discarded natBug17Cst470Bytes := by
  rw [natBug17LoadedCtx_eq]
  have hro : natBug17ReboundLoadedCtx ⊢
      RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom natBug17Pl := by
    extract_loaded_ctx
  have hpts := Entails.trans hro
    (roDataAtomLoaded_noRelocs (atom := CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom)
      (by decide) (by decide))
  have haddr : natBug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom.id =
      natBug17Pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off470AtomId := by decide
  have hbs : CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom.bytes =
      natBug17Cst470Bytes := by decide
  rwa [haddr, hbs] at hpts

/-- Spatial projection of the clean `cst16_off490Atom` bytes at `cst16_off490AtomId` (`0-sorry`). -/
theorem natBug17_ro490_loaded_ok :
    natBug17LoadedCtx ⊢
      ptsTo (natBug17Pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off490AtomId)
        .discarded LibsignalBinary.Generated.Protocol.cst16_off490Atom.bytes := by
  rw [natBug17LoadedCtx_eq]
  refine Entails.trans natBug17LoadedCtx_to_plus ?_
  have hro : natBug17LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom natBug17Pl := by
    extract_loaded_ctx
  exact Entails.trans hro
    (roDataAtomLoaded_noRelocs (atom := LibsignalBinary.Generated.Protocol.cst16_off490Atom)
      (by decide) (by decide))

/-- Spatial projection of `LibsignalCliStaticWritable` from `natBug17WritableInit` (`0-sorry`). -/
theorem natBug17_writable_ok :
    natBug17WritableInit ⊢ LibsignalCliStaticWritable natBug17Pl := by
  rw [natBug17WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Carve
