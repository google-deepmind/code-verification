/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Spec
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Base
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
public import GeneratedLean.PanicHookAtoms -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Whole-Binary Placement, Loaded Context, and Writable Init Bundles (`LibsignalBinary.Proofs.LinkBase`)

Defines `CliAllPlacement`, `CliStoresTraitSymPlacement`, `CliAllLoadedCtx`,
`LibsignalCliFullPlacement`, `LibsignalCliCoreLoaded`, `LibsignalCliStaticLoaded`, and
`LibsignalCliStaticWritable` over `VerifiedLibraries.{MuslRust,Mallocng,RustStd}` and the six
`libsignal-cli` subsystem units (`Runtime`/`PanicHook`, `Wire`, `Crypto`, `Protocol`, `Spqr`, `Cli`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.LinkBase

open Arm64
open AtomSep (SepProp SepPersistent Entails ptsTo)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded GotSlotFrozen RWDataAtomInit BssDataAtomInit
)
open VerifiedLibraries.MuslRust (
  MuslRustStartupPlacement MuslRustStartupGlobalsInit MuslAllocDepsCtx
  startAtom start_cAtom libc_start_mainAtom libc_start_main_stage2Atom libc_start_initAtom
  crtInitCtx crtbegin_initAtom exit_exitAtom funcs_on_exitAtom exitAtom libc_exit_finiAtom
  crtFiniCtx crtbegin_finiAtom stdio_exitAtom close_fileAtom ofl_lockAtom initLibcRustCtx
  doInitCtx doFiniCtx readAtom writeAtom memmoveAtom getauxvalAtom memsetAtom syscallAtom
  errno_locationAtom lockAtom unlockAtom vm_waitAtom syscall_retAtom syscall_cpAtom syscall_cp_cAtom
  mmapAtom mprotectAtom munmapAtom mremapAtom
  builtin_tlsAtom eintr_valid_flagAtom initialized_3266Atom finalized_3275Atom abort_lockAtom
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngLoadedAtoms MallocngGlobalsInit
  MallocngExtPlacement MallocngExtCodeCtx
)
open VerifiedLibraries.RustStd (
  s_00090Atom cb_aarch64_cpu_features_init_array_s8Atom
  rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom
  aarch64_have_lse_atomicsAtom aarch64_cpu_featuresAtom
  aarch64_cas4_acqAtom aarch64_swp4_relAtom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
  memrchrSym rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookPlacement PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WirePlacement WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement CryptoLoadedCtx CryptoWritableInit
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullPlacement CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPqxdhCanonPlacement
)
open LibsignalBinary.Proofs.Protocol.Spec (ProtocolPlacement)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx ProtocolExtRoCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrPlacement SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliPlacement CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsPlacement)
open LibsignalBinary.Proofs.Cli.IoBase (IoPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  CliMainCoreLoadedCtx CliHrmFmtHelpersCtx
)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresDirPutCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  chainKeyNextChainKeySym CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (KeygenCryptoPlacement KeygenCryptoPrimaryCtx)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (ProtocolKeygenPlacement ProtocolKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom
)
open LibsignalBinary.Generated.Cli (
  cst16_off0Atom cst16_off10Atom
  libsignal_cli_ratchet_cst16_off30Atom libsignal_cli_handshake_cst16_off20Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
  rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom
  rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom
  rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom
  rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom
  rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom
  rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom
)

/-! ## 1. Whole-CLI Placement (`CliAllPlacement`, `CliStoresTraitSymPlacement`) & `CliAllLoadedCtx` -/

/-- Complete static placement invariants across `Cli` (`Base`, `Io`, `Coins`, `Parse`, `StoresDrop`,
`Stores`, `SpqrSend`, `Handshake`/`Ratchet`/`Main`), `MuslRust` leaves, `Mallocng` ext, `RustStd`
`.init_array` CPU feature constructors, `features_aes::STORAGE`, and `MAX_LOG_LEVEL_FILTER`. -/
structure CliAllPlacement (pl : LinkPlacement) : Prop where
  hrm : CliHrmPlacement pl := by exact {}
  mallocngExt : MallocngExtPlacement pl := by exact {}
  sym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by decide
  sym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by decide
  sym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by decide
  ndef_vw : pl.undefWeak "__vm_wait" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by decide
  sym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by decide
  sym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by decide
  sym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by decide
  ven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by decide
  ven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by decide
  ven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by decide
  ven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by decide
  ven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by decide
  ven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by decide
  ven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by decide
  sym_memrchr :
    pl.symAddr memrchrSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id := by decide
  sym_grow_one_dir_entry :
    pl.symAddr growOneDirEntrySym =
      pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom.id := by decide
  shf_cst16_off10 :
    pl.atomAddr cst16_off10Atom.id = pl.atomAddr cst16_off0Atom.id := by decide
  ro_ratchet_cst16_off30 :
    pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id =
      pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id := by decide
  sym_init_cpu_features :
    pl.symAddr "__init_cpu_features" = pl.atomAddr init_cpu_featuresAtom.id := by decide
  ven_lse_aux : pl.veneerAt init_have_lse_atomicsAtom.id 0x8 = none := by decide
  ven_cpu_aux1 : pl.veneerAt init_cpu_featuresAtom.id 0x1c = none := by decide
  ven_cpu_aux2 : pl.veneerAt init_cpu_featuresAtom.id 0x28 = none := by decide
  ven_cpu_ctor : pl.veneerAt init_cpu_featuresAtom.id 0x44 = none := by decide
  sym_aes_storage :
    pl.symAddr featuresAesStorageSym =
      pl.atomAddr rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom.id := by decide
  sym_max_log_filter :
    pl.symAddr maxLogLevelFilterSym =
      pl.atomAddr rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom.id := by decide

theorem CliAllPlacement.cli {pl : LinkPlacement} (h : CliAllPlacement pl) : CliPlacement pl := h.hrm.cli
theorem CliAllPlacement.io {pl : LinkPlacement} (h : CliAllPlacement pl) : IoPlacement pl := h.hrm.io
theorem CliAllPlacement.coins {pl : LinkPlacement} (h : CliAllPlacement pl) : CoinsPlacement pl := h.hrm.coins
theorem CliAllPlacement.storesDrop {pl : LinkPlacement} (h : CliAllPlacement pl) : CliStoresDropPlacement pl :=
  ⟨h.hrm.runtime, h.hrm.no_veneers⟩
theorem CliAllPlacement.parse {pl : LinkPlacement} (h : CliAllPlacement pl) : CliParsePlacement pl :=
  ⟨h.hrm.runtime, h.hrm.no_veneers, h.hrm.sym_memcpy, h.sym_memrchr, h.sym_grow_one_dir_entry, h.hrm.cli.sym_read_file⟩
theorem CliAllPlacement.stores {pl : LinkPlacement} (h : CliAllPlacement pl) : CliStoresPlacement pl :=
  ⟨h.hrm.runtime, h.hrm.no_veneers, h.hrm.sym_memcpy, h.sym_grow_one_dir_entry, h.hrm.cli.sym_read_file, h.shf_cst16_off10⟩
theorem CliAllPlacement.spqrSend {pl : LinkPlacement} (h : CliAllPlacement pl) : CliSpqrSendPlacement pl :=
  ⟨h.hrm.runtime, h.hrm.coins, h.hrm.no_veneers, h.hrm.sym_memcpy, h.hrm.coins.sym_memset, h.ro_ratchet_cst16_off30⟩

/-- Symbol-to-atom placement equalities for the 12 async storage-trait methods on `SessionFiles`,
`IdentityFiles`, `SignedPreKeyFiles`, `OneTimePreKeyFiles`, and `KyberPreKeyFiles`. -/
structure CliStoresTraitSymPlacement (pl : LinkPlacement) : Prop where
  sym_load_session :
    pl.symAddr "_RNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session" =
      pl.atomAddr rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom.id := by decide
  sym_store_session :
    pl.symAddr "_RNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session" =
      pl.atomAddr rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom.id := by decide
  sym_get_id_kp :
    pl.symAddr "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair" =
      pl.atomAddr rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom.id := by decide
  sym_get_local_reg :
    pl.symAddr "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id" =
      pl.atomAddr rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom.id := by decide
  sym_save_identity :
    pl.symAddr "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity" =
      pl.atomAddr rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom.id := by decide
  sym_is_trusted_id :
    pl.symAddr "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity" =
      pl.atomAddr rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom.id := by decide
  sym_get_identity :
    pl.symAddr "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity" =
      pl.atomAddr rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom.id := by decide
  sym_get_spk :
    pl.symAddr "_RNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key" =
      pl.atomAddr rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom.id := by decide
  sym_get_opk :
    pl.symAddr "_RNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key" =
      pl.atomAddr rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom.id := by decide
  sym_remove_opk :
    pl.symAddr "_RNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key" =
      pl.atomAddr rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom.id := by decide
  sym_get_kpk :
    pl.symAddr "_RNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key" =
      pl.atomAddr rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom.id := by decide
  sym_mark_kpk :
    pl.symAddr "_RNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used" =
      pl.atomAddr rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom.id := by decide

/-- Complete persistent carved code & `.rodata` bundle for `Cli`, `MuslAllocDeps`, `Mallocng` ext,
and `RustStd` `.init_array` CPU feature constructors (100% primary carved atoms). -/
@[expose] def CliAllLoadedCtx (pl : LinkPlacement) : SepProp :=
  CliMainCoreLoadedCtx pl ∗
  CliHrmFmtHelpersCtx pl ∗
  CliParseLoadedCtx pl ∗
  CliStoresDropLoadedCtx pl ∗
  CliStoresLoadedCtx pl ∗
  CliSpqrSendLoadedCtx pl ∗
  MuslAllocDepsCtx pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  MallocngExtCodeCtx pl ∗
  CodeAtomLoaded init_have_lse_atomicsAtom pl ∗
  CodeAtomLoaded init_cpu_featuresAtom pl ∗
  CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl

set_option synthInstance.maxSize 1024 in
instance instSepPersistentCliAllLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliAllLoadedCtx pl) := by
  unfold CliAllLoadedCtx; infer_instance

theorem cliAllLoadedCtx_to_mainCore {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CliMainCoreLoadedCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_fmtHelpers {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CliHrmFmtHelpersCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_parse {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CliParseLoadedCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_storesDrop {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CliStoresDropLoadedCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_stores {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CliStoresLoadedCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_spqrSend {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CliSpqrSendLoadedCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_muslAllocDeps {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ MuslAllocDepsCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)
theorem cliAllLoadedCtx_to_mallocngExt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ MallocngExtCodeCtx pl :=
  Entails.trans h (by unfold CliAllLoadedCtx; sep_cancel)

/-! ## 2. Whole-Binary Placement, Loaded Context, & Writable Init Bundles -/

/-- Supplementary static placement invariants for CRT startup (`__errno_location`, `getauxval`,
`memset`, `__environ`), `MAX_LOG_LEVEL_FILTER` alignment, `PanicHookExtraPlacement`,
`CliSpqrPanicPlacement`, and `ProtocolRatchetPanicPlacement` (all `by decide`). -/
structure LibsignalCliExtraPlacement (pl : LinkPlacement) : Prop where
  sym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_getauxval : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id := by decide
  ven_getauxval_errno : pl.veneerAt getauxvalAtom.id 0x48 = none := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide
  ven_memmove_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none := by decide
  log_filter_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide
  environ_align : (pl.symAddr "__environ").toNat % 8 = 0 := by decide
  environ_bound : (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64 := by decide
  lanon_381_ne0 :
    pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64 := by decide
  sym_tls_local_panic_count :
    pl.symAddr "_RNvNCNKNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL" = 0x40#64 := by decide
  sym_tls_current :
    pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std6thread7current7CURRENT" = 0x50#64 := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_lse :
    pl.symAddr "__aarch64_have_lse_atomics" =
      pl.atomAddr aarch64_have_lse_atomicsAtom.id := by decide
  sym_cas4_acq :
    pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id := by decide
  sym_swp4_rel :
    pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id := by decide
  sym_fmt_pad :
    pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id := by decide
  sym_fmt_write_str :
    pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id := by decide
  sym_str_display :
    pl.symAddr "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id := by decide
  sym_u32_display :
    pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id := by decide
  alias_stderr_write_all :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id =
      pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id := by decide
  alias_stderr_write_fmt :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id =
      pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id := by decide
  alias_drop_io_result :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id =
      pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id := by decide
  alias_do_reserve :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id := by decide
  alias_lanon_381 :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id =
      pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id := by decide
  alias_lanon_203 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id := by decide
  alias_str_any_type_id :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom.id := by decide
  alias_lanon_567 :
    pl.atomAddr LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id := by decide
  broken_pipe_align8 :
    (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id).toNat % 8 = 0 := by decide
  broken_pipe_bound :
    (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id).toNat + 124 ≤ 2 ^ 64 := by decide
  lanon_221_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id ≠ 0#64 := by decide
  lanon_228_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id ≠ 0#64 := by decide
  sym_format_inner :
    pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id := by decide
  sym_display_u8 :
    pl.symAddr "_RNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmt" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id := by decide
  sym_pk1 :
    pl.symAddr "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1" =
      pl.atomAddr LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom.id := by decide
  sym_pk2 :
    pl.symAddr "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2" =
      pl.atomAddr LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom.id := by decide
  lanon_124_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id ≠ 0#64 := by decide
  lanon_125_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom.id ≠ 0#64 := by decide
  str_off271_ne0 :
    pl.atomAddr LibsignalBinary.Generated.Runtime.str1_1_off271Atom.id ≠ 0#64 := by decide
  sym_ck_next_chain_key :
    pl.symAddr chainKeyNextChainKeySym =
      pl.atomAddr LibsignalBinary.Generated.Protocol.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom.id := by decide
  no_ven_ck_panic :
    pl.veneerAt LibsignalBinary.Generated.Protocol.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom.id 0x70 = none := by decide
  no_ven_nki_panic :
    pl.veneerAt LibsignalBinary.Generated.Spqr.rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtom.id 0x10c = none := by decide
  no_ven_recv_panic_166 :
    pl.veneerAt LibsignalBinary.Generated.Spqr.rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8recv_keyAtom.id 0x4c0 = none := by decide
  no_ven_recv_panic_155 :
    pl.veneerAt LibsignalBinary.Generated.Spqr.rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8recv_keyAtom.id 0x4d8 = none := by decide
  no_ven_recv_panic_164 :
    pl.veneerAt LibsignalBinary.Generated.Spqr.rNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8recv_keyAtom.id 0x4f0 = none := by decide
  no_ven_ek_ct2_panic :
    pl.veneerAt LibsignalBinary.Generated.Spqr.rNvMs2_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_17EkSentCt1Received14recv_ct2_chunkAtom.id 0x8e4 = none := by decide
  ro145_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom.id ≠ 0#64 := by decide
  ro155_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id ≠ 0#64 := by decide
  ro160_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom.id ≠ 0#64 := by decide
  ro164_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id ≠ 0#64 := by decide
  ro166_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id ≠ 0#64 := by decide
  ro_str761_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.str1_1_off761Atom.id ≠ 0#64 := by decide
  ro_str811_nz :
    pl.atomAddr LibsignalBinary.Generated.Spqr.str1_1_off811Atom.id ≠ 0#64 := by decide
  ro287_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id ≠ 0#64 := by decide
  ro288_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id ≠ 0#64 := by decide
  ro293_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id ≠ 0#64 := by decide
  ro294_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id ≠ 0#64 := by decide
  ro321_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id ≠ 0#64 := by decide
  ro_str5a1_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom.id ≠ 0#64 := by decide
  ro_str4d_nz :
    pl.atomAddr LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.id ≠ 0#64 := by decide

/-- Combined static placement invariants across `MuslRust`, `Mallocng`, `RustStd`, `PanicHook`, and
all six `libsignal-cli` subsystem units (`Runtime`, `Wire`, `Crypto`, `Protocol`, `Spqr`, `Cli`),
plus `.init_array` / `.fini_array` and TLS slot layout. -/
structure LibsignalCliFullPlacement (pl : LinkPlacement) (entryAddr : BitVec 64) : Prop where
  startup : MuslRustStartupPlacement pl := by exact {}
  mallocng : MallocngPlacement pl := by exact {}
  runtime : RuntimePlacement pl := by exact {}
  panicHook : PanicHookPlacement pl := by exact {}
  wire : WirePlacement pl := by exact {}
  crypto : CryptoSampleNttPlacement pl := by exact {}
  cryptoFull : CryptoFullPlacement pl := by exact {}
  protocol : ProtocolPlacement pl := by exact {}
  protocolFull : ProtocolFullPlacement pl := by exact {}
  spqr : SpqrPlacement pl := by exact {}
  spqrFull : SpqrFullPlacement pl := by exact {}
  cli : CliPlacement pl := by exact {}
  cliAll : CliAllPlacement pl := by exact {}
  cliStoresSyms : CliStoresTraitSymPlacement pl := by exact {}
  extra : LibsignalCliExtraPlacement pl := by exact {}
  keygenCrypto : KeygenCryptoPlacement pl := by exact {}
  protocolKeygen : ProtocolKeygenPlacement pl := by exact {}
  cliKeygen : CliKeygenPlacement pl := by exact {}
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide
  sym_syscall : pl.symAddr "syscall" = pl.atomAddr syscallAtom.id := by decide
  ven_syscall_ret : pl.veneerAt syscallAtom.id 0x50 = none := by decide
  entry_eq : entryAddr = pl.atomAddr startAtom.id := by decide
  entry_ge_mmap_min : MMAP_MIN_ADDR ≤ entryAddr.toNat := by decide
  tp_tls_bound :
    (VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64).toNat +
      80 ≤ 2 ^ 64 := by decide
  eintr_align : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 := by decide
  reg_frame_zero : pl.symAddr "__register_frame_info" = 0#64 := by decide
  cxa_fin_zero : pl.symAddr "__cxa_finalize" = 0#64 := by decide
  dereg_frame_zero : pl.symAddr "__deregister_frame_info" = 0#64 := by decide
  init_arr0 :
    pl.atomAddr s_00090Atom.id = pl.symAddr "__init_array_start" := by decide
  init_arr1 :
    pl.atomAddr crtbegin_initAtom.id = pl.symAddr "__init_array_start" + 8#64 := by decide
  init_arr2 :
    pl.atomAddr cb_aarch64_cpu_features_init_array_s8Atom.id =
      pl.symAddr "__init_array_start" + 16#64 := by decide
  fini_arr0 :
    pl.atomAddr crtbegin_finiAtom.id = pl.symAddr "__fini_array_start" := by decide

/-- Core startup, CRT, `MuslRust`, `Mallocng`, `Runtime`, `Cli`, and `CryptoLoadedCtx` bundle carved
from the static `libsignal-cli` ELF64 image. -/
@[expose] def LibsignalCliCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  CodeAtomLoaded startAtom pl ∗
  CodeAtomLoaded start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  CodeAtomLoaded libc_start_mainAtom pl ∗
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  CodeAtomLoaded libc_start_initAtom pl ∗
  crtInitCtx pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  RODataAtomLoaded s_00090Atom pl ∗
  RODataAtomLoaded crtbegin_initAtom pl ∗
  RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  crtFiniCtx pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  RODataAtomLoaded crtbegin_finiAtom pl ∗
  CodeAtomLoaded stdio_exitAtom pl ∗
  CodeAtomLoaded close_fileAtom pl ∗
  CodeAtomLoaded ofl_lockAtom pl ∗
  initLibcRustCtx pl ∗
  doInitCtx pl ∗
  doFiniCtx pl ∗
  MuslAllocDepsCtx pl ∗
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  CodeAtomLoaded syscallAtom pl ∗
  MallocngLoadedAtoms pl ∗
  RuntimeLoadedCtx pl ∗
  CliLoadedCtx pl ∗
  CryptoLoadedCtx pl

instance instSepPersistentLibsignalCliCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) :
    SepPersistent (LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) := by
  unfold LibsignalCliCoreLoaded
  infer_instance

/-- Primary carved atoms for `PanicHookExtraCtx`, `sckaKeyInfoAtom`, `CliSpqrPanicRoCtx`, and
`ProtocolRatchetPanicRoCtx` (`29` primary static entries). -/
@[expose] def LibsignalCliExtraLoaded (pl : LinkPlacement) : SepProp :=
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
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom pl

set_option synthInstance.maxSize 2048 in
instance instSepPersistentLibsignalCliExtraLoaded (pl : LinkPlacement) :
    SepPersistent (LibsignalCliExtraLoaded pl) := by
  unfold LibsignalCliExtraLoaded
  infer_instance

/-- Persistent `.rodata` atoms for the two line-sensitive `double_ratchet.rs` panic `Location`
descriptors (`_288`, `_294`), kept in `LibsignalCliStaticLoaded` and omitted from
`LibsignalCliExtraLoaded` / `CliNonProtocolLoaded`. -/
@[expose] def LibsignalCliRatchetPanicLocLoaded (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom pl

instance instSepPersistentLibsignalCliRatchetPanicLocLoaded (pl : LinkPlacement) :
    SepPersistent (LibsignalCliRatchetPanicLocLoaded pl) := by
  unfold LibsignalCliRatchetPanicLocLoaded
  infer_instance

/-- Complete persistent code, `.rodata`, `.data.rel.ro`, GOT, `.phdr`, and `PT_TLS` `.tdata` bundle
carved from the static `libsignal-cli` ELF64 image across `LibsignalCliCoreLoaded`, `PanicHook`,
`Crypto`, `Protocol`, `Spqr`, `Wire`, `Cli`, and `LibsignalCliExtraLoaded`. -/
@[expose] def LibsignalCliStaticLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗
  PanicHookLoadedCtx pl ∗
  CryptoFullLoadedCtx pl ∗
  EdwardsTorsionFreeCtx pl ∗
  ⌜EdwardsTorsionFreePlacement pl ∧ ProtocolPqxdhCanonPlacement pl⌝ ∗
  ProtocolFullLoadedCtx pl ∗
  ProtocolExtRoCtx pl ∗
  SpqrFullLoadedCtx pl ∗
  SpqrExtRoCtx pl ∗
  WireLoadedCtx pl ∗
  CliAllLoadedCtx pl ∗
  CliStoresDirPutCtx pl ∗
  CliHrmLoadedCtx pl ∗
  CliHandshakeInitCodeCtx pl ∗
  CliTryDecryptCodeCtx pl ∗
  LibsignalCliExtraLoaded pl ∗
  LibsignalCliRatchetPanicLocLoaded pl ∗
  KeygenCryptoPrimaryCtx pl ∗
  ProtocolKeygenLoadedCtx pl ∗
  CliKeygenLoadedCtx pl

set_option synthInstance.maxSize 2048 in
instance instSepPersistentLibsignalCliStaticLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) :
    SepPersistent (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) := by
  unfold LibsignalCliStaticLoaded
  infer_instance

theorem libsignalCliStaticLoaded_to_core {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_ratchetPanicLoc {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ LibsignalCliRatchetPanicLocLoaded pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_panicHook {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ PanicHookLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_cryptoFull {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CryptoFullLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_edwardsTorsionFree {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ EdwardsTorsionFreeCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_pqxdhCanonPl {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ ⌜EdwardsTorsionFreePlacement pl ∧ ProtocolPqxdhCanonPlacement pl⌝ :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_protocolFull {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ ProtocolFullLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_protocolExtRo {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ ProtocolExtRoCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_spqrFull {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ SpqrFullLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_spqrExtRo {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ SpqrExtRoCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_wire {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ WireLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_cliAll {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliAllLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_cliStoresDirPut {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliStoresDirPutCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_hrm {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliHrmLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_handshakeInit {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliHandshakeInitCodeCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_tryDecrypt {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliTryDecryptCodeCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_extra {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ LibsignalCliExtraLoaded pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_keygenCryptoPrimary {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ KeygenCryptoPrimaryCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_protocolKeygen {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ ProtocolKeygenLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_cliKeygen {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CliKeygenLoadedCtx pl :=
  Entails.trans h (by unfold LibsignalCliStaticLoaded; sep_cancel)

theorem libsignalCliStaticLoaded_to_syscall {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (h : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ CodeAtomLoaded syscallAtom pl :=
  Entails.trans (libsignalCliStaticLoaded_to_core h)
    (by unfold LibsignalCliCoreLoaded; sep_cancel)

/-- Writable `.data` and `.bss` globals of `RustStd` and `PanicHook` linked into `#![no_main]`
`libsignal-cli.elf`. -/
@[expose] def LibsignalCliRustStdWritable (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
  BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
  PanicHookWritableInit pl ∗
  BssDataAtomInit aarch64_have_lse_atomicsAtom pl ∗
  BssDataAtomInit aarch64_cpu_featuresAtom pl

/-- Writable `.data` and zero-filled `.bss` globals of `MuslRust` linked into `libsignal-cli.elf`
(including `__abort_lock`). -/
@[expose] def MuslRustWritableInit (pl : LinkPlacement) : SepProp :=
  MuslRustStartupGlobalsInit pl ∗
  BssDataAtomInit initialized_3266Atom pl ∗
  BssDataAtomInit finalized_3275Atom pl ∗
  BssDataAtomInit eintr_valid_flagAtom pl ∗
  BssDataAtomInit abort_lockAtom pl

/-- Initial writable `.data` and zero-filled `.bss` globals required at `execve(2)` entry of
`libsignal-cli.elf`. -/
@[expose] def LibsignalCliStaticWritable (pl : LinkPlacement) : SepProp :=
  MuslRustWritableInit pl ∗
  MallocngGlobalsInit pl ∗
  LibsignalCliRustStdWritable pl ∗
  CryptoWritableInit pl ∗
  SpqrWritableInit pl ∗
  CliWritableInit pl

end LibsignalBinary.Proofs.LinkBase
