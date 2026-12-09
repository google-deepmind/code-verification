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
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid
public import BugInjection.Proofs.Computational.Tier1b.StripExecCarve
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Crypto.Symtab.Top

/-!
# Stripped-Execute Static ELF64 Carving & Placement Projection for `Synthetic/Bug17` (`Bug17.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-pre-abort-stdout-exfil`)
under `stripExecMem (inRange 0x29f000 0x2d7000)` (`Perm.rx → Perm.ro` over `[0x29f000, 0x2d7000)`):
- Skips all 21 `libcrux_ml_kem` / `libcrux_sha3` code atoms in `[0x29f000, 0x2d7000)` so any
  execution verified on the stripped state is mathematically guaranteed to avoid fetching bytes in
  `[0x29f000, 0x2d7000)`.
- Aliases the 5 standard `Runtime → RustStd` code atoms and the 39 recompiled
  `libsignal_cli → MutantAtoms` atoms (21 unchanged code via `codeAtom_xfer`, mutated `mainAtom`,
  11 relocation-free `.rodata` via `roData_of_merged`, and 6 relocated `.rodata` via
  `roData_xfer_relocs`).
- Certifies `NoWeirdExec` (`bug17_exec_are_rx`), `CryptoSampleNttSymtab` (`bug17_sampleNtt_symtab`),
  and `¬ CliReachesSampleNttStuck` (`bug17_not_reaches_sampleNtt`) via 2 direct `inRange` checks
  (`from_seed`, `encapsulate1`) and 3 `MOV* + B target` trampoline checks
  (`mlkemDecaps`, `kyberDecaps`, `kyberEncaps`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug17.Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memcpyAtom memmoveAtom memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinHdrBytes mutantCliBinPhdrBytes
  mutantCliBinPtTlsInitBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinTlsVaddr mutantCliBinTlsIdx mutantCliBinFileSize mutantCliBinSymStart
)
open CryptoVerification.SignalSession (Inputs CliReachesSampleNttStuck cliProcessInputs)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookWritableInit)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttSymtab CryptoWritableInit fastCheckSampleNttSymtab
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoSymPrimaryCtx Curve25519PrimaryCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliIoCodeCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliMainDataCtx CliHandshakeCodeCtx CliHandshakeDataCtx
  CliRatchetCodeCtx CliRatchetDataCtx CliTryDecryptCodeCtx
  cliHrmLoadedCtx_to_fmtHelpers cliHrmLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolNoMlKemLoaded LibsignalCliCoreNoMlKemNoMainLoaded LibsignalCliExtraNoMlKemLoaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs protocolCoreSubCtxs_of_full
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement MuslRustWritableInit LibsignalCliRustStdWritable
  LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantCarveBase (
  MutantCliParsePrimaryCtx codeAtom_xfer dup_entails rebindPl rebindSepTreeWith
  roData_of_merged roData_xfer_relocs runtimeStdAliasCanonId
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantStartupCoreLoaded MutantStartupCliCtx
)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  inRange stripExecMem checkPhdrsExecAreRx parse_execAreRx not_reaches_mov_trampoline isMovXWord
)
open BugInjection.Proofs.Computational.Tier1b.StripExecCarve (
  rxWordAt_of_phdrMapsFileSlice_rx
)

abbrev bug17StripLo : Nat := 0x29f000
abbrev bug17StripHi : Nat := 0x2d7000

abbrev bug17MainAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.mainAtom

abbrev bug17PanicStrAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_98Atom

abbrev bug17PanicLocAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_99Atom

abbrev bug17CliSrcStrAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.str1_1_off10cAtom

set_option linter.style.nameCheck false in
elab_static_carve bug17Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug17Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__strip_exec_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig
        0x29f000 0x2d7000) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug17Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__strip_exec_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig
        0x29f000 0x2d7000) :=
  checkSliceTree_sound __bug17Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug17` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug17_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241b10#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug17Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved under `stripExecMem (inRange 0x29f000 0x2d7000)`. -/
@[expose] def bug17LoadedCtx : SepProp :=
  __strip_exec_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig
    0x29f000 0x2d7000

instance instSepPersistentBug17LoadedCtx : SepPersistent bug17LoadedCtx :=
  __strip_exec_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig
    0x29f000 0x2d7000

/-- Balanced writable `WritableInit` tree carved under `stripExecMem (inRange 0x29f000 0x2d7000)`. -/
@[expose] def bug17WritableInit : SepProp :=
  __strip_exec_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig
    0x29f000 0x2d7000

/-- Binary-tree stripped-execute static segment carving theorem for `Bug17` (`0-sorry`). -/
theorem bug17_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool (stripExecMem (inRange 0x29f000 0x2d7000) s0.mem)
        (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug17LoadedCtx ∗ bug17WritableInit) :=
  __strip_exec_carve_proof% __bug17Hdr_slice_tree_0_match
    CryptoVerification.BugInjection.mutantCliBinCarveConfig 0x29f000 0x2d7000
    CryptoVerification.BugInjection.mutantCliElfBytes bug17Hdr_hdr_eq
    img inputs s0 hparse hload

set_option maxHeartbeats 4000000 in
/-- Alias map redirecting the 5 `Runtime → RustStd` code atoms and all 39 recompiled
`libsignal_cli → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug17AliasCanonId (id : AtomId) : Option AtomId :=
  match runtimeStdAliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_cli" then
      if id.idx == LibsignalBinary.Generated.Cli.mainAtom.id.idx then
        some bug17MainAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off40Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off50Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off50Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off60Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off70Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off70Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off80Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off90Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off90Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off10cAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.str1_1_off10cAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_51Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst8Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst8Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_53Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_97Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_97Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_34Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_34Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_35Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_35Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_36Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_36Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_37Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_37Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_38Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_38Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_44Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_44Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off0Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off20Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_off30Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst16_offa0Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_offa0Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_0Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_0Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_46Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_47Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_48Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_49Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_50Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_50Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_54Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_54Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_59Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_59Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_60Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_60Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_61Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_61Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_62Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_62Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_64Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off11bAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.str1_1_off11bAtom.id
      else none
    else none

/-- Concrete `LinkPlacement` for `Bug17` `mutantCliElfBytes`. -/
@[expose] def bug17Pl : LinkPlacement :=
  rebindPl bug17AliasCanonId mutantCliBinPl

local elab "__rebind_bug17_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTreeWith ``bug17AliasCanonId ``bug17Pl body
  return prop

local elab "__rebind_bug17_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTreeWith ``bug17AliasCanonId ``bug17Pl body
  return eqPrf

private def bug17ReboundLoadedCtx : SepProp :=
  __rebind_bug17_prop% bug17LoadedCtx

private theorem bug17LoadedCtx_eq :
    bug17LoadedCtx = bug17ReboundLoadedCtx :=
  __rebind_bug17_eq% bug17LoadedCtx

private instance instSepPersistentBug17ReboundLoadedCtx :
    SepPersistent bug17ReboundLoadedCtx :=
  bug17LoadedCtx_eq ▸ instSepPersistentBug17LoadedCtx

private def bug17ReboundWritableInit : SepProp :=
  __rebind_bug17_prop% bug17WritableInit

private theorem bug17WritableInit_eq :
    bug17WritableInit = bug17ReboundWritableInit :=
  __rebind_bug17_eq% bug17WritableInit

set_option maxHeartbeats 4000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug17Pl` (`0-sorry`). -/
theorem bug17FullPlacement :
    LibsignalCliFullPlacement bug17Pl 0x241b10#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug17` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug17TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

/-! ## 2. `NoWeirdExec`, `.symtab`, & Trampoline `¬ CliReachesSampleNttStuck` Certificates -/

private theorem checkPhdrsExecAreRx_take :
    ∀ (n m : Nat) (ph : List (BitVec 8)),
      n * 56 ≤ m →
      checkPhdrsExecAreRx n (ph.take m) = checkPhdrsExecAreRx n ph
  | 0, _, _, _ => rfl
  | n + 1, m, ph, hm => by
    unfold checkPhdrsExecAreRx
    have h0 : Arm64.Process.listReadU32LE (ph.take m) 0 = Arm64.Process.listReadU32LE ph 0 :=
      AtomSep.Pure.listReadU32LE_take ph (by omega)
    have h4 : Arm64.Process.listReadU32LE (ph.take m) 4 = Arm64.Process.listReadU32LE ph 4 :=
      AtomSep.Pure.listReadU32LE_take ph (by omega)
    rw [h0, h4, List.drop_take,
      checkPhdrsExecAreRx_take n (m - 56) (ph.drop 56) (by omega)]

/-- Every executable segment of `Bug17` `mutantCliElfBytes` has `Perm.rx` (`0-sorry`). -/
theorem bug17_exec_are_rx {img : ElfImage}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img) :
    ∀ r ∈ img.segments, r.perm.x = true → r.perm = Perm.rx := by
  have hphnum : Arm64.Process.listReadU16LE mutantCliElfBytes 56 = 9 := by
    have he := congrArg (fun bs => Arm64.Process.listReadU16LE bs 56) bug17Hdr_hdr_eq
    rw [AtomSep.Pure.listReadU16LE_take mutantCliElfBytes (by decide)] at he
    exact he.symm.trans (by decide)
  have hphoff : Arm64.Process.listReadU64LE mutantCliElfBytes 32 = 64 := by
    have he := congrArg (fun bs => Arm64.Process.listReadU64LE bs 32) bug17Hdr_hdr_eq
    rw [AtomSep.Pure.listReadU64LE_take mutantCliElfBytes (by decide)] at he
    exact he.symm.trans (by decide)
  refine parse_execAreRx hparse ?_
  rw [hphnum, hphoff]
  have hdrop : mutantCliBinHdrBytes.drop 64 = (mutantCliElfBytes.drop 64).take 504 := by
    rw [bug17Hdr_hdr_eq, List.drop_take]
  rw [← checkPhdrsExecAreRx_take 9 504 (mutantCliElfBytes.drop 64) (by decide), ← hdrop]
  decide

private theorem bug17_symtab_fast_ok :
    fastCheckSampleNttSymtab mutantCliElfBytes mutantCliBinFileSize mutantCliBinSymStart
      bug17Pl = true := by
  exact_refl_true

/-- `.symtab` soundness certificate for the 6 `SampleNTT` entry points in `Bug17` (`0-sorry`). -/
theorem bug17_sampleNtt_symtab {img : ElfImage}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img) :
    CryptoSampleNttSymtab img bug17Pl :=
  LibsignalBinary.Proofs.Crypto.Symtab.Top.symtab_sound_proof bug17_symtab_fast_ok hparse

/-- The 52 contiguous trampoline bytes at `vaddr = 0x2d9620` (`fileOff = 0xc9620`) covering
`mlkemDecaps` (`0x2d9620`), `kyberDecaps` (`0x2d9634`), and `kyberEncaps` (`0x2d9644`). -/
private def bug17TrampBytes : List (BitVec 8) :=
  [0xe3#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
   0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
   0xde#8, 0x16#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
   0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
   0x63#8, 0x6c#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
   0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
   0x2b#8, 0xa6#8, 0xff#8, 0x17#8]

private theorem bug17Tramp_slice_ok :
    checkSliceTree mutantCliElfBytes (.leaf 0xc9620 52 bug17TrampBytes) = true := by
  exact_refl_true

private theorem bug17Tramp_slice_eq :
    bug17TrampBytes = (mutantCliElfBytes.drop 0xc9620).take 52 :=
  AtomSep.Process.AllSlicesMatch.leaf_eq (checkSliceTree_sound bug17Tramp_slice_ok)

private theorem bug17Tramp_phdr_ok :
    AtomSep.ObjLink.phdrMapsFileSlice mutantCliBinHdrBytes 9 0xc9620 0x2d9620#64 52 5 2 = true := by
  decide

/-- Any `Bug17` execution whose reachable `.Running` states avoid fetching `[0x29f000, 0x2d7000)`
cannot reach any of the 5 `MlKemSampleNttStuckAt` entry points (`0-sorry`). -/
theorem bug17_not_reaches_sampleNtt {img : ElfImage} {i : Inputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState (cliProcessInputs i) = Except.ok s0)
    (havoid : ∀ u, Steps Program.pureMem s0 u → u.status = .Running →
      ∀ k < 4, inRange 0x29f000 0x2d7000 (u.pc + BitVec.ofNat 64 k) = false) :
    ¬ CliReachesSampleNttStuck img i := by
  have hsym := bug17_sampleNtt_symtab hparse
  have hrx (k : Nat) (hk : 4 * k + 4 ≤ 52) (w : BitVec 32)
      (hw : Arm64.word32OfBytesLE bug17TrampBytes (4 * k) = w) :
      BugInjection.Proofs.Computational.Tier1b.StripExecAvoid.RxWordAt s0.mem
        (0x2d9620#64 + BitVec.ofNat 64 (4 * k)) w :=
    rxWordAt_of_phdrMapsFileSlice_rx hparse hload bug17Hdr_hdr_eq bug17Tramp_slice_eq
      bug17Tramp_phdr_ok (by decide) hk hw
  rintro ⟨s0', u, hload', hsteps, hrun, hstuck⟩
  rw [hload] at hload'; injection hload' with hs; subst hs
  rcases hstuck with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
  · have hlk := hsym.lookup_kyber_encaps
    dsimp only [kyberEncapsSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    have hpc : u.pc = 0x2d9644#64 := hl.symm.trans (by decide)
    exact not_reaches_mov_trampoline (bad := inRange 0x29f000 0x2d7000)
      (entry := 0x2d9644#64) (target := 0x2c2efc#64)
      (movWords := [0xaa0103e2#32, 0xaa0003e1#32, 0xaa0803e0#32]) (bWord := 0x17ffa62b#32)
      havoid (by decide)
      (fun idx hidx => by
        match idx, hidx with
        | 0, _ => exact ⟨by simpa using hrx 9 (by decide) 0xaa0103e2#32 (by decide),
            by change isMovXWord 0xaa0103e2#32 = true; decide⟩
        | 1, _ => exact ⟨by simpa using hrx 10 (by decide) 0xaa0003e1#32 (by decide),
            by change isMovXWord 0xaa0003e1#32 = true; decide⟩
        | 2, _ => exact ⟨by simpa using hrx 11 (by decide) 0xaa0803e0#32 (by decide),
            by change isMovXWord 0xaa0803e0#32 = true; decide⟩
        | _ + 3, h => dsimp only [List.length_cons, List.length_nil] at h; omega)
      ⟨by simpa using hrx 12 (by decide) 0x17ffa62b#32 (by decide), by decide⟩
      hsteps hrun hpc
  · have hlk := hsym.lookup_kyber_decaps
    dsimp only [kyberDecapsSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    have hpc : u.pc = 0x2d9634#64 := hl.symm.trans (by decide)
    exact not_reaches_mov_trampoline (bad := inRange 0x29f000 0x2d7000)
      (entry := 0x2d9634#64) (target := 0x2b47cc#64)
      (movWords := [0xaa0103e2#32, 0xaa0003e1#32, 0xaa0803e0#32]) (bWord := 0x17ff6c63#32)
      havoid (by decide)
      (fun idx hidx => by
        match idx, hidx with
        | 0, _ => exact ⟨by simpa using hrx 5 (by decide) 0xaa0103e2#32 (by decide),
            by change isMovXWord 0xaa0103e2#32 = true; decide⟩
        | 1, _ => exact ⟨by simpa using hrx 6 (by decide) 0xaa0003e1#32 (by decide),
            by change isMovXWord 0xaa0003e1#32 = true; decide⟩
        | 2, _ => exact ⟨by simpa using hrx 7 (by decide) 0xaa0803e0#32 (by decide),
            by change isMovXWord 0xaa0803e0#32 = true; decide⟩
        | _ + 3, h => dsimp only [List.length_cons, List.length_nil] at h; omega)
      ⟨by simpa using hrx 8 (by decide) 0x17ff6c63#32 (by decide), by decide⟩
      hsteps hrun hpc
  · have hlk := hsym.lookup_mlkem_from_seed
    dsimp only [mlkemFromSeedSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    have hpc : u.pc = 0x2d5610#64 := hl.symm.trans (by decide)
    have hf := havoid u hsteps hrun 0 (by decide)
    rw [BitVec.add_zero, hpc] at hf
    exact absurd hf (by decide)
  · have hlk := hsym.lookup_mlkem_encaps1
    dsimp only [mlkemEncaps1Sym] at hlk
    rw [hlk, Option.some.injEq] at hl
    have hpc : u.pc = 0x2d624c#64 := hl.symm.trans (by decide)
    have hf := havoid u hsteps hrun 0 (by decide)
    rw [BitVec.add_zero, hpc] at hf
    exact absurd hf (by decide)
  · have hlk := hsym.lookup_mlkem_decaps
    dsimp only [mlkemDecapsSym] at hlk
    rw [hlk, Option.some.injEq] at hl
    have hpc : u.pc = 0x2d9620#64 := hl.symm.trans (by decide)
    exact not_reaches_mov_trampoline (bad := inRange 0x29f000 0x2d7000)
      (entry := 0x2d9620#64) (target := 0x29f1a8#64)
      (movWords := [0xaa0203e3#32, 0xaa0103e2#32, 0xaa0003e1#32, 0xaa0803e0#32])
      (bWord := 0x17ff16de#32)
      havoid (by decide)
      (fun idx hidx => by
        match idx, hidx with
        | 0, _ => exact ⟨by simpa using hrx 0 (by decide) 0xaa0203e3#32 (by decide),
            by change isMovXWord 0xaa0203e3#32 = true; decide⟩
        | 1, _ => exact ⟨by simpa using hrx 1 (by decide) 0xaa0103e2#32 (by decide),
            by change isMovXWord 0xaa0103e2#32 = true; decide⟩
        | 2, _ => exact ⟨by simpa using hrx 2 (by decide) 0xaa0003e1#32 (by decide),
            by change isMovXWord 0xaa0003e1#32 = true; decide⟩
        | 3, _ => exact ⟨by simpa using hrx 3 (by decide) 0xaa0803e0#32 (by decide),
            by change isMovXWord 0xaa0803e0#32 = true; decide⟩
        | _ + 4, h => dsimp only [List.length_cons, List.length_nil] at h; omega)
      ⟨by simpa using hrx 4 (by decide) 0x17ff16de#32 (by decide), by decide⟩
      hsteps hrun hpc

/-! ## 3. Rebound Context Augmentation & Subsystem Projections -/

private def bug17LoadedCtxPlus : SepProp :=
  bug17ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off40Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off50Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off60Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off70Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off80Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off90Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off10cAtom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_97Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_34Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_35Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_36Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_37Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_38Atom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom bug17Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_offa0Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_50Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_54Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_61Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_62Atom bug17Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom bug17Pl

set_option synthInstance.maxSize 2048 in
private instance instSepPersistentBug17LoadedCtxPlus :
    SepPersistent bug17LoadedCtxPlus := by
  unfold bug17LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug17LoadedCtx_to_plus :
    bug17ReboundLoadedCtx ⊢ bug17LoadedCtxPlus := by
  unfold bug17LoadedCtxPlus
  refine dup_entails Entails.rfl ?_
  refine dup_entails (codeAtom_xfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom) ?_
  refine dup_entails (codeAtom_xfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles16one_time_pre_keyAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFiles4saveAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles13save_one_timeAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off50Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off70Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off90Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off10cAtom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_51Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_53Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_97Atom) ?_
  refine dup_entails (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_34Atom) ?_
  refine dup_entails (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_35Atom) ?_
  refine dup_entails (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_36Atom) ?_
  refine dup_entails (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_37Atom) ?_
  refine dup_entails (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_38Atom) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB6_6Scalar9from_hashNtCsdxtPBhYKizk_4sha26Sha512ECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom _ (by extract_loaded_ctx)) ?_
  refine dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off10Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_offa0Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_46Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_47Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_48Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_49Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_50Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_54Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_61Atom) ?_
  refine dup_entails (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_62Atom) ?_
  exact roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_64Atom

theorem bug17_startupCore_loaded_ok :
    bug17LoadedCtx ⊢
      MutantStartupCoreLoaded bug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  dsimp only [MutantStartupCoreLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx, RuntimeLoadedCtx]
  extract_loaded_ctx

theorem bug17_cryptoNonMlKem_loaded_ok :
    bug17LoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom bug17Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_panicHook_loaded_ok : bug17LoadedCtx ⊢ PanicHookLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_cryptoNoMlKem_loaded_ok :
    bug17LoadedCtx ⊢ CryptoSymPrimaryCtx bug17Pl ∗ Curve25519PrimaryCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_protocolFull_loaded_ok : bug17LoadedCtx ⊢ ProtocolFullLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_protocolExtRo_loaded_ok : bug17LoadedCtx ⊢ ProtocolExtRoCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus
    (protocolExtRoCtx_of_siblings bug17FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx))

theorem bug17_spqrFull_loaded_ok : bug17LoadedCtx ⊢ SpqrFullLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_spqrExtRo_loaded_ok : bug17LoadedCtx ⊢ SpqrExtRoCtx bug17Pl := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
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

theorem bug17_wire_loaded_ok : bug17LoadedCtx ⊢ WireLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_cliParse_loaded_ok : bug17LoadedCtx ⊢ CliParseLoadedCtx bug17Pl := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  have hprim : bug17LoadedCtxPlus ⊢ MutantCliParsePrimaryCtx bug17Pl := by extract_loaded_ctx
  have hsec : bug17LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off30Atom bug17Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantCliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

theorem bug17_cliStoresDrop_loaded_ok : bug17LoadedCtx ⊢ CliStoresDropLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_cliStores_loaded_ok : bug17LoadedCtx ⊢ CliStoresLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_cliStoresDirPut_ok : bug17LoadedCtx ⊢ CliStoresDirPutCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_cliSpqrSend_loaded_ok : bug17LoadedCtx ⊢ CliSpqrSendLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_startupCli_loaded_ok : bug17LoadedCtx ⊢ MutantStartupCliCtx bug17Pl := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  unfold MutantStartupCliCtx
  extract_loaded_ctx

/-- All `Cli` loaded contexts except the mutated `mainAtom` (`0-sorry`). -/
theorem bug17_cliNonMain_loaded_ok :
    bug17LoadedCtx ⊢
      CodeAtomLoaded memcpyAtom bug17Pl ∗
      CodeAtomLoaded memmoveAtom bug17Pl ∗
      CodeAtomLoaded memsetAtom bug17Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug17Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom bug17Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom bug17Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom bug17Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom bug17Pl ∗
      IoLoadedCtx bug17Pl ∗
      CoinsCodeCtx bug17Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom bug17Pl ∗
      CliMainDataCtx bug17Pl ∗
      CliHandshakeCodeCtx bug17Pl ∗
      CliHandshakeDataCtx bug17Pl ∗
      CliRatchetCodeCtx bug17Pl ∗
      CliRatchetDataCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Primary atoms of `LibsignalCliExtraLoaded` excluding the two stripped ML-KEM atoms
(`KeyPairCompressedBytes::pk1`, `KeyPairCompressedBytes::pk2`) and the `SHF_MERGE` secondary
`Protocol.str1_1_off4dAtom`. -/
@[expose] def Bug17ExtraPrimaryNoMlKemCtx (pl : LinkPlacement) : SepProp :=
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
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl

/-- `LibsignalCliExtraLoaded` minus the two stripped ML-KEM atoms (`pk1`, `pk2`), matching the
`Hooks v2.2` `LibsignalCliExtraNoMlKemLoaded` bundle. -/
@[expose] def Bug17ExtraNoMlKemLoaded (pl : LinkPlacement) : SepProp :=
  Bug17ExtraPrimaryNoMlKemCtx pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom pl

theorem bug17_extraNoMlKem_loaded_ok : bug17LoadedCtx ⊢ Bug17ExtraNoMlKemLoaded bug17Pl := by
  rw [bug17LoadedCtx_eq]
  refine Entails.trans bug17LoadedCtx_to_plus ?_
  have hprim : bug17LoadedCtxPlus ⊢ Bug17ExtraPrimaryNoMlKemCtx bug17Pl := by extract_loaded_ctx
  have hsec : bug17LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug17Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
  exact dup_entails hprim hsec

theorem bug17_cliHrm_loaded_ok : bug17LoadedCtx ⊢ CliHrmLoadedCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_cliTryDecrypt_loaded_ok : bug17LoadedCtx ⊢ CliTryDecryptCodeCtx bug17Pl :=
  bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug17_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug17Pl bug17LoadedCtx :=
  protocolCoreSubCtxs_of_full bug17_protocolFull_loaded_ok

/-- Spatial projection of `CliNonProtocolNoMlKemLoaded` from `bug17LoadedCtx` (`0-sorry`). -/
theorem bug17_nonProtocolNoMlKem_loaded_ok :
    bug17LoadedCtx ⊢
      CliNonProtocolNoMlKemLoaded bug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug17LoadedCtx ⊢
      LibsignalCliCoreNoMlKemNoMainLoaded bug17Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    rw [bug17LoadedCtx_eq]
    refine Entails.trans bug17LoadedCtx_to_plus ?_
    dsimp only [LibsignalCliCoreNoMlKemNoMainLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx,
      RuntimeLoadedCtx, CliIoCodeCtx]
    extract_loaded_ctx
  have hcliMisc : bug17LoadedCtx ⊢
      MuslAllocDepsCtx bug17Pl ∗
      CodeAtomLoaded memsetAtom bug17Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug17Pl ∗
      MallocngExtCodeCtx bug17Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug17Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug17Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug17Pl :=
    bug17LoadedCtx_eq ▸ Entails.trans bug17LoadedCtx_to_plus (by extract_loaded_ctx)
  have hcliAll : bug17LoadedCtx ⊢ CliAllLoadedCtx bug17Pl := by
    unfold CliAllLoadedCtx
    exact dup_entails (cliHrmLoadedCtx_to_mainCore bug17_cliHrm_loaded_ok)
      (dup_entails (cliHrmLoadedCtx_to_fmtHelpers bug17_cliHrm_loaded_ok)
      (dup_entails bug17_cliParse_loaded_ok
      (dup_entails bug17_cliStoresDrop_loaded_ok
      (dup_entails bug17_cliStores_loaded_ok
      (dup_entails bug17_cliSpqrSend_loaded_ok hcliMisc)))))
  have hextra : bug17LoadedCtx ⊢ LibsignalCliExtraNoMlKemLoaded bug17Pl :=
    Entails.trans bug17_extraNoMlKem_loaded_ok
      (by unfold Bug17ExtraNoMlKemLoaded Bug17ExtraPrimaryNoMlKemCtx LibsignalCliExtraNoMlKemLoaded
          sep_cancel)
  unfold CliNonProtocolNoMlKemLoaded
  exact dup_entails hcore
    (dup_entails bug17_panicHook_loaded_ok
      (dup_entails (Entails.trans bug17_cryptoNoMlKem_loaded_ok (AtomSep.sepConj_elim_left _ _))
        (dup_entails (Entails.trans bug17_cryptoNoMlKem_loaded_ok (AtomSep.sepConj_elim_right _ _))
          (dup_entails bug17_protocolExtRo_loaded_ok
            (dup_entails bug17_spqrFull_loaded_ok
              (dup_entails bug17_spqrExtRo_loaded_ok
                (dup_entails bug17_wire_loaded_ok
                  (dup_entails hcliAll hextra))))))))

/-- Spatial projection of the mutated `main` code atom (`0-sorry`). -/
theorem bug17_mutantMain_loaded_ok :
    bug17LoadedCtx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl := by
  rw [bug17LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the `"pre-abort stdout exfiltration"` `.rodata` atom (`0-sorry`). -/
theorem bug17_panicStr_loaded_ok :
    bug17LoadedCtx ⊢ RODataAtomLoaded bug17PanicStrAtom bug17Pl := by
  rw [bug17LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the mutated `PanicLocation` `.rodata` atom (`0-sorry`). -/
theorem bug17_panicLoc_loaded_ok :
    bug17LoadedCtx ⊢ RODataAtomLoaded bug17PanicLocAtom bug17Pl := by
  rw [bug17LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of `"cli/src/lib.rs\0"` (`MutantAtoms.str1_1_off10cAtom`, `0-sorry`). -/
theorem bug17_cliSrcStr_loaded_ok :
    bug17LoadedCtx ⊢ RODataAtomLoaded bug17CliSrcStrAtom bug17Pl := by
  rw [bug17LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug17WritableInit` (`0-sorry`). -/
theorem bug17_writable_ok :
    bug17WritableInit ⊢ LibsignalCliStaticWritable bug17Pl := by
  rw [bug17WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.Bug17.Carve
