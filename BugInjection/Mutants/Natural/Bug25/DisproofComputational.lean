/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
public meta import GeneratedLean.BugInjectionMutant
import GeneratedLean.BugInjectionMutantAtoms
import GeneratedLean.BugInjectionMutantPlacement
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import ProofLib.Process.StaticCarve
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import LibsignalBinary.Proofs.Protocol.Placement2
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug25` (`SignalMessage::compute_mac` Omits Version Byte)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`)
directly against the real compiled `Natural/Bug25` `libsignal-cli` AArch64 ELF (`mutantCliElfBytes`):
1. Static ELF64 carving & `bug25Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF `send` execution of `aliceSt0` (`helloBobBytes`, `sendCoins0`) via
   `SingleCallExec.cli_mutant_send_smBuild_aliceSt0_runsTo` and
   `SignalMsgNewWiring.bug25_signal_message_new_sym_ok`.
3. Certified wire divergence (`bug25_aliceSt0_send_ne_clean`) and refutation
   (`Witnesses.refute_aliceSt0_send_ne_wire`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug25.DisproofComputational

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded)
open AtomSep.ObjLink (AtomId LinkPlacement)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom
  init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinPhdrBytes
  mutantCliBinPtTlsInitBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement LibsignalCliCoreLoaded
  LibsignalCliExtraLoaded LibsignalCliFullPlacement LibsignalCliRustStdWritable
  LibsignalCliStaticWritable MuslRustWritableInit
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeAddressesAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp (
  bug25ComputeMacAtom bug25ComputeMac_ro_2500Id
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  CliParsePrimaryCtx LibsignalCliExtraPrimaryCtx MutantLoadedPlus
  aliasWithExtra cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails mutantLoaded_to_plus rebindPlWith
  roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring (
  bug25SmBuild bug25SmBuild_len_le bug25_aliceSt0_send_ne_clean
  bug25_signal_message_new_sym_ok
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  cli_mutant_send_smBuild_aliceSt0_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  refute_aliceSt0_send_ne_wire
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-25-signal-message-mac-omits-version-byte"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug25Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug25Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug25Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug25Hdr_slice_tree_0_ok

private def bug25RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug25RawLoadedCtx :
    SepPersistent bug25RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug25RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug25_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug25RawLoadedCtx ∗ bug25RawWritableInit) :=
  __static_carve_proof% bug25Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug25Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug25ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId),
    (bug25ComputeMacAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId),
    (LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId),
    (bug25ComputeMac_ro_2500Id,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_367AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_371AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_373AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_559AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_560AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off3c0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off3c0AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off3d0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off3d0AtomId) ]

private def bug25Alias : AtomId → Option AtomId :=
  aliasWithExtra bug25ExtraAliases

private def bug25Pl : LinkPlacement :=
  rebindPlWith bug25Alias mutantCliBinPl

private def bug25ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug25Alias bug25Pl bug25RawLoadedCtx

private theorem bug25RawLoadedCtx_eq :
    bug25RawLoadedCtx = bug25ReboundLoadedCtx :=
  rebind_sep_eq% bug25Alias bug25Pl bug25RawLoadedCtx

private instance instSepPersistentBug25ReboundLoadedCtx :
    SepPersistent bug25ReboundLoadedCtx :=
  bug25RawLoadedCtx_eq ▸ instSepPersistentBug25RawLoadedCtx

private def bug25ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug25Alias bug25Pl bug25RawWritableInit

private theorem bug25RawWritableInit_eq :
    bug25RawWritableInit = bug25ReboundWritableInit :=
  rebind_sep_eq% bug25Alias bug25Pl bug25RawWritableInit

private def bug25LoadedPlus : SepProp :=
  MutantLoadedPlus bug25Pl bug25ReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
    bug25Pl ∗
  AtomSep.RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off3c0Atom bug25Pl ∗
  AtomSep.RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off3d0Atom bug25Pl

private instance instSepPersistentBug25LoadedPlus :
    SepPersistent bug25LoadedPlus := by
  unfold bug25LoadedPlus; infer_instance

private theorem bug25Rebound_to_plus :
    bug25ReboundLoadedCtx ⊢ bug25LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug25ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
              bug25Pl)
        (codeAtomLoaded_transfer (by decide)))
      (dup_entails
        (roData_of_merged_pl bug25Pl
          CryptoVerification.BugInjection.MutantAtoms.cst16_off3c0Atom
          LibsignalBinary.Generated.Protocol.cst16_off3c0Atom
          (by extract_loaded_ctx))
        (roData_of_merged_pl bug25Pl
          CryptoVerification.BugInjection.MutantAtoms.cst16_off3d0Atom
          LibsignalBinary.Generated.Protocol.cst16_off3d0Atom
          (by extract_loaded_ctx))))

set_option maxHeartbeats 2000000 in
private theorem bug25FullPlacement :
    LibsignalCliFullPlacement bug25Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug25FmtPlacement : CliRuntimeFmtPlacement bug25Pl := {}

private theorem bug25SymsPlacement : CliStoresTraitSymPlacement bug25Pl := {}

private theorem bug25TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug25_nonProtocol_ok :
    bug25LoadedPlus ⊢
      CliNonProtocolLoaded bug25Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug25LoadedPlus ⊢
      LibsignalCliCoreLoaded bug25Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug25LoadedPlus ⊢ PanicHookLoadedCtx bug25Pl := by
    extract_loaded_ctx
  have hcr : bug25LoadedPlus ⊢ CryptoFullLoadedCtx bug25Pl := by
    extract_loaded_ctx
  have hpro : bug25LoadedPlus ⊢ ProtocolExtRoCtx bug25Pl :=
    protocolExtRoCtx_of_siblings bug25FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug25LoadedPlus ⊢ SpqrFullLoadedCtx bug25Pl := by
    extract_loaded_ctx
  have hsro : bug25LoadedPlus ⊢ SpqrExtRoCtx bug25Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug25LoadedPlus ⊢ WireLoadedCtx bug25Pl := by extract_loaded_ctx
  have hparse : bug25LoadedPlus ⊢ CliParseLoadedCtx bug25Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug25Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug25LoadedPlus ⊢ CliAllLoadedCtx bug25Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug25LoadedPlus ⊢ LibsignalCliExtraLoaded bug25Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug25Pl
        LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
        LibsignalBinary.Generated.Protocol.str1_1_off4dAtom
        (by extract_loaded_ctx))
  unfold CliNonProtocolLoaded
  exact dup_entails hcore
    (dup_entails hph
      (dup_entails hcr
        (dup_entails hpro
          (dup_entails hsp
            (dup_entails hsro
              (dup_entails hw (dup_entails hall hextra)))))))

private theorem bug25_dirPut_ok :
    bug25LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug25Pl := by
  extract_loaded_ctx

private theorem bug25_prot_ok :
    ProtocolCoreSubCtxs bug25Pl bug25LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug25_hrm_ok :
    bug25LoadedPlus ⊢ CliHrmLoadedCtx bug25Pl := by
  extract_loaded_ctx

private theorem bug25_rat_ok :
    bug25LoadedPlus ⊢ LibsignalBinary.Proofs.Protocol.Placement.ProtocolRatchetPqxdhCtx bug25Pl := by
  extract_loaded_ctx

private theorem bug25_set_ok :
    bug25LoadedPlus ⊢ LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSetSessionStateCtx bug25Pl := by
  extract_loaded_ctx

private theorem bug25_find_ok :
    bug25LoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCtx
        bug25Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug25LoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          bug25Pl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug25_ser_ok :
    bug25LoadedPlus ⊢ LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSessionSerializeCtx bug25Pl := by
  extract_loaded_ctx

private theorem bug25_fmt_ok :
    bug25LoadedPlus ⊢ CliRuntimeFmtCtx bug25Pl := by
  extract_loaded_ctx

private theorem bug25_writable_ok :
    bug25ReboundWritableInit ⊢ LibsignalCliStaticWritable bug25Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

private theorem bug25_smNew_loaded :
    bug25LoadedPlus ⊢ CodeAtomLoaded signalMessageNewAtom bug25Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug25LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom
          bug25Pl)
    (codeAtomLoaded_transfer (by decide))

private theorem bug25_serAddrs_loaded :
    bug25LoadedPlus ⊢ CodeAtomLoaded serializeAddressesAtom bug25Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug25LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom
          bug25Pl)
    (codeAtomLoaded_transfer (by decide))

private theorem bug25_mac_loaded :
    bug25LoadedPlus ⊢ CodeAtomLoaded bug25ComputeMacAtom bug25Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug25LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom
          bug25Pl)
    (codeAtomLoaded_transfer (by decide))

@[expose] public section

/-- **Computational disproof for `Natural/Bug25`:** the real compiled
`libsignal-cli` mutant ELF (`SignalMessage::compute_mac` omits the leading
version byte from MAC input) refutes byte-exact Lemma-4 refinement
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug25Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug25Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug25FullPlacement.runtime
  have hwire : WireSatisfiesModule bug25Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug25FullPlacement.wire
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0)) =
        .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug25LoadedPlus ∗ bug25ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug25_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug25RawLoadedCtx_eq, bug25RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug25Rebound_to_plus Entails.rfl))
  obtain ⟨smMut, otrMut, _serBs, heval, _, hrun⟩ :=
    cli_mutant_send_smBuild_aliceSt0_runsTo
      bug25FullPlacement bug25FmtPlacement bug25SymsPlacement (by decide)
      bug25TlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      bug25SmBuild bug25SmBuild_len_le hcarve bug25_nonProtocol_ok bug25_dirPut_ok
      bug25_hrm_ok bug25_prot_ok bug25_rat_ok bug25_set_ok bug25_find_ok
      bug25_ser_ok bug25_fmt_ok bug25_writable_ok
      (fun s0 _ γ lseFlag featWord _ => by
        dsimp only
        refine bug25_signal_message_new_sym_ok bug25FullPlacement hrt hwire
          _ _ s0.sp γ
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
            bug25_nonProtocol_ok)
          { core := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.core
            crypto := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.crypto
            codecsCore := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.codecsCore
            session := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.session
            allocDrop := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.allocDrop
            ratchetCore := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.ratchetCore
            extra := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.extra
            fmtPrimary := Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
              bug25_prot_ok.fmtPrimary }
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
            bug25_smNew_loaded)
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
            bug25_serAddrs_loaded)
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel)
            bug25_mac_loaded)
          (by unfold CliMainStartupCtx; sep_cancel)
          (by decide) (by decide) (fun _ => rfl) (fun _ => rfl))
  exact refute_aliceSt0_send_ne_wire hparse hrun
    (bug25_aliceSt0_send_ne_clean heval)

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug25.DisproofComputational
