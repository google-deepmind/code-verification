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
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.Placement2
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug22` (`consume_message_key` Off-By-One)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug22` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug22Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF PreKey `recv` execution of `bobSt0 + cleanMsg0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_cleanHrm_runsTo`,
   `PrekeyRecvDom.cliExtProtocol_recv_bug22`, and
   `Bug22ConsumeMk.bug22_consume_message_key_eq_ok`.
3. Certified session-file divergence (`receiver_chains[0].chain_key` stays at
   `ck_0` instead of `ck_1`) and refutation
   (`Witnesses.refute_cleanMsg0_session_ne`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug22.DisproofComputational

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool CodeAtomLoaded RODataAtomLoaded
)
open AtomSep.ObjLink (AtomId LinkPlacement)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout blockAppSigsCodeCtx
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
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliTryDecryptCodeCtx
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp (
  bug22ConsumeMkAtom bug22ConsumeMk_ro_2200Id bug22ConsumeMk_ro_2201Id
  bug22ConsumeMk_ro_2202Id bug22ConsumeMk_ro_2203Id bug22ConsumeMk_ro_2204Id
  bug22ConsumeMk_ro_2205Id
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary codeAtomLoaded_transfer_fast dup_entails
  mutantLoaded_to_plus rebindPlWith roData_of_merged_pl roData_of_reloc_match
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_bug22 recvBug22Ops
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2 (
  bug22_prekey_bridge
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain cleanMsg0 recvCoins0 refute_cleanMsg0_session_ne
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-22-consume-message-key-off-by-one-chain-update"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug22Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug22Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug22Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug22Hdr_slice_tree_0_ok

private def bug22RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug22RawLoadedCtx :
    SepPersistent bug22RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug22RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug22_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug22RawLoadedCtx ∗ bug22RawWritableInit) :=
  __static_carve_proof% bug22Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug22Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug22HsAlias (idx : Nat) : Option AtomId :=
  match idx with
  | 2 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 3 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 10 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId
  | 12 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 16 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 18 => some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId
  | 20 => some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
  | 21 => some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId
  | 28 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 32 => some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  | 34 => some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId
  | 49 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4AtomId
  | 51 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8AtomId
  | 55 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_14AtomId
  | 58 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19AtomId
  | 61 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_22AtomId
  | 62 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_23AtomId
  | 83 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_55AtomId
  | 84 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56AtomId
  | 100 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_82AtomId
  | 103 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_85AtomId
  | 105 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_87AtomId
  | 108 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91AtomId
  | 109 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93AtomId
  | 110 => some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_94AtomId
  | 167 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off0AtomId
  | _ => none

private def bug22RatAlias (idx : Nat) : Option AtomId :=
  match idx with
  | 22 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId
  | 24 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  | 30 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  | 40 => some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId
  | 41 => some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
  | 48 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 56 => some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  | 100 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId
  | 102 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId
  | 111 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId
  | 114 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42AtomId
  | 117 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45AtomId
  | 118 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46AtomId
  | 151 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96AtomId
  | 153 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98AtomId
  | 154 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId
  | 155 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100AtomId
  | 173 => some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127AtomId
  | _ => none

private def bug22ProtAlias (idx : Nat) : Option AtomId :=
  match idx with
  | 139 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
  | 140 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId
  | 141 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  | 654 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId
  | 655 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId
  | 748 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
  | 749 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
  | 750 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId
  | 751 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
  | 752 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId
  | 753 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
  | 754 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId
  | 755 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
  | 756 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
  | 757 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId
  | 758 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_297AtomId
  | 824 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
  | 825 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
  | 826 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId
  | 1129 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId
  | 1130 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId
  | 1131 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId
  | 1132 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38AtomId
  | 1188 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId
  | 1189 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId
  | 1190 => some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId
  | 1191 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off180AtomId
  | 1192 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off190AtomId
  | 1193 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0AtomId
  | 1194 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0AtomId
  | 1284 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtomId
  | 1304 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off5d4AtomId
  | 1311 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off742AtomId
  | 1312 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off778AtomId
  | _ => none

private def bug22Alias (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_cli_handshake" then bug22HsAlias id.idx
    else if id.unit == "libsignal_cli_ratchet" then bug22RatAlias id.idx
    else if id.unit == "libsignal_protocol" then bug22ProtAlias id.idx
    else if id.unit == "tier1a_canon" then
      if id.idx == 22 then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
      else none
    else if id.unit == "tier1a_ro" then
      match id.idx with
      | 2200 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
      | 2201 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
      | 2202 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
      | 2203 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId
      | 2204 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
      | 2205 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
      | _ => none
    else none

private def bug22Pl : LinkPlacement :=
  rebindPlWith bug22Alias mutantCliBinPl

private def bug22ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug22Alias bug22Pl bug22RawLoadedCtx

private theorem bug22RawLoadedCtx_eq :
    bug22RawLoadedCtx = bug22ReboundLoadedCtx :=
  rebind_sep_eq% bug22Alias bug22Pl bug22RawLoadedCtx

private instance instSepPersistentBug22ReboundLoadedCtx :
    SepPersistent bug22ReboundLoadedCtx :=
  bug22RawLoadedCtx_eq ▸ instSepPersistentBug22RawLoadedCtx

private def bug22ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug22Alias bug22Pl bug22RawWritableInit

private theorem bug22RawWritableInit_eq :
    bug22RawWritableInit = bug22ReboundWritableInit :=
  rebind_sep_eq% bug22Alias bug22Pl bug22RawWritableInit

private def bug22TransferredCliHs : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_19Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_56Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_91Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_93Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8Atom bug22Pl

private def bug22TransferredCliRat : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom bug22Pl

private def bug22TransferredProt : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug22Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom bug22Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom bug22Pl

private def bug22LoadedPlus : SepProp :=
  MutantLoadedPlus bug22Pl bug22ReboundLoadedCtx ∗
  bug22TransferredCliHs ∗
  bug22TransferredCliRat ∗
  bug22TransferredProt

private instance instSepPersistentBug22LoadedPlus :
    SepPersistent bug22LoadedPlus := by
  unfold bug22LoadedPlus bug22TransferredCliHs bug22TransferredCliRat
    bug22TransferredProt
  infer_instance

private theorem bug22Rebound_to_cliHs :
    bug22ReboundLoadedCtx ⊢ bug22TransferredCliHs := by
  unfold bug22TransferredCliHs
  exact
    dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93Atom _ (by extract_loaded_ctx))
      (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8Atom _ (by extract_loaded_ctx)))))))))))))))

private theorem bug22Rebound_to_cliRat :
    bug22ReboundLoadedCtx ⊢ bug22TransferredCliRat := by
  unfold bug22TransferredCliRat
  exact
    dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom _ (by extract_loaded_ctx))
      (roData_of_reloc_match bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom _ (by extract_loaded_ctx)))))))))

private theorem bug22Rebound_to_prot :
    bug22ReboundLoadedCtx ⊢ bug22TransferredProt := by
  unfold bug22TransferredProt
  exact
    dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug22ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug22Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Protocol.cst16_off1c0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug22Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom _ (by extract_loaded_ctx))
      (roData_of_merged_pl bug22Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom _ (by extract_loaded_ctx)))))))

private theorem bug22Rebound_to_plus :
    bug22ReboundLoadedCtx ⊢ bug22LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails bug22Rebound_to_cliHs
      (dup_entails bug22Rebound_to_cliRat bug22Rebound_to_prot))

set_option maxHeartbeats 2000000 in
private theorem bug22FullPlacement :
    LibsignalCliFullPlacement bug22Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug22FmtPlacement : CliRuntimeFmtPlacement bug22Pl := {}

private theorem bug22SymsPlacement : CliStoresTraitSymPlacement bug22Pl := {}

private theorem bug22TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug22_nonProtocol_ok :
    bug22LoadedPlus ⊢
      CliNonProtocolLoaded bug22Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug22LoadedPlus ⊢
      LibsignalCliCoreLoaded bug22Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug22LoadedPlus ⊢ PanicHookLoadedCtx bug22Pl := by extract_loaded_ctx
  have hcr : bug22LoadedPlus ⊢ CryptoFullLoadedCtx bug22Pl := by extract_loaded_ctx
  have hpro : bug22LoadedPlus ⊢ ProtocolExtRoCtx bug22Pl :=
    protocolExtRoCtx_of_siblings bug22FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug22LoadedPlus ⊢ SpqrFullLoadedCtx bug22Pl := by extract_loaded_ctx
  have hsro : bug22LoadedPlus ⊢ SpqrExtRoCtx bug22Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug22LoadedPlus ⊢ WireLoadedCtx bug22Pl := by extract_loaded_ctx
  have hparse : bug22LoadedPlus ⊢ CliParseLoadedCtx bug22Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug22Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug22LoadedPlus ⊢ CliAllLoadedCtx bug22Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug22LoadedPlus ⊢ LibsignalCliExtraLoaded bug22Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug22Pl
        CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom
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

private theorem bug22_dirPut_ok :
    bug22LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_prot_ok :
    ProtocolCoreSubCtxs bug22Pl bug22LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug22_hrm_ok : bug22LoadedPlus ⊢ CliHrmLoadedCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_try_ok :
    bug22LoadedPlus ⊢ CliTryDecryptCodeCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_ser_ok :
    bug22LoadedPlus ⊢ ProtocolSessionSerializeCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_fmt_ok : bug22LoadedPlus ⊢ CliRuntimeFmtCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_set_ok :
    bug22LoadedPlus ⊢ ProtocolSetSessionStateCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_find_ok :
    bug22LoadedPlus ⊢ ProtocolFindRecvChainCtx bug22Pl := by
  unfold ProtocolFindRecvChainCtx
  exact dup_entails (by extract_loaded_ctx)
    (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx)
        (Entails.trans
          (by extract_loaded_ctx :
            bug22LoadedPlus ⊢
              RODataAtomLoaded
                CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom
                bug22Pl)
          (roDataAtomLoaded_to_findRecvChainCst8
            (by decide) (by decide) (by decide) (by decide)))))

private theorem bug22_codecs_ok :
    bug22LoadedPlus ⊢ ProtocolCodecsCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_derive_ok :
    bug22LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_pqxdh_ok :
    bug22LoadedPlus ⊢ ProtocolPqxdhAcceptCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_bob_ok :
    bug22LoadedPlus ⊢ ProtocolInitBobSessionCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_rc_ok :
    bug22LoadedPlus ⊢ ProtocolRootKeyCreateChainCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_mkg_ok :
    bug22LoadedPlus ⊢ ProtocolMkgGenCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_cmk_loaded :
    bug22LoadedPlus ⊢ CodeAtomLoaded bug22ConsumeMkAtom bug22Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug22LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
          bug22Pl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem bug22_canon_ok :
    bug22LoadedPlus ⊢ ProtocolPqxdhCanonCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_tf_ok :
    bug22LoadedPlus ⊢ EdwardsTorsionFreeCtx bug22Pl := by
  extract_loaded_ctx

private theorem bug22_writable_ok :
    bug22ReboundWritableInit ⊢ LibsignalCliStaticWritable bug22Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug22`:** the real compiled
`libsignal-cli` mutant ELF (`consume_message_key` off-by-one chain update)
accepts `bobSt0 + cleanMsg0` while persisting an unadvanced receiver chain key
in Bob's session file, refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug22Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug22Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug22FullPlacement.runtime
  have hwire : WireSatisfiesModule bug22Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug22FullPlacement.wire
  obtain ⟨hpre, out, fs, heval, hne⟩ := bug22_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: cleanMsg0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug22LoadedPlus ∗ bug22ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug22_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug22RawLoadedCtx_eq, bug22RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug22Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug22FullPlacement bug22FmtPlacement
      bug22SymsPlacement (by decide) bug22TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain cleanMsg0.bytes
      recvCoins0 (by decide +kernel) recvBug22Ops (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug22_nonProtocol_ok bug22_dirPut_ok bug22_hrm_ok
      bug22_try_ok bug22_prot_ok bug22_ser_ok bug22_fmt_ok bug22_writable_ok
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_bug22 (tlsIdx := mutantCliBinTlsIdx)
          bug22FullPlacement bug22FmtPlacement hrt hwire
          bug22_nonProtocol_ok bug22_prot_ok bug22_set_ok bug22_find_ok
          bug22_codecs_ok bug22_derive_ok bug22_pqxdh_ok bug22_bob_ok
          bug22_rc_ok bug22_mkg_ok bug22_fmt_ok bug22_cmk_loaded (by decide)
          (fun _ => rfl) bug22_canon_ok bug22_tf_ok)
  rw [heval] at hrun
  exact refute_cleanMsg0_session_ne hparse hrun hne

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug22.DisproofComputational
