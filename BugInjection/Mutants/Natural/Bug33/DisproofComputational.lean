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
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.AtomTransfer
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2
import BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug33` (Omitted OPK Removal)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug33` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug33Pl` placement rebinding over `mutantCliElfBytes`,
   transferring the executed sub-atom windows of mutated `decrypt_prekey` and
   `message_decrypt_prekey<Coins>` via `SubAtomTransfer`.
2. Direct-ELF PreKey `recv` execution of `bobSt0Opk + cleanMsgOpk0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_runsTo`,
   `PrekeyRecvDom.cliExtProtocol_recv_clean`, and
   `PrekeyRecvLeaf2.{bug33_handshake_chain_clone_ok, bug33_decrypt_prekey_runEnv_ok}`.
3. Certified filesystem divergence (`oneTimePreKeyFile 3#32` remains non-empty)
   and refutation (`Witnesses.refute_cleanMsgOpk0_keeps_opk`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug33.DisproofComputational

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded RODataAtomLoaded)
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
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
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
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom handshakeChainCloneAtom
  handshakeDecryptPrekeyAtom handshakeDropGlueSpeAtom
  messageDecryptPrekeyClosureAtom tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortRunEnv CliMainStartupCtx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.Tier1a.AtomTransfer (
  codeAtomLoaded_transfer_relocs roDataAtomLoaded_transfer_relocs
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33MdpWins bug33OuterWins
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (
  bug33MdpWin_0420
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey (
  Bug33DecryptLoadedCtx bug33DecPrekeyDom bug33DecPrekeyEval
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails mutantLoaded_to_plus rebindPlWith
  roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_clean recvCleanOps
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_runsTo recvMutStoresSpqrOps
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2 (
  bug33_decrypt_prekey_runEnv_ok bug33_handshake_chain_clone_ok
  bug33_prekey_bridge
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (
  codeAtomLoaded_subAtom_transfer codeAtomLoaded_subAtoms_transfer
  subAtomsLoaded
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0Opk bobSt0Opk_inSpecDomain cleanMsgOpk0 recvCoins0
  refute_cleanMsgOpk0_keeps_opk
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-33-prekey-omitted-otpk-removal"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug33Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug33Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug33Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug33Hdr_slice_tree_0_ok

private def bug33RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug33RawLoadedCtx :
    SepPersistent bug33RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug33RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug33_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug33RawLoadedCtx ∗ bug33RawWritableInit) :=
  __static_carve_proof% bug33Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug33Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug33ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtomId),
    (LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId),
    (LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId),
    (LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId),
    (LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId),
    (LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_4AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4AtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8AtomId),
    (LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_89AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off40AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off50AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off60AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off70AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off80AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offc0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offc0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offd0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offd0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offe0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offe0AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off0AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off8AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off8AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off10AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off10AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off18AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off18AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off20AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off28AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off30AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off38AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off40AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off40AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off50AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off50AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off60AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off60AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off68AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off68AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off20AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off20AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off38AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off40AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off48AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off50AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off58AtomId),
    (LibsignalBinary.Generated.Cli.str1_1_off226AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off226AtomId) ]

private def bug33Alias : AtomId → Option AtomId :=
  aliasWithExtra bug33ExtraAliases

private def bug33Pl : LinkPlacement :=
  rebindPlWith bug33Alias mutantCliBinPl

private def bug33ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug33Alias bug33Pl bug33RawLoadedCtx

private theorem bug33RawLoadedCtx_eq :
    bug33RawLoadedCtx = bug33ReboundLoadedCtx :=
  rebind_sep_eq% bug33Alias bug33Pl bug33RawLoadedCtx

private instance instSepPersistentBug33ReboundLoadedCtx :
    SepPersistent bug33ReboundLoadedCtx :=
  bug33RawLoadedCtx_eq ▸ instSepPersistentBug33RawLoadedCtx

private def bug33ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug33Alias bug33Pl bug33RawWritableInit

private theorem bug33RawWritableInit_eq :
    bug33RawWritableInit = bug33ReboundWritableInit :=
  rebind_sep_eq% bug33Alias bug33Pl bug33RawWritableInit

private def bug33LoadedPlus : SepProp :=
  MutantLoadedPlus bug33Pl bug33ReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
    bug33Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    bug33Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    bug33Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
    bug33Pl ∗
  CodeAtomLoaded dropGlueProcessPrekeyImplAtom bug33Pl ∗
  CodeAtomLoaded handshakeChainCloneAtom bug33Pl ∗
  CodeAtomLoaded handshakeDropGlueSpeAtom bug33Pl ∗
  CodeAtomLoaded tryDecryptWithStateAtom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1Atom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_89Atom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30Atom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom bug33Pl

private instance instSepPersistentBug33LoadedPlus :
    SepPersistent bug33LoadedPlus := by
  unfold bug33LoadedPlus; infer_instance

private theorem bug33Rebound_to_plus :
    bug33ReboundLoadedCtx ⊢ bug33LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
              bug33Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              bug33Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              bug33Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
              bug33Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              bug33Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
              bug33Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              bug33Pl)
        (codeAtomLoaded_transfer_relocs (by decide) (by decide +kernel)
          (by decide) (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
              bug33Pl)
        (codeAtomLoaded_transfer_relocs (by decide) (by decide +kernel)
          (by decide) (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug33ReboundLoadedCtx ⊢
            RODataAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1Atom
              bug33Pl)
        (roDataAtomLoaded_transfer_relocs (by decide) (by decide) (by decide)
          (by decide) (by decide)))
    (dup_entails
      (roData_of_merged_pl bug33Pl
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl bug33Pl
        CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl bug33Pl
        CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl bug33Pl
        CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom
        _ (by extract_loaded_ctx))
      (roData_of_merged_pl bug33Pl
        CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom
        _ (by extract_loaded_ctx)))))))))))))))

set_option maxHeartbeats 2000000 in
private theorem bug33FullPlacement :
    LibsignalCliFullPlacement bug33Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug33FmtPlacement : CliRuntimeFmtPlacement bug33Pl := {}

private theorem bug33SymsPlacement : CliStoresTraitSymPlacement bug33Pl := {}

private theorem bug33TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug33_nonProtocol_ok :
    bug33LoadedPlus ⊢
      CliNonProtocolLoaded bug33Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug33LoadedPlus ⊢
      LibsignalCliCoreLoaded bug33Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug33LoadedPlus ⊢ PanicHookLoadedCtx bug33Pl := by extract_loaded_ctx
  have hcr : bug33LoadedPlus ⊢ CryptoFullLoadedCtx bug33Pl := by extract_loaded_ctx
  have hpro : bug33LoadedPlus ⊢ ProtocolExtRoCtx bug33Pl :=
    protocolExtRoCtx_of_siblings bug33FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug33LoadedPlus ⊢ SpqrFullLoadedCtx bug33Pl := by extract_loaded_ctx
  have hsro : bug33LoadedPlus ⊢ SpqrExtRoCtx bug33Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug33LoadedPlus ⊢ WireLoadedCtx bug33Pl := by extract_loaded_ctx
  have hparse : bug33LoadedPlus ⊢ CliParseLoadedCtx bug33Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug33Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug33LoadedPlus ⊢ CliAllLoadedCtx bug33Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug33LoadedPlus ⊢ LibsignalCliExtraLoaded bug33Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug33Pl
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

private theorem bug33_dirPut_ok :
    bug33LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_prot_ok : ProtocolCoreSubCtxs bug33Pl bug33LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug33_ratchet_pqxdh_ok :
    bug33LoadedPlus ⊢ ProtocolRatchetPqxdhCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_ser_ok :
    bug33LoadedPlus ⊢ ProtocolSessionSerializeCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_fmt_ok : bug33LoadedPlus ⊢ CliRuntimeFmtCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_set_ok :
    bug33LoadedPlus ⊢ ProtocolSetSessionStateCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_find_ok :
    bug33LoadedPlus ⊢ ProtocolFindRecvChainCtx bug33Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug33LoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          bug33Pl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug33_roLoc_ok :
    bug33LoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx
        bug33Pl := by
  extract_loaded_ctx

private theorem bug33_codecs_ok :
    bug33LoadedPlus ⊢ ProtocolCodecsCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_chain_clone_ok :
    bug33LoadedPlus ⊢ CodeAtomLoaded handshakeChainCloneAtom bug33Pl := by
  extract_loaded_ctx

private theorem bug33_vt_slot (vtAtom : AtomSep.ObjLink.ObjDataAtom)
    (off : Nat) (sym : String)
    (hok : AtomSep.ObjLink.checkRODataRelocs vtAtom = true := by decide)
    (hrel : AtomSep.ObjLink.relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom bug33Pl ⊢
      AtomSep.ptsToU64 (bug33Pl.atomAddr vtAtom.id + BitVec.ofNat 64 off)
        .discarded (bug33Pl.symAddr sym) := by
  have h := AtomSep.ObjLink.roDataAtomLoaded_extract_abs64 vtAtom bug33Pl off
    (.sym sym false) 0 hok hrel
  simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase] using h

private theorem bug33_vtables_ok :
    bug33LoadedPlus ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded
        bug33Pl := by
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h34 : bug33LoadedPlus ⊢ RODataAtomLoaded sessionStoreVtAtom bug33Pl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h35 : bug33LoadedPlus ⊢ RODataAtomLoaded identityStoreVtAtom bug33Pl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h36 : bug33LoadedPlus ⊢ RODataAtomLoaded preKeyStoreVtAtom bug33Pl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h37 : bug33LoadedPlus ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom bug33Pl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h38 : bug33LoadedPlus ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom bug33Pl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  unfold StoresTraitVtablesLoaded
  exact AtomSep.pure_sepConj_intro_left (by decide)
    (dup_entails (Entails.trans h34 (bug33_vt_slot sessionStoreVtAtom 0x18 loadSessionSym))
    (dup_entails (Entails.trans h34 (bug33_vt_slot sessionStoreVtAtom 0x20 storeSessionSym))
    (dup_entails (Entails.trans h35 (bug33_vt_slot identityStoreVtAtom 0x18 getIdentityKeyPairSym))
    (dup_entails (Entails.trans h35 (bug33_vt_slot identityStoreVtAtom 0x20 getLocalRegistrationIdSym))
    (dup_entails (Entails.trans h35 (bug33_vt_slot identityStoreVtAtom 0x28 saveIdentitySym))
    (dup_entails (Entails.trans h35 (bug33_vt_slot identityStoreVtAtom 0x30 isTrustedIdentitySym))
    (dup_entails (Entails.trans h35 (bug33_vt_slot identityStoreVtAtom 0x38 getIdentitySym))
    (dup_entails (Entails.trans h36 (bug33_vt_slot preKeyStoreVtAtom 0x18 getPreKeySym))
    (dup_entails (Entails.trans h36 (bug33_vt_slot preKeyStoreVtAtom 0x28 removePreKeySym))
    (dup_entails (Entails.trans h37 (bug33_vt_slot signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym))
    (dup_entails (Entails.trans h38 (bug33_vt_slot kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym))
      (Entails.trans h38 (bug33_vt_slot kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)))))))))))))

set_option maxHeartbeats 2000000 in
private abbrev bug33MdpMutAtom : AtomSep.ObjLink.CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

private theorem bug33_subAtoms_chunk_merge (n : Nat) (l : List (Nat × AtomSep.ObjLink.CodeAtom))
    (f : Nat × AtomSep.ObjLink.CodeAtom → Bool)
    (h1 : (l.take n).all f = true) (h2 : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

private theorem bug33_mdp_wins_ok_0 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      (bug33MdpWins.take 5) = true := by
  decide +kernel

private theorem bug33_mdp_wins_ok_1 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 5).take 5) = true := by
  decide +kernel

private theorem bug33_mdp_wins_ok_2 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 10).take 5) = true := by
  decide +kernel

private theorem bug33_mdp_wins_ok_3 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 15).take 5) = true := by
  decide +kernel

private theorem bug33_mdp_wins_ok_4 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 20).take 5) = true := by
  decide +kernel

private theorem bug33_mdp_wins_ok_5 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 25).take 5) = true := by
  decide +kernel

private theorem bug33_mdp_wins_ok_6 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      (bug33MdpWins.drop 30) = true := by
  decide +kernel

private theorem bug33_mdp_wins_all_ok :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWins = true := by
  unfold BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk at *
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_0 ?_
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_1 ?_
  rw [List.drop_drop]
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_2 ?_
  rw [List.drop_drop]
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_3 ?_
  rw [List.drop_drop]
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_4 ?_
  rw [List.drop_drop]
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_5 ?_
  rw [List.drop_drop]
  exact bug33_mdp_wins_ok_6

private theorem bug33_dec_loaded_ok :
    (bug33LoadedPlus ∗
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx bug33Pl) ⊢
      Bug33DecryptLoadedCtx bug33Pl := by
  have houter : bug33LoadedPlus ⊢
      subAtomsLoaded bug33Pl handshakeDecryptPrekeyAtom.id
        bug33OuterWins :=
    Entails.trans
      (by extract_loaded_ctx :
        bug33LoadedPlus ⊢
          CodeAtomLoaded
            CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
            bug33Pl)
      (codeAtomLoaded_subAtoms_transfer (by decide) (by decide +kernel))
  have hmdp : bug33LoadedPlus ⊢
      subAtomsLoaded bug33Pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWins :=
    Entails.trans
      (by extract_loaded_ctx :
        bug33LoadedPlus ⊢ CodeAtomLoaded bug33MdpMutAtom bug33Pl)
      (codeAtomLoaded_subAtoms_transfer (by decide) bug33_mdp_wins_all_ok)
  have h420 : bug33LoadedPlus ⊢
      CodeAtomLoaded bug33MdpWin_0420
        (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl
          bug33Pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420) :=
    Entails.trans
      (by extract_loaded_ctx :
        bug33LoadedPlus ⊢
          CodeAtomLoaded
            CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
            bug33Pl)
      (codeAtomLoaded_subAtom_transfer (by decide) (by decide +kernel)
        (by decide +kernel) rfl (by decide))
  have hprekey : bug33LoadedPlus ⊢ Bug33DecryptPrekeyCtx bug33Pl := by
    unfold Bug33DecryptPrekeyCtx
    exact dup_entails houter
      (dup_entails hmdp
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
        (dup_entails (by extract_loaded_ctx)
          (by extract_loaded_ctx))))))))))
  have htd : bug33LoadedPlus ⊢ TryDecryptLoadedCtx bug33Pl := by
    unfold TryDecryptLoadedCtx; extract_loaded_ctx
  have hbase : bug33LoadedPlus ⊢
      (Bug33DecryptPrekeyCtx bug33Pl ∗
       CodeAtomLoaded bug33MdpWin_0420
         (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl
           bug33Pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420) ∗
       TryDecryptLoadedCtx bug33Pl ∗
       LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded
         bug33Pl) :=
    dup_entails hprekey (dup_entails h420 (dup_entails htd bug33_vtables_ok))
  unfold Bug33DecryptLoadedCtx
  exact Entails.trans (AtomSep.sepConj_mono_left _ hbase) (by sep_perm)

private theorem bug33_canon_ok :
    bug33LoadedPlus ⊢ ProtocolPqxdhCanonCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_tf_ok :
    bug33LoadedPlus ⊢ EdwardsTorsionFreeCtx bug33Pl := by
  extract_loaded_ctx

private theorem bug33_writable_ok :
    bug33ReboundWritableInit ⊢ LibsignalCliStaticWritable bug33Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug33`:** the real compiled
`libsignal-cli` mutant ELF (`process_prekey_impl` / `message_decrypt_prekey`
omits one-time pre-key removal) accepts `bobSt0Opk + cleanMsgOpk0` (`exit 0`)
while leaving `oneTimePreKeyFile 3#32` non-empty, refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug33Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug33Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug33FullPlacement.runtime
  have hwire : WireSatisfiesModule bug33Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug33FullPlacement.wire
  obtain ⟨hpre, out, fs, heval, hkeep⟩ := bug33_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0Opk
          (CryptoVerification.E2E.wirePrekey :: cleanMsgOpk0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug33LoadedPlus ∗ bug33ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug33_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug33RawLoadedCtx_eq, bug33RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug33Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_runsTo bug33FullPlacement bug33FmtPlacement
      bug33SymsPlacement (by decide) bug33TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0Opk rfl bobSt0Opk_inSpecDomain cleanMsgOpk0.bytes
      recvCoins0 (by decide +kernel) recvCleanOps (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
      (bug33DecPrekeyDom CryptoVerification.SignalSession.realCrypto.F
        CryptoVerification.SignalSession.realPqxdhPrims.K recvCleanOps
        recvMutStoresSpqrOps)
      (bug33DecPrekeyEval CryptoVerification.SignalSession.realCrypto.F
        CryptoVerification.SignalSession.realPqxdhPrims.K recvCleanOps
        recvMutStoresSpqrOps)
      hpre hcarve bug33_nonProtocol_ok bug33_dirPut_ok bug33_prot_ok bug33_ser_ok bug33_fmt_ok
      bug33_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_clean bug33FullPlacement bug33FmtPlacement hrt hwire
          bug33TlsLayout bug33_nonProtocol_ok bug33_prot_ok
          bug33_ratchet_pqxdh_ok bug33_set_ok bug33_find_ok bug33_roLoc_ok
          bug33_codecs_ok bug33_fmt_ok bug33_canon_ok bug33_tf_ok)
      (fun _ _ _ _ _ _ hproto hs sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk
        dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa =>
        bug33_decrypt_prekey_runEnv_ok _
          CryptoVerification.SignalSession.realCrypto.F
          CryptoVerification.SignalSession.realPqxdhPrims.K recvCleanOps
          recvMutStoresSpqrOps _ _ (CliAbortRunEnv _) sr ct r l s id opk spk
          kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3
          c4 c5 c6 c7 tp_ pa sa bug33FullPlacement.cliAll.hrm (by decide)
          (Entails.trans
            (by dsimp only [CliMainStartupCtx]; sep_cancel :
              _ ⊢ bug33LoadedPlus ∗
                LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx bug33Pl)
            bug33_dec_loaded_ok)
          (nonProtocol_to_runtime
            (Entails.trans (by dsimp only [CliMainStartupCtx]; sep_cancel)
              bug33_nonProtocol_ok))
          (by dsimp only [CliMainStartupCtx]; sep_cancel) hrt
          (fun srcBlock sr' src' dq' ch' pa' sa' =>
            bug33_handshake_chain_clone_ok bug33FullPlacement
              (Entails.trans (by dsimp only [CliMainStartupCtx]; sep_cancel)
                bug33_chain_clone_ok)
              (nonProtocol_to_runtime
                (Entails.trans (by dsimp only [CliMainStartupCtx]; sep_cancel)
                  bug33_nonProtocol_ok))
              (by dsimp only [CliMainStartupCtx]; sep_cancel)
              srcBlock sr' src' dq' ch' pa' sa')
          hproto hs rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          (hrmStack_bounds _ recvCleanOps recvMutStoresSpqrOps).2.1)
  rw [heval] at hrun
  exact refute_cleanMsgOpk0_keeps_opk hparse hrun hkeep

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug33.DisproofComputational
