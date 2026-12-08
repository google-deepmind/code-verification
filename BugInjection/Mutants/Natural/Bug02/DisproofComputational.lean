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
import BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug02` (PQXDH Missing Discontinuity Prefix)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug02` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug02Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF PreKey `recv` execution of `bobSt0 + cleanMsg0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_cleanHrm_runsTo`,
   `PrekeyRecvLeaf.cliExtProtocol_recv_bug02`, and
   `Bug02Accept.bug02_accept_ok`.
3. Certified exit-code divergence (`exit 1` vs clean `exit 0`) and refutation
   (`Witnesses.refute_cleanMsg0_reject`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug02.DisproofComputational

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
  ProtocolConsumeMkCtx ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx protocolFindRecvChainCleanCtx_to_findRecvChain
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
open BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp (
  bug02AcceptAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary codeAtomLoaded_transfer_fast dup_entails
  mutantLoaded_to_plus rebindPlWith roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  bug02_prekey_bridge cliExtProtocol_recv_bug02 recvBug02Ops
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain cleanMsg0 recvCoins0 refute_cleanMsg0_reject
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-02-pqxdh-missing-discontinuity-prefix"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug02Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug02Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug02Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug02Hdr_slice_tree_0_ok

private def bug02RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug02RawLoadedCtx :
    SepPersistent bug02RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug02RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug02_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug02RawLoadedCtx ∗ bug02RawWritableInit) :=
  __static_carve_proof% bug02Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug02Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug02ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId),
    (bug02AcceptAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId),
    (LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off470AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off470AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off480AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off480AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off490AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off490AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off4a0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off4d0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_off62aAtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtomId),
    (LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtomId),
    (LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtomId),
    (LibsignalBinary.Generated.Cli.cst8_off48AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_64AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_64AtomId),
    (LibsignalBinary.Generated.Cli.str1_1_off3d5AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5AtomId),
    (LibsignalBinary.Generated.Cli.str1_1_off43eAtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtomId) ]

private def bug02Alias : AtomId → Option AtomId :=
  aliasWithExtra bug02ExtraAliases

private def bug02Pl : LinkPlacement :=
  rebindPlWith bug02Alias mutantCliBinPl

private def bug02ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug02Alias bug02Pl bug02RawLoadedCtx

private theorem bug02RawLoadedCtx_eq :
    bug02RawLoadedCtx = bug02ReboundLoadedCtx :=
  rebind_sep_eq% bug02Alias bug02Pl bug02RawLoadedCtx

private instance instSepPersistentBug02ReboundLoadedCtx :
    SepPersistent bug02ReboundLoadedCtx :=
  bug02RawLoadedCtx_eq ▸ instSepPersistentBug02RawLoadedCtx

private def bug02ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug02Alias bug02Pl bug02RawWritableInit

private theorem bug02RawWritableInit_eq :
    bug02RawWritableInit = bug02ReboundWritableInit :=
  rebind_sep_eq% bug02Alias bug02Pl bug02RawWritableInit

private def bug02LoadedPlus : SepProp :=
  MutantLoadedPlus bug02Pl bug02ReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
    bug02Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
    bug02Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off480Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom bug02Pl

private instance instSepPersistentBug02LoadedPlus :
    SepPersistent bug02LoadedPlus := by
  unfold bug02LoadedPlus; infer_instance

private theorem bug02Rebound_to_plus :
    bug02ReboundLoadedCtx ⊢ bug02LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug02ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
              bug02Pl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug02ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
              bug02Pl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug02ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              bug02Pl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Protocol.cst16_off200Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom _ (by extract_loaded_ctx))
      (roData_of_merged_pl bug02Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom _ (by extract_loaded_ctx))))))))))))))

set_option maxHeartbeats 2000000 in
private theorem bug02FullPlacement :
    LibsignalCliFullPlacement bug02Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug02FmtPlacement : CliRuntimeFmtPlacement bug02Pl := {}

private theorem bug02SymsPlacement : CliStoresTraitSymPlacement bug02Pl := {}

private theorem bug02TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug02_nonProtocol_ok :
    bug02LoadedPlus ⊢
      CliNonProtocolLoaded bug02Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug02LoadedPlus ⊢
      LibsignalCliCoreLoaded bug02Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug02LoadedPlus ⊢ PanicHookLoadedCtx bug02Pl := by extract_loaded_ctx
  have hcr : bug02LoadedPlus ⊢ CryptoFullLoadedCtx bug02Pl := by extract_loaded_ctx
  have hpro : bug02LoadedPlus ⊢ ProtocolExtRoCtx bug02Pl :=
    protocolExtRoCtx_of_siblings bug02FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug02LoadedPlus ⊢ SpqrFullLoadedCtx bug02Pl := by extract_loaded_ctx
  have hsro : bug02LoadedPlus ⊢ SpqrExtRoCtx bug02Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug02LoadedPlus ⊢ WireLoadedCtx bug02Pl := by extract_loaded_ctx
  have hparse : bug02LoadedPlus ⊢ CliParseLoadedCtx bug02Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug02Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug02LoadedPlus ⊢ CliAllLoadedCtx bug02Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug02LoadedPlus ⊢ LibsignalCliExtraLoaded bug02Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug02Pl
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

private theorem bug02_dirPut_ok :
    bug02LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_prot_ok : ProtocolCoreSubCtxs bug02Pl bug02LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug02_hrm_ok : bug02LoadedPlus ⊢ CliHrmLoadedCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_try_ok :
    bug02LoadedPlus ⊢ CliTryDecryptCodeCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_roLoc_ok :
    bug02LoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx
        bug02Pl := by
  extract_loaded_ctx

private theorem bug02_ser_ok :
    bug02LoadedPlus ⊢ ProtocolSessionSerializeCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_fmt_ok : bug02LoadedPlus ⊢ CliRuntimeFmtCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_set_ok :
    bug02LoadedPlus ⊢ ProtocolSetSessionStateCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_find_ok :
    bug02LoadedPlus ⊢ ProtocolFindRecvChainCtx bug02Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug02LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug02Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug02_codecs_ok :
    bug02LoadedPlus ⊢ ProtocolCodecsCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_derive_ok :
    bug02LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_bob_ok :
    bug02LoadedPlus ⊢ ProtocolInitBobSessionCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_rc_ok :
    bug02LoadedPlus ⊢ ProtocolRootKeyCreateChainCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_mkg_ok : bug02LoadedPlus ⊢ ProtocolMkgGenCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_cmk_ok :
    bug02LoadedPlus ⊢ ProtocolConsumeMkCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_ro400_ok :
    bug02LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
      bug02Pl := by
  extract_loaded_ctx

private theorem bug02_ro4d0_ok :
    bug02LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug02Pl := by
  extract_loaded_ctx

private theorem bug02_ro362_ok :
    bug02LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      bug02Pl := by
  extract_loaded_ctx

private theorem bug02_acc_loaded :
    bug02LoadedPlus ⊢ CodeAtomLoaded bug02AcceptAtom bug02Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug02LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
          bug02Pl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem bug02_canon_ok :
    bug02LoadedPlus ⊢ ProtocolPqxdhCanonCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_tf_ok :
    bug02LoadedPlus ⊢ EdwardsTorsionFreeCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_writable_ok :
    bug02ReboundWritableInit ⊢ LibsignalCliStaticWritable bug02Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug02`:** the real compiled
`libsignal-cli` mutant ELF (`Pqxdh::accept` omits the 32-byte `0xFF`
discontinuity prefix) rejects `bobSt0 + cleanMsg0` (`exit 1`) whereas the clean
binary accepts (`exit 0`), refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug02Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug02Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug02FullPlacement.runtime
  have hwire : WireSatisfiesModule bug02Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug02FullPlacement.wire
  obtain ⟨hpre, heval⟩ := bug02_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: cleanMsg0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug02LoadedPlus ∗ bug02ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug02_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug02RawLoadedCtx_eq, bug02RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug02Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug02FullPlacement bug02FmtPlacement
      bug02SymsPlacement (by decide) bug02TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain cleanMsg0.bytes
      recvCoins0 (by decide +kernel) recvBug02Ops (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug02_nonProtocol_ok bug02_dirPut_ok bug02_hrm_ok
      bug02_try_ok bug02_prot_ok bug02_ser_ok bug02_fmt_ok bug02_writable_ok
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_bug02 bug02FullPlacement bug02FmtPlacement hrt hwire
          bug02TlsLayout bug02_nonProtocol_ok bug02_prot_ok bug02_set_ok
          bug02_find_ok bug02_codecs_ok bug02_derive_ok bug02_bob_ok
          bug02_rc_ok bug02_mkg_ok bug02_cmk_ok bug02_roLoc_ok bug02_fmt_ok
          (by decide) bug02_acc_loaded (fun _ => rfl) bug02_ro400_ok
          bug02_ro4d0_ok bug02_ro362_ok bug02_canon_ok bug02_tf_ok)
  rw [heval] at hrun
  exact refute_cleanMsg0_reject hparse hrun

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug02.DisproofComputational
