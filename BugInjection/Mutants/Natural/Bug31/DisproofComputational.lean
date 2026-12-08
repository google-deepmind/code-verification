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
import BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug31` (`Pqxdh::accept` OTPK Identity-Key DH)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug31` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug31Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF PreKey `recv` execution of `bobSt0Opk + cleanMsgOpk0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_cleanHrm_runsTo`,
   `PrekeyRecvLeaf.cliExtProtocol_recv_pqxdhPatch .bug31`, and
   `Bug03And31Accept.pqxdh_patch_accept_ok .bug31`.
3. Certified exit-code divergence (`exit 1` vs clean `exit 0`) and refutation
   (`Witnesses.refute_cleanMsgOpk0_reject`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug31.DisproofComputational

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
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept (
  bug31AcceptAtom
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
  bug31_prekey_bridge cliExtProtocol_recv_pqxdhPatch recvPatchOps
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0Opk bobSt0Opk_inSpecDomain cleanMsgOpk0 recvCoins0
  refute_cleanMsgOpk0_reject
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-31-pqxdh-otpk-identity-key-dh"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug31Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug31Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug31Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug31Hdr_slice_tree_0_ok

private def bug31RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug31RawLoadedCtx :
    SepPersistent bug31RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug31RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug31_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug31RawLoadedCtx ∗ bug31RawWritableInit) :=
  __static_carve_proof% bug31Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug31Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug31ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId),
    (bug31AcceptAtom.id,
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

private def bug31Alias : AtomId → Option AtomId :=
  aliasWithExtra bug31ExtraAliases

private def bug31Pl : LinkPlacement :=
  rebindPlWith bug31Alias mutantCliBinPl

private def bug31ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug31Alias bug31Pl bug31RawLoadedCtx

private theorem bug31RawLoadedCtx_eq :
    bug31RawLoadedCtx = bug31ReboundLoadedCtx :=
  rebind_sep_eq% bug31Alias bug31Pl bug31RawLoadedCtx

private instance instSepPersistentBug31ReboundLoadedCtx :
    SepPersistent bug31ReboundLoadedCtx :=
  bug31RawLoadedCtx_eq ▸ instSepPersistentBug31RawLoadedCtx

private def bug31ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug31Alias bug31Pl bug31RawWritableInit

private theorem bug31RawWritableInit_eq :
    bug31RawWritableInit = bug31ReboundWritableInit :=
  rebind_sep_eq% bug31Alias bug31Pl bug31RawWritableInit

private def bug31LoadedPlus : SepProp :=
  MutantLoadedPlus bug31Pl bug31ReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
    bug31Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
    bug31Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off480Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug31Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom bug31Pl

private instance instSepPersistentBug31LoadedPlus :
    SepPersistent bug31LoadedPlus := by
  unfold bug31LoadedPlus; infer_instance

private theorem bug31Rebound_to_plus :
    bug31ReboundLoadedCtx ⊢ bug31LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug31ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
              bug31Pl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug31ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
              bug31Pl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug31ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              bug31Pl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Protocol.cst16_off200Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom _ (by extract_loaded_ctx))
      (roData_of_merged_pl bug31Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom _ (by extract_loaded_ctx))))))))))))))

set_option maxHeartbeats 2000000 in
private theorem bug31FullPlacement :
    LibsignalCliFullPlacement bug31Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug31FmtPlacement : CliRuntimeFmtPlacement bug31Pl := {}

private theorem bug31SymsPlacement : CliStoresTraitSymPlacement bug31Pl := {}

private theorem bug31TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug31_nonProtocol_ok :
    bug31LoadedPlus ⊢
      CliNonProtocolLoaded bug31Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug31LoadedPlus ⊢
      LibsignalCliCoreLoaded bug31Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug31LoadedPlus ⊢ PanicHookLoadedCtx bug31Pl := by extract_loaded_ctx
  have hcr : bug31LoadedPlus ⊢ CryptoFullLoadedCtx bug31Pl := by extract_loaded_ctx
  have hpro : bug31LoadedPlus ⊢ ProtocolExtRoCtx bug31Pl :=
    protocolExtRoCtx_of_siblings bug31FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug31LoadedPlus ⊢ SpqrFullLoadedCtx bug31Pl := by extract_loaded_ctx
  have hsro : bug31LoadedPlus ⊢ SpqrExtRoCtx bug31Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug31LoadedPlus ⊢ WireLoadedCtx bug31Pl := by extract_loaded_ctx
  have hparse : bug31LoadedPlus ⊢ CliParseLoadedCtx bug31Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug31Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug31LoadedPlus ⊢ CliAllLoadedCtx bug31Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug31LoadedPlus ⊢ LibsignalCliExtraLoaded bug31Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug31Pl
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

private theorem bug31_dirPut_ok :
    bug31LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_prot_ok : ProtocolCoreSubCtxs bug31Pl bug31LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug31_hrm_ok : bug31LoadedPlus ⊢ CliHrmLoadedCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_try_ok :
    bug31LoadedPlus ⊢ CliTryDecryptCodeCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_roLoc_ok :
    bug31LoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx
        bug31Pl := by
  extract_loaded_ctx

private theorem bug31_ser_ok :
    bug31LoadedPlus ⊢ ProtocolSessionSerializeCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_fmt_ok : bug31LoadedPlus ⊢ CliRuntimeFmtCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_set_ok :
    bug31LoadedPlus ⊢ ProtocolSetSessionStateCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_find_ok :
    bug31LoadedPlus ⊢ ProtocolFindRecvChainCtx bug31Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug31LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug31Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug31_codecs_ok :
    bug31LoadedPlus ⊢ ProtocolCodecsCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_derive_ok :
    bug31LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_bob_ok :
    bug31LoadedPlus ⊢ ProtocolInitBobSessionCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_rc_ok :
    bug31LoadedPlus ⊢ ProtocolRootKeyCreateChainCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_mkg_ok : bug31LoadedPlus ⊢ ProtocolMkgGenCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_cmk_ok :
    bug31LoadedPlus ⊢ ProtocolConsumeMkCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_ro400_ok :
    bug31LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
      bug31Pl := by
  extract_loaded_ctx

private theorem bug31_ro4d0_ok :
    bug31LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug31Pl := by
  extract_loaded_ctx

private theorem bug31_ro362_ok :
    bug31LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      bug31Pl := by
  extract_loaded_ctx

private theorem bug31_acc_loaded :
    bug31LoadedPlus ⊢ CodeAtomLoaded bug31AcceptAtom bug31Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug31LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
          bug31Pl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem bug31_canon_ok :
    bug31LoadedPlus ⊢ ProtocolPqxdhCanonCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_tf_ok :
    bug31LoadedPlus ⊢ EdwardsTorsionFreeCtx bug31Pl := by
  extract_loaded_ctx

private theorem bug31_writable_ok :
    bug31ReboundWritableInit ⊢ LibsignalCliStaticWritable bug31Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug31`:** the real compiled
`libsignal-cli` mutant ELF (`Pqxdh::accept` computes the optional OTPK DH with
`their_ik` instead of `their_ek`) rejects `bobSt0Opk + cleanMsgOpk0` (`exit 1`)
whereas the clean binary accepts (`exit 0`), refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug31Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug31Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug31FullPlacement.runtime
  have hwire : WireSatisfiesModule bug31Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug31FullPlacement.wire
  obtain ⟨hpre, heval⟩ := bug31_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0Opk
          (CryptoVerification.E2E.wirePrekey :: cleanMsgOpk0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug31LoadedPlus ∗ bug31ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug31_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug31RawLoadedCtx_eq, bug31RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug31Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug31FullPlacement bug31FmtPlacement
      bug31SymsPlacement (by decide) bug31TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0Opk rfl bobSt0Opk_inSpecDomain cleanMsgOpk0.bytes
      recvCoins0 (by decide +kernel) (recvPatchOps .bug31) (fun h => h) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug31_nonProtocol_ok bug31_dirPut_ok
      bug31_hrm_ok bug31_try_ok bug31_prot_ok bug31_ser_ok bug31_fmt_ok
      bug31_writable_ok
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_pqxdhPatch .bug31 bug31FullPlacement
          bug31FmtPlacement hrt hwire bug31TlsLayout bug31_nonProtocol_ok
          bug31_prot_ok bug31_set_ok bug31_find_ok bug31_codecs_ok
          bug31_derive_ok bug31_bob_ok bug31_rc_ok bug31_mkg_ok bug31_cmk_ok
          bug31_roLoc_ok bug31_fmt_ok (by decide) bug31_acc_loaded
          (fun _ => rfl) bug31_ro400_ok bug31_ro4d0_ok bug31_ro362_ok
          bug31_canon_ok bug31_tf_ok)
  rw [heval] at hrun
  exact refute_cleanMsgOpk0_reject hparse hrun

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug31.DisproofComputational
