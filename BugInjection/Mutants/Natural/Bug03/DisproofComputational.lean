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
# Computational Disproof for `Natural/Bug03` (`Pqxdh::accept` Canonicality Wrong Key)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug03` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug03Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF PreKey `recv` execution of `bobSt0 + highBitMsg0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_cleanHrm_runsTo`,
   `PrekeyRecvLeaf.cliExtProtocol_recv_pqxdhPatch .bug03`, and
   `Bug03And31Accept.pqxdh_patch_accept_ok .bug03`.
3. Certified exit-code divergence (`exit 0` vs clean `exit 1`) and refutation
   (`Witnesses.refute_highBit_accept`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug03.DisproofComputational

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
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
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
  bug03AcceptAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails mutantLoaded_to_plus rebindPlWith
  roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  bug03_prekey_bridge cliExtProtocol_recv_pqxdhPatch recvPatchOps
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain highBitMsg0 recvCoins0 refute_highBit_accept
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-03-pqxdh-canonicality-wrong-key"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug03Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug03Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug03Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug03Hdr_slice_tree_0_ok

private def bug03RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug03RawLoadedCtx :
    SepPersistent bug03RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug03RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug03_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug03RawLoadedCtx ∗ bug03RawWritableInit) :=
  __static_carve_proof% bug03Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug03Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug03ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId),
    (bug03AcceptAtom.id,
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
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtomId) ]

private def bug03Alias : AtomId → Option AtomId :=
  aliasWithExtra bug03ExtraAliases

private def bug03Pl : LinkPlacement :=
  rebindPlWith bug03Alias mutantCliBinPl

private def bug03ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug03Alias bug03Pl bug03RawLoadedCtx

private theorem bug03RawLoadedCtx_eq :
    bug03RawLoadedCtx = bug03ReboundLoadedCtx :=
  rebind_sep_eq% bug03Alias bug03Pl bug03RawLoadedCtx

private instance instSepPersistentBug03ReboundLoadedCtx :
    SepPersistent bug03ReboundLoadedCtx :=
  bug03RawLoadedCtx_eq ▸ instSepPersistentBug03RawLoadedCtx

private def bug03ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug03Alias bug03Pl bug03RawWritableInit

private theorem bug03RawWritableInit_eq :
    bug03RawWritableInit = bug03ReboundWritableInit :=
  rebind_sep_eq% bug03Alias bug03Pl bug03RawWritableInit

private def bug03LoadedPlus : SepProp :=
  MutantLoadedPlus bug03Pl bug03ReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
    bug03Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
    bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off480Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom bug03Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom bug03Pl

private instance instSepPersistentBug03LoadedPlus :
    SepPersistent bug03LoadedPlus := by
  unfold bug03LoadedPlus; infer_instance

private theorem bug03Rebound_to_plus :
    bug03ReboundLoadedCtx ⊢ bug03LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug03ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
              bug03Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug03ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
              bug03Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails (roData_of_merged_pl bug03Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Protocol.cst16_off200Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug03Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug03Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug03Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off4d0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug03Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom _ (by extract_loaded_ctx))
      (roData_of_merged_pl bug03Pl CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom _ (by extract_loaded_ctx))))))))))

set_option maxHeartbeats 2000000 in
private theorem bug03FullPlacement :
    LibsignalCliFullPlacement bug03Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug03FmtPlacement : CliRuntimeFmtPlacement bug03Pl := {}

private theorem bug03SymsPlacement : CliStoresTraitSymPlacement bug03Pl := {}

private theorem bug03TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug03_nonProtocol_ok :
    bug03LoadedPlus ⊢
      CliNonProtocolLoaded bug03Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug03LoadedPlus ⊢
      LibsignalCliCoreLoaded bug03Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug03LoadedPlus ⊢ PanicHookLoadedCtx bug03Pl := by extract_loaded_ctx
  have hcr : bug03LoadedPlus ⊢ CryptoFullLoadedCtx bug03Pl := by extract_loaded_ctx
  have hpro : bug03LoadedPlus ⊢ ProtocolExtRoCtx bug03Pl :=
    protocolExtRoCtx_of_siblings bug03FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug03LoadedPlus ⊢ SpqrFullLoadedCtx bug03Pl := by extract_loaded_ctx
  have hsro : bug03LoadedPlus ⊢ SpqrExtRoCtx bug03Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug03LoadedPlus ⊢ WireLoadedCtx bug03Pl := by extract_loaded_ctx
  have hparse : bug03LoadedPlus ⊢ CliParseLoadedCtx bug03Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug03Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug03LoadedPlus ⊢ CliAllLoadedCtx bug03Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug03LoadedPlus ⊢ LibsignalCliExtraLoaded bug03Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug03Pl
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

private theorem bug03_dirPut_ok :
    bug03LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_prot_ok : ProtocolCoreSubCtxs bug03Pl bug03LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug03_hrm_ok : bug03LoadedPlus ⊢ CliHrmLoadedCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_try_ok :
    bug03LoadedPlus ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_roLoc_ok :
    bug03LoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx
        bug03Pl := by
  extract_loaded_ctx

private theorem bug03_ser_ok :
    bug03LoadedPlus ⊢ ProtocolSessionSerializeCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_fmt_ok : bug03LoadedPlus ⊢ CliRuntimeFmtCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_set_ok :
    bug03LoadedPlus ⊢ ProtocolSetSessionStateCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_find_ok :
    bug03LoadedPlus ⊢ ProtocolFindRecvChainCtx bug03Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug03LoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          bug03Pl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug03_codecs_ok :
    bug03LoadedPlus ⊢ ProtocolCodecsCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_derive_ok :
    bug03LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_bob_ok :
    bug03LoadedPlus ⊢ ProtocolInitBobSessionCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_rc_ok :
    bug03LoadedPlus ⊢ ProtocolRootKeyCreateChainCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_mkg_ok : bug03LoadedPlus ⊢ ProtocolMkgGenCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_cmk_ok :
    bug03LoadedPlus ⊢ ProtocolConsumeMkCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_ro400_ok :
    bug03LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
      bug03Pl := by
  extract_loaded_ctx

private theorem bug03_ro4d0_ok :
    bug03LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom bug03Pl := by
  extract_loaded_ctx

private theorem bug03_ro362_ok :
    bug03LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      bug03Pl := by
  extract_loaded_ctx

private theorem bug03_acc_loaded :
    bug03LoadedPlus ⊢ CodeAtomLoaded bug03AcceptAtom bug03Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug03LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
          bug03Pl)
    (codeAtomLoaded_transfer (by decide))

private theorem bug03_canon_ok :
    bug03LoadedPlus ⊢ ProtocolPqxdhCanonCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_tf_ok :
    bug03LoadedPlus ⊢ EdwardsTorsionFreeCtx bug03Pl := by
  extract_loaded_ctx

private theorem bug03_writable_ok :
    bug03ReboundWritableInit ⊢ LibsignalCliStaticWritable bug03Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug03`:** the real compiled
`libsignal-cli` mutant ELF (`Pqxdh::accept` checks canonicality of `their_ik`
instead of `their_ek`) accepts `bobSt0 + highBitMsg0` (`exit 0`) whereas the
clean binary rejects (`exit 1`), refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug03Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug03Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug03FullPlacement.runtime
  have hwire : WireSatisfiesModule bug03Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug03FullPlacement.wire
  obtain ⟨hpre, out, fs, heval⟩ := bug03_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: highBitMsg0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug03LoadedPlus ∗ bug03ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug03_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug03RawLoadedCtx_eq, bug03RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug03Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug03FullPlacement bug03FmtPlacement
      bug03SymsPlacement (by decide) bug03TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain highBitMsg0.bytes
      recvCoins0 (by decide +kernel) (recvPatchOps .bug03) (fun h => h) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug03_nonProtocol_ok bug03_dirPut_ok
      bug03_hrm_ok bug03_try_ok bug03_prot_ok bug03_ser_ok bug03_fmt_ok
      bug03_writable_ok
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_pqxdhPatch .bug03 bug03FullPlacement
          bug03FmtPlacement hrt hwire bug03TlsLayout bug03_nonProtocol_ok
          bug03_prot_ok bug03_set_ok bug03_find_ok bug03_codecs_ok
          bug03_derive_ok bug03_bob_ok bug03_rc_ok bug03_mkg_ok bug03_cmk_ok
          bug03_roLoc_ok bug03_fmt_ok (by decide) bug03_acc_loaded
          (fun _ => rfl) bug03_ro400_ok bug03_ro4d0_ok bug03_ro362_ok
          bug03_canon_ok bug03_tf_ok)
  rw [heval] at hrun
  exact refute_highBit_accept hparse hrun

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug03.DisproofComputational
