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
import BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug19` (`RootKey::create_chain` Omits Salt)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug19` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug19Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF PreKey `recv` execution of `bobSt0 + cleanMsg0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_cleanHrm_runsTo`,
   `PrekeyRecvDom.cliExtProtocol_recv_bug19`, and
   `Bug19CreateChain.bug19_root_key_create_chain_atom_ok`.
3. Certified exit-code divergence (`exit 1` vs clean `exit 0`) and refutation
   (`Witnesses.refute_cleanMsg0_reject`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug19.DisproofComputational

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
  ProtocolPqxdhAcceptCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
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
open BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain (
  bug19CreateChainAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails mutantLoaded_to_plus rebindPlWith
  roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_bug19 recvBug19Ops
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  bug19_prekey_bridge
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain cleanMsg0 recvCoins0 refute_cleanMsg0_reject
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-19-root-key-create-chain-omits-prior-root-salt"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug19Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug19Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug19Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug19Hdr_slice_tree_0_ok

private def bug19RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug19RawLoadedCtx :
    SepPersistent bug19RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug19RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug19_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug19RawLoadedCtx ∗ bug19RawWritableInit) :=
  __static_carve_proof% bug19Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug19Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug19ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtomId),
    (bug19CreateChainAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_180AtomId) ]

private def bug19Alias : AtomId → Option AtomId :=
  aliasWithExtra bug19ExtraAliases

private def bug19Pl : LinkPlacement :=
  rebindPlWith bug19Alias mutantCliBinPl

private def bug19ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug19Alias bug19Pl bug19RawLoadedCtx

private theorem bug19RawLoadedCtx_eq :
    bug19RawLoadedCtx = bug19ReboundLoadedCtx :=
  rebind_sep_eq% bug19Alias bug19Pl bug19RawLoadedCtx

private instance instSepPersistentBug19ReboundLoadedCtx :
    SepPersistent bug19ReboundLoadedCtx :=
  bug19RawLoadedCtx_eq ▸ instSepPersistentBug19RawLoadedCtx

private def bug19ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug19Alias bug19Pl bug19RawWritableInit

private theorem bug19RawWritableInit_eq :
    bug19RawWritableInit = bug19ReboundWritableInit :=
  rebind_sep_eq% bug19Alias bug19Pl bug19RawWritableInit

private def bug19LoadedPlus : SepProp :=
  MutantLoadedPlus bug19Pl bug19ReboundLoadedCtx ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
    bug19Pl

private instance instSepPersistentBug19LoadedPlus :
    SepPersistent bug19LoadedPlus := by
  unfold bug19LoadedPlus; infer_instance

private theorem bug19Rebound_to_plus :
    bug19ReboundLoadedCtx ⊢ bug19LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (roData_of_merged_pl bug19Pl
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
      (by extract_loaded_ctx))

set_option maxHeartbeats 2000000 in
private theorem bug19FullPlacement :
    LibsignalCliFullPlacement bug19Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug19FmtPlacement : CliRuntimeFmtPlacement bug19Pl := {}

private theorem bug19SymsPlacement : CliStoresTraitSymPlacement bug19Pl := {}

private theorem bug19TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug19_nonProtocol_ok :
    bug19LoadedPlus ⊢
      CliNonProtocolLoaded bug19Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug19LoadedPlus ⊢
      LibsignalCliCoreLoaded bug19Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug19LoadedPlus ⊢ PanicHookLoadedCtx bug19Pl := by extract_loaded_ctx
  have hcr : bug19LoadedPlus ⊢ CryptoFullLoadedCtx bug19Pl := by extract_loaded_ctx
  have hpro : bug19LoadedPlus ⊢ ProtocolExtRoCtx bug19Pl :=
    protocolExtRoCtx_of_siblings bug19FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug19LoadedPlus ⊢ SpqrFullLoadedCtx bug19Pl := by extract_loaded_ctx
  have hsro : bug19LoadedPlus ⊢ SpqrExtRoCtx bug19Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug19LoadedPlus ⊢ WireLoadedCtx bug19Pl := by extract_loaded_ctx
  have hparse : bug19LoadedPlus ⊢ CliParseLoadedCtx bug19Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug19Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug19LoadedPlus ⊢ CliAllLoadedCtx bug19Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug19LoadedPlus ⊢ LibsignalCliExtraLoaded bug19Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug19Pl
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

private theorem bug19_dirPut_ok :
    bug19LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_prot_ok :
    ProtocolCoreSubCtxs bug19Pl bug19LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug19_hrm_ok : bug19LoadedPlus ⊢ CliHrmLoadedCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_try_ok :
    bug19LoadedPlus ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_roLoc_ok :
    bug19LoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx
        bug19Pl := by
  extract_loaded_ctx

private theorem bug19_ser_ok :
    bug19LoadedPlus ⊢ ProtocolSessionSerializeCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_fmt_ok : bug19LoadedPlus ⊢ CliRuntimeFmtCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_set_ok :
    bug19LoadedPlus ⊢ ProtocolSetSessionStateCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_find_ok :
    bug19LoadedPlus ⊢ ProtocolFindRecvChainCtx bug19Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug19LoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          bug19Pl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug19_codecs_ok :
    bug19LoadedPlus ⊢ ProtocolCodecsCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_derive_ok :
    bug19LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_pqxdh_ok :
    bug19LoadedPlus ⊢ ProtocolPqxdhAcceptCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_bob_ok :
    bug19LoadedPlus ⊢ ProtocolInitBobSessionCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_mkg_ok :
    bug19LoadedPlus ⊢ ProtocolMkgGenCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_cmk_ok :
    bug19LoadedPlus ⊢ ProtocolConsumeMkCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_ro180_ok :
    bug19LoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
      bug19Pl := by
  extract_loaded_ctx

private theorem bug19_cc_loaded :
    bug19LoadedPlus ⊢ CodeAtomLoaded bug19CreateChainAtom bug19Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug19LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chainAtom
          bug19Pl)
    (codeAtomLoaded_transfer (by decide))

private theorem bug19_canon_ok :
    bug19LoadedPlus ⊢ ProtocolPqxdhCanonCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_tf_ok :
    bug19LoadedPlus ⊢ EdwardsTorsionFreeCtx bug19Pl := by
  extract_loaded_ctx

private theorem bug19_writable_ok :
    bug19ReboundWritableInit ⊢ LibsignalCliStaticWritable bug19Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug19`:** the real compiled
`libsignal-cli` mutant ELF (`RootKey::create_chain` omits prior root salt)
rejects `bobSt0 + cleanMsg0` (`exit 1`) whereas the clean binary accepts
(`exit 0`), refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug19Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug19Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug19FullPlacement.runtime
  have hwire : WireSatisfiesModule bug19Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug19FullPlacement.wire
  obtain ⟨hpre, heval⟩ := bug19_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: cleanMsg0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug19LoadedPlus ∗ bug19ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug19_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug19RawLoadedCtx_eq, bug19RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug19Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo bug19FullPlacement bug19FmtPlacement
      bug19SymsPlacement (by decide) bug19TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain cleanMsg0.bytes
      recvCoins0 (by decide +kernel) recvBug19Ops (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hpre hcarve bug19_nonProtocol_ok bug19_dirPut_ok bug19_hrm_ok
      bug19_try_ok bug19_prot_ok bug19_ser_ok bug19_fmt_ok bug19_writable_ok
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_bug19 bug19FullPlacement bug19FmtPlacement hrt hwire
          bug19TlsLayout bug19_nonProtocol_ok bug19_prot_ok bug19_set_ok
          bug19_find_ok bug19_codecs_ok bug19_derive_ok bug19_pqxdh_ok
          bug19_bob_ok bug19_mkg_ok bug19_cmk_ok bug19_roLoc_ok bug19_fmt_ok
          bug19_cc_loaded bug19_ro180_ok (by decide) (fun _ => rfl)
          bug19_canon_ok bug19_tf_ok)
  rw [heval] at hrun
  exact refute_cleanMsg0_reject hparse hrun

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug19.DisproofComputational
