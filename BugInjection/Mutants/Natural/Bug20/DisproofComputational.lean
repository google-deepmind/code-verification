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
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp
import BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp
import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug20` (Skipped Message Key Not Removed)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug20` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug20Pl` placement rebinding over `mutantCliElfBytes`
   (only `libsignal_protocol` is mutated; `Cli` is 100% clean).
2. Direct-ELF Whisper `recv` execution of `bobStSkipped + cleanMsg20_0.inner`
   via `WhisperRecvExec.cli_mutant_recv_whisper_runsTo`,
   `WhisperRecvExec.bug20_chain_clone_amortized_ok`, and
   `WhisperRecvExec.cliExtProtocol_recv_bug20`.
3. Certified session-file divergence (skipped key at counter 0 remains cached
   instead of being removed) and refutation
   (`Witnesses.refute_bobStSkipped_session_ne`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug20.DisproofComputational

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
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCoreCtx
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
open BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp (
  bug20MkCloneAtom
)
open BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp (
  bug20ChainCloneAtom
)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp (
  bug20ConsumeMkAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary codeAtomLoaded_transfer_fast dup_entails
  mutantLoaded_to_plus rebindPlWith roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec (
  bug20_chain_clone_amortized_ok bug20_whisper_bridge cliExtProtocol_recv_bug20
  cli_mutant_recv_whisper_runsTo recvBug20Ops
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobStSkipped bobStSkipped_inSpecDomain cleanMsg20_0 recvCoins1b
  refute_bobStSkipped_session_ne
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-20-skipped-message-key-find-without-remove"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug20Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug20Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug20Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug20Hdr_slice_tree_0_ok

private def bug20RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug20RawLoadedCtx :
    SepPersistent bug20RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug20RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug20_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug20RawLoadedCtx ∗ bug20RawWritableInit) :=
  __static_carve_proof% bug20Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug20Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug20ProtAlias (idx : Nat) : Option AtomId :=
  match idx with
  | 139 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
  | 140 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId
  | 141 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  | 198 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtomId
  | 263 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 266 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 424 => some CryptoVerification.BugInjection.MutantAtoms.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtomId
  | 544 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_42AtomId
  | 654 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId
  | 655 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId
  | 748 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
  | 750 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
  | 751 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
  | 753 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId
  | 754 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
  | 755 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
  | 757 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
  | 758 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId
  | 998 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_606AtomId
  | 1129 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId
  | 1130 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId
  | 1131 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId
  | 1132 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId
  | 1188 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off150AtomId
  | 1189 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off160AtomId
  | 1190 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off170AtomId
  | 1191 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off180AtomId
  | 1192 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off190AtomId
  | 1193 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0AtomId
  | 1194 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0AtomId
  | 1284 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtomId
  | 1304 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off5d4AtomId
  | 1311 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off742AtomId
  | 1312 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off778AtomId
  | _ => none

private def bug20Alias (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_protocol" then bug20ProtAlias id.idx
    else if id.unit == "tier1a_canon" then
      match id.idx with
      | 20 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
      | 201 => some CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
      | 202 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
      | _ => none
    else if id.unit == "tier1a_ro" then
      match id.idx with
      | 2000 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
      | 2001 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
      | 2002 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
      | 2003 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId
      | 2004 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
      | 2005 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
      | 2006 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
      | 2007 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId
      | 2008 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId
      | 2009 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
      | 2010 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId
      | 2011 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId
      | _ => none
    else none

private def bug20Pl : LinkPlacement :=
  rebindPlWith bug20Alias mutantCliBinPl

private def bug20ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug20Alias bug20Pl bug20RawLoadedCtx

private theorem bug20RawLoadedCtx_eq :
    bug20RawLoadedCtx = bug20ReboundLoadedCtx :=
  rebind_sep_eq% bug20Alias bug20Pl bug20RawLoadedCtx

private instance instSepPersistentBug20ReboundLoadedCtx :
    SepPersistent bug20ReboundLoadedCtx :=
  bug20RawLoadedCtx_eq ▸ instSepPersistentBug20RawLoadedCtx

private def bug20ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug20Alias bug20Pl bug20RawWritableInit

private theorem bug20RawWritableInit_eq :
    bug20RawWritableInit = bug20ReboundWritableInit :=
  rebind_sep_eq% bug20Alias bug20Pl bug20RawWritableInit

private def bug20TransferredProt : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug20Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug20Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom bug20Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug20Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom bug20Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom bug20Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug20Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom bug20Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom bug20Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom bug20Pl

private def bug20LoadedPlus : SepProp :=
  MutantLoadedPlus bug20Pl bug20ReboundLoadedCtx ∗
  bug20TransferredProt

private instance instSepPersistentBug20LoadedPlus :
    SepPersistent bug20LoadedPlus := by
  unfold bug20LoadedPlus bug20TransferredProt
  infer_instance

private theorem bug20Rebound_to_prot :
    bug20ReboundLoadedCtx ⊢ bug20TransferredProt := by
  unfold bug20TransferredProt
  exact
    dup_entails (Entails.trans (by extract_loaded_ctx : bug20ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug20Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug20ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug20Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug20ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom bug20Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug20ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug20Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (Entails.trans (by extract_loaded_ctx : bug20ReboundLoadedCtx ⊢ CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom bug20Pl) (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Protocol.cst16_off1c0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug20Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug20Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug20Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom _ (by extract_loaded_ctx))
      (roData_of_merged_pl bug20Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_296Atom _ (by extract_loaded_ctx))))))))))

private theorem bug20Rebound_to_plus :
    bug20ReboundLoadedCtx ⊢ bug20LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    bug20Rebound_to_prot

set_option maxHeartbeats 2000000 in
private theorem bug20FullPlacement :
    LibsignalCliFullPlacement bug20Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug20FmtPlacement : CliRuntimeFmtPlacement bug20Pl := {}

private theorem bug20SymsPlacement : CliStoresTraitSymPlacement bug20Pl := {}

private theorem bug20TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug20_nonProtocol_ok :
    bug20LoadedPlus ⊢
      CliNonProtocolLoaded bug20Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug20LoadedPlus ⊢
      LibsignalCliCoreLoaded bug20Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug20LoadedPlus ⊢ PanicHookLoadedCtx bug20Pl := by extract_loaded_ctx
  have hcr : bug20LoadedPlus ⊢ CryptoFullLoadedCtx bug20Pl := by extract_loaded_ctx
  have hpro : bug20LoadedPlus ⊢ ProtocolExtRoCtx bug20Pl :=
    protocolExtRoCtx_of_siblings bug20FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug20LoadedPlus ⊢ SpqrFullLoadedCtx bug20Pl := by extract_loaded_ctx
  have hsro : bug20LoadedPlus ⊢ SpqrExtRoCtx bug20Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug20LoadedPlus ⊢ WireLoadedCtx bug20Pl := by extract_loaded_ctx
  have hparse : bug20LoadedPlus ⊢ CliParseLoadedCtx bug20Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug20Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug20LoadedPlus ⊢ CliAllLoadedCtx bug20Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug20LoadedPlus ⊢ LibsignalCliExtraLoaded bug20Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug20Pl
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

private theorem bug20_dirPut_ok :
    bug20LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_prot_ok :
    ProtocolCoreSubCtxs bug20Pl bug20LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug20_hrm_ok : bug20LoadedPlus ⊢ CliHrmLoadedCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_try_ok :
    bug20LoadedPlus ⊢ CliTryDecryptCodeCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_serCore_ok :
    bug20LoadedPlus ⊢ ProtocolSessionSerializeCoreCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_fmt_ok : bug20LoadedPlus ⊢ CliRuntimeFmtCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_set_ok :
    bug20LoadedPlus ⊢ ProtocolSetSessionStateCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_find_ok :
    bug20LoadedPlus ⊢ ProtocolFindRecvChainCtx bug20Pl := by
  unfold ProtocolFindRecvChainCtx
  exact dup_entails (by extract_loaded_ctx)
    (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx)
        (Entails.trans
          (by extract_loaded_ctx :
            bug20LoadedPlus ⊢
              RODataAtomLoaded
                CryptoVerification.BugInjection.MutantAtoms.cst8_off38Atom
                bug20Pl)
          (roDataAtomLoaded_to_findRecvChainCst8
            (by decide) (by decide) (by decide) (by decide)))))

private theorem bug20_codecs_ok :
    bug20LoadedPlus ⊢ ProtocolCodecsCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_derive_ok :
    bug20LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_rc_ok :
    bug20LoadedPlus ⊢ ProtocolRootKeyCreateChainCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_mkg_ok :
    bug20LoadedPlus ⊢ ProtocolMkgGenCtx bug20Pl := by
  extract_loaded_ctx

private theorem bug20_cmk_loaded :
    bug20LoadedPlus ⊢ CodeAtomLoaded bug20ConsumeMkAtom bug20Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug20LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
          bug20Pl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem bug20_chain_loaded :
    bug20LoadedPlus ⊢ CodeAtomLoaded bug20ChainCloneAtom bug20Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug20LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
          bug20Pl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem bug20_mk_loaded :
    bug20LoadedPlus ⊢ CodeAtomLoaded bug20MkCloneAtom bug20Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug20LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
          bug20Pl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem bug20_writable_ok :
    bug20ReboundWritableInit ⊢ LibsignalCliStaticWritable bug20Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

@[expose] public section

/-- **Computational disproof for `Natural/Bug20`:** the real compiled
`libsignal-cli` mutant ELF (`skipped-message-key-find-without-remove`) accepts
`bobStSkipped + cleanMsg20_0.inner` while leaving the consumed skipped message
key in Bob's persisted session file, refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug20Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug20Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug20FullPlacement.runtime
  have hwire : WireSatisfiesModule bug20Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug20FullPlacement.wire
  obtain ⟨hpre, out, fs, heval, hne⟩ := bug20_whisper_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobStSkipped
          (CryptoVerification.E2E.wireWhisper :: cleanMsg20_0.inner)
          recvCoins1b)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug20LoadedPlus ∗ bug20ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug20_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug20RawLoadedCtx_eq, bug20RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug20Rebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_whisper_runsTo bug20FullPlacement bug20FmtPlacement
      bug20SymsPlacement (by decide) bug20TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobStSkipped rfl bobStSkipped_inSpecDomain
      cleanMsg20_0.inner recvCoins1b (by decide +kernel) recvBug20Ops
      (fun h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpre hcarve
      bug20_nonProtocol_ok bug20_dirPut_ok bug20_hrm_ok bug20_try_ok bug20_prot_ok
      bug20_serCore_ok bug20_fmt_ok bug20_writable_ok
      (fun s0 _ γ lseFlag featWord _ dq pa5 sa5 sret src ch paC saC =>
        bug20_chain_clone_amortized_ok bug20FullPlacement hrt _ _ γ lseFlag
          featWord bug20_nonProtocol_ok bug20_chain_loaded bug20_mk_loaded
          (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
          dq pa5 sa5 sret src ch paC saC)
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_bug20 bug20FullPlacement bug20FmtPlacement hrt hwire
          bug20_nonProtocol_ok bug20_prot_ok bug20_set_ok bug20_find_ok
          bug20_codecs_ok bug20_derive_ok bug20_rc_ok bug20_mkg_ok bug20_fmt_ok
          bug20_cmk_loaded bug20_mk_loaded (by decide) (by decide)
          (fun _ => rfl) (fun _ => rfl))
  rw [heval] at hrun
  exact refute_bobStSkipped_session_ne hparse hrun hne

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug20.DisproofComputational
