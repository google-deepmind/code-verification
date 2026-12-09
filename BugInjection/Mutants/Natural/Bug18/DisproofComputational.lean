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
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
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
import BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver
import BugInjection.Proofs.Computational.Tier1a.SendMutPure
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof for `Natural/Bug18` (`ChainKey` HMAC Swapped Key & Seed)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`)
directly against the real compiled `Natural/Bug18` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `bug18Pl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF `send` execution of `aliceSt0` (`helloBobBytes`, `sendCoins0`) via
   `OtrMutSendDriver.cli_mutant_send_otrMut_aliceSt0_runsTo` and
   `OtrMutSendDriver.cli_bug18_mut_ext_deps`.
3. Certified wire divergence (`SendMutPure.bug18_aliceSt0_send_ne_clean`) and
   refutation (`Witnesses.refute_aliceSt0_send_ne_wire`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Mutants.Natural.Bug18.DisproofComputational

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN bytesOfString)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded RODataAtomLoaded)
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
  cliAllLoadedCtx_to_spqrSend
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicConstLocationCtx PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  panicConstLocationCtx_of_roAtoms
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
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
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey (
  bug18MsgKeysAtom bug18NextCkAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  CliParsePrimaryCtx LibsignalCliExtraPrimaryCtx MutantLoadedPlus
  aliasWithExtra cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails mutantLoaded_to_plus rebindPlWith
  roData_of_merged_pl roData_of_reloc_match
)
open BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver (
  bug18_smNew_len_le cli_bug18_mut_ext_deps
  cli_mutant_send_otrMut_aliceSt0_runsTo otrMut_panic_of_nzDom
)
open BugInjection.Proofs.Computational.Tier1a.SendMutPure (
  bug18OtrOps bug18_aliceSt0_send_ne_clean
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  refute_aliceSt0_send_ne_wire
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-18-chain-key-hmac-swapped-key-and-seed"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

set_option linter.style.nameCheck false in
elab_static_carve bug18Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug18Hdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug18Hdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug18Hdr_slice_tree_0_ok

private def bug18RawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentBug18RawLoadedCtx :
    SepPersistent bug18RawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def bug18RawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem bug18_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug18RawLoadedCtx ∗ bug18RawWritableInit) :=
  __static_carve_proof% bug18Hdr mutantCliBinCarveConfig
    mutantCliElfBytes bug18Hdr_hdr_eq img inputs s0 s0.mem hparse hload

private def bug18ExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtomId),
    (bug18MsgKeysAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtomId),
    (bug18NextCkAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtomId),
    (LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId),
    (LibsignalBinary.Generated.Protocol.cst8_off20AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId),
    (LibsignalBinary.Generated.Protocol.cst8_off28AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId),
    (LibsignalBinary.Generated.Protocol.cst8_off30AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off150AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off150AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off160AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off160AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off170AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off170AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off180AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off180AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off190AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off190AtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_offb19AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_offb19AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_402AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_402AtomId) ]

private def bug18Alias : AtomId → Option AtomId :=
  aliasWithExtra bug18ExtraAliases

private def bug18Pl : LinkPlacement :=
  rebindPlWith bug18Alias mutantCliBinPl

private def bug18ReboundLoadedCtx : SepProp :=
  rebind_sep_prop% bug18Alias bug18Pl bug18RawLoadedCtx

private theorem bug18RawLoadedCtx_eq :
    bug18RawLoadedCtx = bug18ReboundLoadedCtx :=
  rebind_sep_eq% bug18Alias bug18Pl bug18RawLoadedCtx

private instance instSepPersistentBug18ReboundLoadedCtx :
    SepPersistent bug18ReboundLoadedCtx :=
  bug18RawLoadedCtx_eq ▸ instSepPersistentBug18RawLoadedCtx

private def bug18ReboundWritableInit : SepProp :=
  rebind_sep_prop% bug18Alias bug18Pl bug18RawWritableInit

private theorem bug18RawWritableInit_eq :
    bug18RawWritableInit = bug18ReboundWritableInit :=
  rebind_sep_eq% bug18Alias bug18Pl bug18RawWritableInit

private def bug18LoadedPlus : SepProp :=
  MutantLoadedPlus bug18Pl bug18ReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom
    bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off20Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off28Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst8_off30Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off150Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off160Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off180Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off190Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom bug18Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_402Atom bug18Pl

private instance instSepPersistentBug18LoadedPlus :
    SepPersistent bug18LoadedPlus := by
  unfold bug18LoadedPlus; infer_instance

private theorem bug18Rebound_to_plus :
    bug18ReboundLoadedCtx ⊢ bug18LoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          bug18ReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom
              bug18Pl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.cst8_off20Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.cst8_off28Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.cst8_off30Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off160Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Protocol.cst16_off1c0Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off50Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.cst16_off190Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_reloc_match bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom _ (by extract_loaded_ctx))
      (roData_of_reloc_match bug18Pl CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_402Atom _ (by extract_loaded_ctx)))))))))))))))))

set_option maxHeartbeats 2000000 in
private theorem bug18FullPlacement :
    LibsignalCliFullPlacement bug18Pl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem bug18FmtPlacement : CliRuntimeFmtPlacement bug18Pl := {}

private theorem bug18SymsPlacement : CliStoresTraitSymPlacement bug18Pl := {}

private theorem bug18TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem bug18_nonProtocol_ok :
    bug18LoadedPlus ⊢
      CliNonProtocolLoaded bug18Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : bug18LoadedPlus ⊢
      LibsignalCliCoreLoaded bug18Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : bug18LoadedPlus ⊢ PanicHookLoadedCtx bug18Pl := by
    extract_loaded_ctx
  have hcr : bug18LoadedPlus ⊢ CryptoFullLoadedCtx bug18Pl := by
    extract_loaded_ctx
  have hpro : bug18LoadedPlus ⊢ ProtocolExtRoCtx bug18Pl :=
    protocolExtRoCtx_of_siblings bug18FullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : bug18LoadedPlus ⊢ SpqrFullLoadedCtx bug18Pl := by
    extract_loaded_ctx
  have hsro : bug18LoadedPlus ⊢ SpqrExtRoCtx bug18Pl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : bug18LoadedPlus ⊢ WireLoadedCtx bug18Pl := by extract_loaded_ctx
  have hparse : bug18LoadedPlus ⊢ CliParseLoadedCtx bug18Pl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug18Pl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : bug18LoadedPlus ⊢ CliAllLoadedCtx bug18Pl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : bug18LoadedPlus ⊢ LibsignalCliExtraLoaded bug18Pl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl bug18Pl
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

private theorem bug18_dirPut_ok :
    bug18LoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_prot_ok :
    ProtocolCoreSubCtxs bug18Pl bug18LoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem bug18_hrm_ok : bug18LoadedPlus ⊢ CliHrmLoadedCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_codecs_ok : bug18LoadedPlus ⊢ ProtocolCodecsCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_ser_ok :
    bug18LoadedPlus ⊢ ProtocolSessionSerializeCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_fmt_ok : bug18LoadedPlus ⊢ CliRuntimeFmtCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_derive_ok :
    bug18LoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_pqxdh_ok :
    bug18LoadedPlus ⊢ ProtocolPqxdhAcceptCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_bob_ok :
    bug18LoadedPlus ⊢ ProtocolInitBobSessionCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_rc_ok :
    bug18LoadedPlus ⊢ ProtocolRootKeyCreateChainCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_find_ok :
    bug18LoadedPlus ⊢ ProtocolFindRecvChainCtx bug18Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug18LoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          bug18Pl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug18_mkg_ok :
    bug18LoadedPlus ⊢ ProtocolMkgGenCtx bug18Pl := by
  extract_loaded_ctx

private theorem bug18_writable_ok :
    bug18ReboundWritableInit ⊢ LibsignalCliStaticWritable bug18Pl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  extract_writable_init

private theorem bug18_mk_loaded :
    bug18LoadedPlus ⊢ CodeAtomLoaded bug18MsgKeysAtom bug18Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug18LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey12message_keysAtom
          bug18Pl)
    (codeAtomLoaded_transfer (by decide))

private theorem bug18_nx_loaded :
    bug18LoadedPlus ⊢ CodeAtomLoaded bug18NextCkAtom bug18Pl :=
  Entails.trans
    (by extract_loaded_ctx :
      bug18LoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom
          bug18Pl)
    (codeAtomLoaded_transfer (by decide))

private theorem bug18_loc321_ok :
    bug18LoadedPlus ⊢ PanicConstLocationCtx
      (bytesOfString "attempt to add with overflow")
      (bug18Pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id) :=
  panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow")
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
    LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom
    50 0x000000a8#32 0x00000014#32
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by decide) (by decide)

@[expose] public section

/-- **Computational disproof for `Natural/Bug18`:** the real compiled
`libsignal-cli` mutant ELF (`ChainKey` swaps HMAC key and seed) refutes
byte-exact Lemma-4 refinement `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    bug18Hdr_parse_ok
  have hrt : RuntimeSatisfiesModule bug18Pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      bug18FullPlacement.runtime
  have hwire : WireSatisfiesModule bug18Pl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug18FullPlacement.wire
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0)) =
        .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug18LoadedPlus ∗ bug18ReboundWritableInit) := fun s0 hload =>
    Entails.trans (bug18_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [bug18RawLoadedCtx_eq, bug18RawWritableInit_eq]
        exact AtomSep.sepConj_mono bug18Rebound_to_plus Entails.rfl))
  obtain ⟨smMut, _, _, _, heval, _, hrun⟩ :=
    cli_mutant_send_otrMut_aliceSt0_runsTo
      bug18FullPlacement bug18FmtPlacement bug18SymsPlacement (by decide)
      bug18TlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      (bug18OtrOps CryptoVerification.SignalSession.realCrypto.F)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      bug18_smNew_len_le (fun _ _ _ => trivial)
      hcarve bug18_nonProtocol_ok bug18_dirPut_ok bug18_hrm_ok bug18_prot_ok bug18_ser_ok
      bug18_fmt_ok bug18_derive_ok bug18_pqxdh_ok bug18_bob_ok bug18_rc_ok
      bug18_find_ok bug18_writable_ok
      (fun s0 _ γ lseFlag featWord _ => by
        dsimp only
        let inp := CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0
        let pops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutProtocolOps
        let sops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutStoresSpqrOps
          (bug18OtrOps CryptoVerification.SignalSession.realCrypto.F)
        let hops := BugInjection.Proofs.Computational.Tier1a.SingleCallExec.sendOnlyHrmOps
          pops sops (LibsignalBinary.Proofs.Cli.MainDeps.hrmStackMax pops sops)
        let o := LibsignalBinary.Proofs.Cli.MainBridge8.cliExecEval
          (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops)
          (.send (CryptoVerification.SignalSession.partyAddress .B))
          (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs inp))
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0.toList
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
        let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
          (bug18Pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
        let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full
            bug18FullPlacement) s0.sp inp (· = o)
          0x200040#64 9 γ
        let mainCtx := CliMainStartupCtx m (bug18LoadedPlus ∗ AtomSep.emp) s0.sp inp
          0x200040#64 CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr
          tp 9 lseFlag featWord
        have hproj : ∀ {P : SepProp}, bug18LoadedPlus ⊢ P → mainCtx ⊢ P := fun h =>
          Entails.trans (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel) h
        have hnp := hproj bug18_nonProtocol_ok
        have hpanic := cliPanicLocContracts_of_nonProtocol bug18FullPlacement
          bug18TlsLayout inp (· = o) s0.sp γ lseFlag featWord
          (Entails.trans (by sep_cancel : (bug18LoadedPlus ∗ AtomSep.emp) ⊢ bug18LoadedPlus)
            bug18_nonProtocol_ok)
        obtain ⟨hextMut, hckp⟩ := cli_bug18_mut_ext_deps
          bug18FullPlacement hrt hwire inp (· = o) s0.sp γ lseFlag hnp
          { core := hproj bug18_prot_ok.core
            crypto := hproj bug18_prot_ok.crypto
            codecsCore := hproj bug18_prot_ok.codecsCore
            session := hproj bug18_prot_ok.session
            allocDrop := hproj bug18_prot_ok.allocDrop
            ratchetCore := hproj bug18_prot_ok.ratchetCore
            extra := hproj bug18_prot_ok.extra
            fmtPrimary := hproj bug18_prot_ok.fmtPrimary }
          (hproj bug18_codecs_ok) (hproj bug18_mkg_ok)
          (hproj bug18_mk_loaded) (hproj bug18_nx_loaded)
          (hproj bug18_loc321_ok)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          hpanic (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
        have hspqr_ctx : mainCtx ⊢ CliSpqrSendLoadedCtx bug18Pl :=
          cliAllLoadedCtx_to_spqrSend
            (Entails.trans hnp (by unfold CliNonProtocolLoaded; sep_cancel))
        exact ⟨hextMut, fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt
            tape pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 _ _ hsf1
            hsf2 hpt1 hpt2 hpqr_len hval hterm hpan _ hpa hsa hsend_ok hsend_p =>
          otrMut_panic_of_nzDom bug18FullPlacement.cliAll.spqrSend hspqr_ctx
            hextMut hckp (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
            rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
            haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsf1 hsf2 hpt1 hpt2
            hpqr_len hval hterm hpan hpa hsa hsend_ok hsend_p⟩)
  exact refute_aliceSt0_send_ne_wire hparse hrun
    (bug18_aliceSt0_send_ne_clean heval)

#print axioms disproof

end

end BugInjection.Mutants.Natural.Bug18.DisproofComputational
