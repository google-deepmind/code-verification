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
public import BugInjection.Proofs.Computational.SynPqxdh.CarveCommon
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug38` (`SynPqxdh.NaturalBug38Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes`
(`natural-38-triple-ratchet-decrypt-drops-spqr-state`) against
`GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 overlapping `Runtime → RustStd` atoms
and all 71 pruned `Cli → MutantAtoms` atoms into `natBug38Pl`, transfers the byte-identical
recompiled `Cli` code and `.rodata` atoms (both reloc-free and relocated), and discharges all
clean `Runtime`/`Crypto`/`Spqr`/`Wire`/`Protocol`/`Cli` loaded contexts (everything except the
4 mutated `try_decrypt_with_state` code/panic-line atoms) plus `NatBug38TryDecryptLoadedCtx`
(`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinEmptyConfig mutantCliBinCarveConfig mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookWritableInit)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolPqxdhCanonCtx
  ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx ProtocolRatchetCoreCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPrimaryMergedRoCtx ProtocolFmtPrimaryRoCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHandshakeInitCodeCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (codeAtomLoaded_transfer)
open BugInjection.Proofs.Computational.SynPqxdh.CarveCommon (
  CliParsePrimaryCtx ExtraPrimaryCtx SpqrExtPrimaryRoCtx
  cliAllLoadedCtx_of_parts cliNonProtocolLoaded_of_parts cliParseLoadedCtx_of_primary
  dup_entails extraLoadedCtx_of_primary protocolCoreSubCtxs_of_parts
  rebindPl roData_of_merged roData_transfer runtimeRustStdAliasCanonId spqrExtRoCtx_of_primary
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt (
  NatBug38TryDecryptLoadedCtx
)

set_option linter.style.nameCheck false in
elab_static_carve natBug38Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __natBug38Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __natBug38Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __natBug38Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug38` (`0-sorry`). -/
theorem natBug38_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  natBug38Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug38LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentNatBug38LoadedCtx : SepPersistent natBug38LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def natBug38WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Natural/Bug38` (`0-sorry`). -/
theorem natBug38_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (natBug38LoadedCtx ∗ natBug38WritableInit) :=
  __static_carve_proof% natBug38Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes natBug38Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

@[expose] def natBug38HsAliasIdx (i : Nat) : Option AtomId :=
  match i with
  | 2 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 3 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 10 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id
  | 12 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 16 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 18 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom.id
  | 20 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom.id
  | 21 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
  | 28 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
  | 32 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
  | 34 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
  | 47 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_2Atom.id
  | 49 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4Atom.id
  | 50 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_5Atom.id
  | 51 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8Atom.id
  | 52 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_9Atom.id
  | 53 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_10Atom.id
  | 55 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_14Atom.id
  | 58 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19Atom.id
  | 61 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_22Atom.id
  | 62 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_23Atom.id
  | 82 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_54Atom.id
  | 83 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_55Atom.id
  | 84 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56Atom.id
  | 85 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_57Atom.id
  | 100 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_82Atom.id
  | 103 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_85Atom.id
  | 105 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_87Atom.id
  | 108 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91Atom.id
  | 109 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93Atom.id
  | 110 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_94Atom.id
  | 138 =>
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom.id
  | 139 =>
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off10Atom.id
  | 153 =>
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom.id
  | 167 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom.id
  | 168 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom.id
  | 169 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id
  | 170 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom.id
  | 180 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom.id
  | 181 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom.id
  | _ => none

@[expose] def natBug38RtAliasIdx (i : Nat) : Option AtomId :=
  match i with
  | 22 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id
  | 24 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
  | 30 =>
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
  | 40 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id
  | 41 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id
  | 48 =>
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
  | 56 =>
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
  | 99 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom.id
  | 100 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id
  | 101 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom.id
  | 102 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id
  | 104 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom.id
  | 111 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id
  | 114 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id
  | 117 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id
  | 118 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id
  | 143 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom.id
  | 151 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id
  | 153 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id
  | 154 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id
  | 155 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id
  | 156 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom.id
  | 173 =>
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id
  | 248 =>
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70Atom.id
  | 249 =>
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80Atom.id
  | 268 =>
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18Atom.id
  | 288 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off1c6Atom.id
  | 289 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off1fbAtom.id
  | 291 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off24fAtom.id
  | 305 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off5a8Atom.id
  | 309 =>
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off682Atom.id
  | _ => none

/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` and 71 pruned
`Cli → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def natBug38AliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    runtimeRustStdAliasCanonId id
  else if id.unit == "libsignal_cli_handshake" then
    natBug38HsAliasIdx id.idx
  else if id.unit == "libsignal_cli_ratchet" then
    natBug38RtAliasIdx id.idx
  else none

/-- Concrete `LinkPlacement` for `Natural/Bug38` `mutantCliElfBytes`. -/
@[expose] def natBug38Pl : LinkPlacement :=
  rebindPl natBug38AliasCanonId mutantCliBinPl

private def natBug38ReboundLoadedCtx : SepProp :=
  __rebind_sep_prop% natBug38AliasCanonId natBug38Pl natBug38LoadedCtx

private theorem natBug38LoadedCtx_eq :
    natBug38LoadedCtx = natBug38ReboundLoadedCtx :=
  __rebind_sep_eq% natBug38AliasCanonId natBug38Pl natBug38LoadedCtx

private instance instSepPersistentNatBug38ReboundLoadedCtx :
    SepPersistent natBug38ReboundLoadedCtx :=
  natBug38LoadedCtx_eq ▸ instSepPersistentNatBug38LoadedCtx

private def natBug38ReboundWritableInit : SepProp :=
  __rebind_sep_prop% natBug38AliasCanonId natBug38Pl natBug38WritableInit

private theorem natBug38WritableInit_eq :
    natBug38WritableInit = natBug38ReboundWritableInit :=
  __rebind_sep_eq% natBug38AliasCanonId natBug38Pl natBug38WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `natBug38Pl` (`0-sorry`). -/
theorem natBug38FullPlacement :
    LibsignalCliFullPlacement natBug38Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Natural/Bug38` (`0-sorry`). -/
theorem natBug38TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

/-- Address equality bridging `MutantAtoms._115` and `Cli._115` for `NaturalBug38TryDecrypt`. -/
theorem natBug38_vt115_eq :
    natBug38Pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      natBug38Pl.atomAddr
        LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id := by
  decide

private def natBug38PlusRt : SepProp :=
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
    natBug38Pl

private instance instSepPersistent_natBug38PlusRt : SepPersistent natBug38PlusRt := by
  unfold natBug38PlusRt; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug38_plusRt_ok :
    natBug38ReboundLoadedCtx ⊢ natBug38PlusRt := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (natBug38ReboundLoadedCtx ⊢ CodeAtomLoaded primary natBug38Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary natBug38Pl natBug38Pl = true) →
      natBug38ReboundLoadedCtx ⊢ CodeAtomLoaded secondary natBug38Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold natBug38PlusRt
  exact dup_entails
    (hxfer
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (roData_of_merged
      VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
    (hxfer
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
      _ (by extract_loaded_ctx) (by decide))
    ((hxfer
      VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
      _ (by extract_loaded_ctx) (by decide)))))))

private def natBug38PlusCliCode : SepProp :=
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
    natBug38Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
    natBug38Pl

private instance instSepPersistent_natBug38PlusCliCode : SepPersistent natBug38PlusCliCode := by
  unfold natBug38PlusCliCode; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug38_plusCliCode_ok :
    natBug38ReboundLoadedCtx ⊢ natBug38PlusCliCode := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (natBug38ReboundLoadedCtx ⊢ CodeAtomLoaded primary natBug38Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary natBug38Pl natBug38Pl = true) →
      natBug38ReboundLoadedCtx ⊢ CodeAtomLoaded secondary natBug38Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold natBug38PlusCliCode
  exact dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
      _ (by extract_loaded_ctx) (by decide))
    (dup_entails
    (hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
      _ (by extract_loaded_ctx) (by decide))
    ((hxfer
      CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
      _ (by extract_loaded_ctx) (by decide)))))))))))))))

private def natBug38PlusCliRo1 : SepProp :=
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.cst8_off0Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_10Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_19Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_2Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_54Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_56Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_57Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_5Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_91Atom
    natBug38Pl

private instance instSepPersistent_natBug38PlusCliRo1 : SepPersistent natBug38PlusCliRo1 := by
  unfold natBug38PlusCliRo1; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug38_plusCliRo1_ok :
    natBug38ReboundLoadedCtx ⊢ natBug38PlusCliRo1 := by
  unfold natBug38PlusCliRo1
  exact dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom)
    (dup_entails
    (roData_transfer
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom)
    (dup_entails
    (roData_transfer
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_10Atom)
    (dup_entails
    (roData_transfer
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_19Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_2Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_54Atom)
    (dup_entails
    (roData_transfer
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_56Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_57Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_5Atom)
    ((roData_transfer
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_91Atom))))))))))))))))

private def natBug38PlusCliRo2 : SepProp :=
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_93Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_9Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off1fbAtom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off24fAtom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off2faAtom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off319Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off35Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off5a8Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off682Atom
    natBug38Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.str1_1_off89Atom
    natBug38Pl

private instance instSepPersistent_natBug38PlusCliRo2 : SepPersistent natBug38PlusCliRo2 := by
  unfold natBug38PlusCliRo2; infer_instance

set_option maxHeartbeats 4000000 in
private theorem natBug38_plusCliRo2_ok :
    natBug38ReboundLoadedCtx ⊢ natBug38PlusCliRo2 := by
  unfold natBug38PlusCliRo2
  exact dup_entails
    (roData_transfer
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_93Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_9Atom)
    (dup_entails
    (roData_of_merged
      LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom)
    (dup_entails
    (roData_of_merged
      LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom)
    (dup_entails
    (roData_of_merged
      LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom)
    (dup_entails
    (roData_of_merged
      LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.cst8_off0Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off35Atom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom)
    (dup_entails
    (roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off319Atom)
    ((roData_of_merged
      CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom))))))))))))))))

private def natBug38LoadedCtxPlus : SepProp :=
  natBug38ReboundLoadedCtx ∗
  natBug38PlusRt ∗
  natBug38PlusCliCode ∗
  natBug38PlusCliRo1 ∗
  natBug38PlusCliRo2

private instance instSepPersistentNatBug38LoadedCtxPlus :
    SepPersistent natBug38LoadedCtxPlus := by
  unfold natBug38LoadedCtxPlus; infer_instance

private theorem natBug38LoadedCtx_to_plus :
    natBug38ReboundLoadedCtx ⊢ natBug38LoadedCtxPlus := by
  unfold natBug38LoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails natBug38_plusRt_ok
      (dup_entails natBug38_plusCliCode_ok
        (dup_entails natBug38_plusCliRo1_ok natBug38_plusCliRo2_ok)))

private theorem natBug38_core_loaded_ok :
    natBug38LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded natBug38Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem natBug38_panicHook_loaded_ok :
    natBug38LoadedCtxPlus ⊢ PanicHookLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_cryptoFull_loaded_ok :
    natBug38LoadedCtxPlus ⊢ CryptoFullLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolExtRo_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolExtRoCtx natBug38Pl :=
  protocolExtRoCtx_of_siblings natBug38FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem natBug38_spqrFull_loaded_ok :
    natBug38LoadedCtxPlus ⊢ SpqrFullLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_spqrExtRo_loaded_ok :
    natBug38LoadedCtxPlus ⊢ SpqrExtRoCtx natBug38Pl :=
  spqrExtRoCtx_of_primary
    (by extract_loaded_ctx : natBug38LoadedCtxPlus ⊢ SpqrExtPrimaryRoCtx natBug38Pl)

private theorem natBug38_wire_loaded_ok :
    natBug38LoadedCtxPlus ⊢ WireLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_cliHrm_loaded_plus_ok :
    natBug38LoadedCtxPlus ⊢ CliHrmLoadedCtx natBug38Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` (excludes `CliTryDecryptCodeCtx`) (`0-sorry`). -/
theorem natBug38_cliHrm_loaded_ok :
    natBug38LoadedCtx ⊢ CliHrmLoadedCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_cliHrm_loaded_plus_ok

private theorem natBug38_cliParse_loaded_ok :
    natBug38LoadedCtxPlus ⊢ CliParseLoadedCtx natBug38Pl :=
  cliParseLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug38LoadedCtxPlus ⊢ CliParsePrimaryCtx natBug38Pl)

private theorem natBug38_cliStoresDrop_loaded_ok :
    natBug38LoadedCtxPlus ⊢ CliStoresDropLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_cliStores_loaded_ok :
    natBug38LoadedCtxPlus ⊢ CliStoresLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_cliSpqrSend_loaded_ok :
    natBug38LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_cliMisc_loaded_ok :
    natBug38LoadedCtxPlus ⊢
      MuslAllocDepsCtx natBug38Pl ∗
      CodeAtomLoaded memsetAtom natBug38Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom natBug38Pl ∗
      MallocngExtCodeCtx natBug38Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom natBug38Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom natBug38Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_cliAll_loaded_ok :
    natBug38LoadedCtxPlus ⊢ CliAllLoadedCtx natBug38Pl :=
  cliAllLoadedCtx_of_parts natBug38_cliHrm_loaded_plus_ok natBug38_cliParse_loaded_ok
    natBug38_cliStoresDrop_loaded_ok natBug38_cliStores_loaded_ok natBug38_cliSpqrSend_loaded_ok
    natBug38_cliMisc_loaded_ok

private theorem natBug38_extra_loaded_ok :
    natBug38LoadedCtxPlus ⊢ LibsignalCliExtraLoaded natBug38Pl :=
  extraLoadedCtx_of_primary
    (by extract_loaded_ctx : natBug38LoadedCtxPlus ⊢ ExtraPrimaryCtx natBug38Pl)
    (by extract_loaded_ctx)

/-- Spatial projection of `CliNonProtocolLoaded` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_nonProtocol_loaded_ok :
    natBug38LoadedCtx ⊢
      CliNonProtocolLoaded natBug38Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus
    (cliNonProtocolLoaded_of_parts natBug38_core_loaded_ok natBug38_panicHook_loaded_ok
      natBug38_cryptoFull_loaded_ok natBug38_protocolExtRo_loaded_ok natBug38_spqrFull_loaded_ok
      natBug38_spqrExtRo_loaded_ok natBug38_wire_loaded_ok natBug38_cliAll_loaded_ok
      natBug38_extra_loaded_ok)

private theorem natBug38_protocolCore_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolCoreCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolCrypto_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolCryptoCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolCodecsCore_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolCodecs_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolCodecsCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolSession_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolSessionCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolAllocDrop_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolAllocDropCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolRatchetCore_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolRatchetCoreCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_derive_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolHandshakeKeysDeriveCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_pqxdhAccept_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolPqxdhAcceptCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_initBob_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolInitBobSessionCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_rootKeyCreateChain_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolRootKeyCreateChainCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_findRecvChain_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx natBug38Pl :=
  Entails.trans (by extract_loaded_ctx : natBug38LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx natBug38Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem natBug38_ratchetPanicLoc_loaded_ok :
    natBug38LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx natBug38Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem natBug38_consumeMk_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolConsumeMkCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_setSessionState_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_sessionSerialize_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_ckMsgKeys_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolChainKeyMsgKeysCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_mkgGen_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolMkgGenCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_ckNext_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolChainKeyNextCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolExtra_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolExtraCtx natBug38Pl := by
  extract_loaded_ctx

private theorem natBug38_protocolFmtPrimary_loaded_ok :
    natBug38LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx natBug38Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliStoresDirPutCtx` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_cliStoresDirPut_ok :
    natBug38LoadedCtx ⊢ CliStoresDirPutCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_protocolCodecsCore_ok :
    natBug38LoadedCtx ⊢ ProtocolCodecsCoreCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_protocolSession_ok :
    natBug38LoadedCtx ⊢ ProtocolSessionCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_pqxdhCanon_ok :
    natBug38LoadedCtx ⊢ ProtocolPqxdhCanonCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_edwardsTorsionFree_ok :
    natBug38LoadedCtx ⊢ EdwardsTorsionFreeCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` from `natBug38LoadedCtx` (`0-sorry`). -/
theorem natBug38_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs natBug38Pl natBug38LoadedCtx :=
  protocolCoreSubCtxs_of_parts natBug38LoadedCtx_eq natBug38LoadedCtx_to_plus
    natBug38_protocolCore_loaded_ok natBug38_protocolCrypto_loaded_ok
    natBug38_protocolCodecsCore_ok natBug38_protocolSession_ok
    natBug38_protocolAllocDrop_loaded_ok natBug38_protocolRatchetCore_loaded_ok
    natBug38_protocolExtra_loaded_ok natBug38_protocolFmtPrimary_loaded_ok

/-- Spatial projection of `ProtocolCodecsCtx` (`0-sorry`). -/
theorem natBug38_codecs_ok : natBug38LoadedCtx ⊢ ProtocolCodecsCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolHandshakeKeysDeriveCtx` (`0-sorry`). -/
theorem natBug38_derive_ok : natBug38LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_derive_loaded_ok

/-- Spatial projection of clean `ProtocolPqxdhAcceptCtx` (`0-sorry`). -/
theorem natBug38_pqxdhAccept_ok : natBug38LoadedCtx ⊢ ProtocolPqxdhAcceptCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_pqxdhAccept_loaded_ok

/-- Spatial projection of clean `ProtocolInitBobSessionCtx` (`0-sorry`). -/
theorem natBug38_initBob_ok : natBug38LoadedCtx ⊢ ProtocolInitBobSessionCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_initBob_loaded_ok

/-- Spatial projection of `ProtocolRootKeyCreateChainCtx` (`0-sorry`). -/
theorem natBug38_rootKeyCreateChain_ok :
    natBug38LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸
    Entails.trans natBug38LoadedCtx_to_plus natBug38_rootKeyCreateChain_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` (`0-sorry`). -/
theorem natBug38_findRecvChain_ok : natBug38LoadedCtx ⊢ ProtocolFindRecvChainCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` (`0-sorry`). -/
theorem natBug38_ratchetPanicLoc_ok :
    natBug38LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolConsumeMkCtx` (`0-sorry`). -/
theorem natBug38_consumeMk_ok : natBug38LoadedCtx ⊢ ProtocolConsumeMkCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_consumeMk_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` (`0-sorry`). -/
theorem natBug38_setSessionState_ok : natBug38LoadedCtx ⊢ ProtocolSetSessionStateCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` (`0-sorry`). -/
theorem natBug38_sessionSerialize_ok :
    natBug38LoadedCtx ⊢ ProtocolSessionSerializeCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolChainKeyMsgKeysCtx` (`0-sorry`). -/
theorem natBug38_ckMsgKeys_ok : natBug38LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_ckMsgKeys_loaded_ok

/-- Spatial projection of `ProtocolMkgGenCtx` (`0-sorry`). -/
theorem natBug38_mkgGen_ok : natBug38LoadedCtx ⊢ ProtocolMkgGenCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_mkgGen_loaded_ok

/-- Spatial projection of `ProtocolChainKeyNextCtx` (`0-sorry`). -/
theorem natBug38_ckNext_ok : natBug38LoadedCtx ⊢ ProtocolChainKeyNextCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus natBug38_ckNext_loaded_ok

/-- Spatial projection of clean `CliHandshakeInitCodeCtx` (`0-sorry`). -/
theorem natBug38_cliHandshakeInit_loaded_ok :
    natBug38LoadedCtx ⊢ CliHandshakeInitCodeCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of the 3-atom mutated `NatBug38TryDecryptLoadedCtx` (`0-sorry`). -/
theorem natBug38_tryDecrypt_loaded_ok :
    natBug38LoadedCtx ⊢ NatBug38TryDecryptLoadedCtx natBug38Pl :=
  natBug38LoadedCtx_eq ▸ Entails.trans natBug38LoadedCtx_to_plus (by
    unfold NatBug38TryDecryptLoadedCtx
    extract_loaded_ctx)

/-- Spatial projection of `LibsignalCliStaticWritable` from `natBug38WritableInit` (`0-sorry`). -/
theorem natBug38_writable_ok :
    natBug38WritableInit ⊢ LibsignalCliStaticWritable natBug38Pl := by
  rw [natBug38WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Carve
