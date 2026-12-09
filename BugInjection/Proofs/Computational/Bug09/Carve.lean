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
public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug09` (`Bug09.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-zero-base-key-pqxdh`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliasing:
- the 5 standard `Runtime → RustStd` code atoms (`runtimeStdAliasCanonId`),
- 2 dead-code-stripped `SHF_MERGE` `Crypto` constants (`cst16_off1d0 → cst16_off190`,
  `cst16_off1e0 → cst16_off140`), and
- the single mutated `Protocol` code atom (`Pqxdh::accept → MutantAtoms.Pqxdh::accept`).

Discharges `bug09_parse_ok`, `bug09_carve_static`, `bug09TlsLayout`, `bug09FullPlacement`,
`bug09_nonProtocol_loaded_ok` (`CliNonProtocolLoaded`, using `CryptoFullLoadedCtx`),
`bug09_cli{Hrm,HandshakeInit,TryDecrypt}_loaded_ok`, `bug09_protocolCoreSubCtxs_ok`, focused
clean `Protocol` sub-contexts, `bug09_mutantAccept_loaded_ok`, and `bug09_writable_ok`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug09.Carve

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
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolSessionCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx ProtocolCodecsCoreNoTryFromCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolConsumeMkCtx
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolRatchetCoreCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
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
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHandshakeInitCodeCtx CliHrmLoadedCtx CliTryDecryptCodeCtx
  cliHrmLoadedCtx_to_fmtHelpers cliHrmLoadedCtx_to_mainCore
)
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
open BugInjection.Proofs.Computational.Tier1b.MutantCarveBase (
  MutantCliParsePrimaryCtx MutantExtraPrimaryCtx codeAtom_xfer dup_entails
  rebindPl rebindSepTreeWith roData_of_merged runtimeStdAliasCanonId
)

abbrev bug09PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

set_option linter.style.nameCheck false in
elab_static_carve bug09Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug09Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug09Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug09Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug09` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug09_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x2418c0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug09Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug09LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug09LoadedCtx : SepPersistent bug09LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug09WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug09` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug09_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug09LoadedCtx ∗ bug09WritableInit) :=
  __static_carve_proof% bug09Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug09Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

/-- Alias map redirecting the 5 `Runtime → RustStd` code atoms, 2 GC'd `SHF_MERGE` `Crypto`
constants, and mutated `Pqxdh::accept` to their canonical `MutantPlacement` IDs. -/
@[expose] def bug09AliasCanonId (id : AtomId) : Option AtomId :=
  match runtimeStdAliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "curve25519_dalek" then
      if id.idx == LibsignalBinary.Generated.Crypto.cst16_off1d0Atom.id.idx then
        some LibsignalBinary.Generated.Crypto.cst16_off190Atom.id
      else if id.idx == LibsignalBinary.Generated.Crypto.cst16_off1e0Atom.id.idx then
        some LibsignalBinary.Generated.Crypto.cst16_off140Atom.id
      else none
    else if id.unit == "libsignal_protocol" then
      if id.idx == LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id.idx then
        some bug09PqxdhAcceptAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off470Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off480Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off480Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off490Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off4a0Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off62aAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom.id
      else none
    else none

/-- Concrete `LinkPlacement` for `Bug09` `mutantCliElfBytes`. -/
@[expose] def bug09Pl : LinkPlacement :=
  rebindPl bug09AliasCanonId mutantCliBinPl

local elab "__rebind_bug09_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTreeWith ``bug09AliasCanonId ``bug09Pl body
  return prop

local elab "__rebind_bug09_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTreeWith ``bug09AliasCanonId ``bug09Pl body
  return eqPrf

private def bug09ReboundLoadedCtx : SepProp :=
  __rebind_bug09_prop% bug09LoadedCtx

private theorem bug09LoadedCtx_eq :
    bug09LoadedCtx = bug09ReboundLoadedCtx :=
  __rebind_bug09_eq% bug09LoadedCtx

private instance instSepPersistentBug09ReboundLoadedCtx :
    SepPersistent bug09ReboundLoadedCtx :=
  bug09LoadedCtx_eq ▸ instSepPersistentBug09LoadedCtx

private def bug09ReboundWritableInit : SepProp :=
  __rebind_bug09_prop% bug09WritableInit

private theorem bug09WritableInit_eq :
    bug09WritableInit = bug09ReboundWritableInit :=
  __rebind_bug09_eq% bug09WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug09Pl` (`0-sorry`). -/
theorem bug09FullPlacement :
    LibsignalCliFullPlacement bug09Pl 0x2418c0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug09` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug09TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def bug09LoadedCtxPlus : SepProp :=
  bug09ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug09Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug09Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug09Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug09Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug09Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom bug09Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom bug09Pl

private instance instSepPersistentBug09LoadedCtxPlus :
    SepPersistent bug09LoadedCtxPlus := by
  unfold bug09LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug09LoadedCtx_to_plus :
    bug09ReboundLoadedCtx ⊢ bug09LoadedCtxPlus := by
  unfold bug09LoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (codeAtom_xfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom _
        (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
      (codeAtom_xfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom))))))))))

private theorem bug09_core_loaded_ok :
    bug09LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug09Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx, RuntimeLoadedCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug09_panicHook_loaded_ok :
    bug09LoadedCtxPlus ⊢ PanicHookLoadedCtx bug09Pl := by
  extract_loaded_ctx

private theorem bug09_cryptoFull_loaded_ok :
    bug09LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug09Pl := by
  extract_loaded_ctx

private theorem bug09_protocolExtRo_loaded_ok :
    bug09LoadedCtxPlus ⊢ ProtocolExtRoCtx bug09Pl :=
  protocolExtRoCtx_of_siblings bug09FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug09_spqrFull_loaded_ok :
    bug09LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug09Pl := by
  extract_loaded_ctx

private theorem bug09_spqrExtRo_loaded_ok :
    bug09LoadedCtxPlus ⊢ SpqrExtRoCtx bug09Pl := by
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off170Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off10Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.cst8_off68Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
    (dup_entails (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)
      (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom)))))))))))))

private theorem bug09_wire_loaded_ok :
    bug09LoadedCtxPlus ⊢ WireLoadedCtx bug09Pl := by
  extract_loaded_ctx

private theorem bug09_cliHrm_loaded_plus_ok :
    bug09LoadedCtxPlus ⊢ CliHrmLoadedCtx bug09Pl := by
  extract_loaded_ctx

theorem bug09_cliHrm_loaded_ok :
    bug09LoadedCtx ⊢ CliHrmLoadedCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus bug09_cliHrm_loaded_plus_ok

theorem bug09_cliHandshakeInit_loaded_ok :
    bug09LoadedCtx ⊢ CliHandshakeInitCodeCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_cliTryDecrypt_loaded_ok :
    bug09LoadedCtx ⊢ CliTryDecryptCodeCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_cliStoresDirPut_ok :
    bug09LoadedCtx ⊢ CliStoresDirPutCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug09_cliParse_loaded_ok :
    bug09LoadedCtxPlus ⊢ CliParseLoadedCtx bug09Pl := by
  have hprim : bug09LoadedCtxPlus ⊢ MutantCliParsePrimaryCtx bug09Pl := by extract_loaded_ctx
  have hsec : bug09LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off30Atom bug09Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantCliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug09_cliMisc_loaded_ok :
    bug09LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug09Pl ∗
      CodeAtomLoaded memsetAtom bug09Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug09Pl ∗
      MallocngExtCodeCtx bug09Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug09Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug09Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug09Pl := by
  extract_loaded_ctx

private theorem bug09_cliAll_loaded_ok :
    bug09LoadedCtxPlus ⊢ CliAllLoadedCtx bug09Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails (cliHrmLoadedCtx_to_mainCore bug09_cliHrm_loaded_plus_ok)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers bug09_cliHrm_loaded_plus_ok)
    (dup_entails bug09_cliParse_loaded_ok
    (dup_entails (by extract_loaded_ctx : bug09LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug09Pl)
    (dup_entails (by extract_loaded_ctx : bug09LoadedCtxPlus ⊢ CliStoresLoadedCtx bug09Pl)
    (dup_entails (by extract_loaded_ctx : bug09LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug09Pl)
      bug09_cliMisc_loaded_ok)))))

private theorem bug09_extra_loaded_ok :
    bug09LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug09Pl := by
  have hprim : bug09LoadedCtxPlus ⊢ MutantExtraPrimaryCtx bug09Pl := by extract_loaded_ctx
  have hsec : bug09LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug09Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` (`CryptoFullLoadedCtx`) from `bug09LoadedCtx`. -/
theorem bug09_nonProtocol_loaded_ok :
    bug09LoadedCtx ⊢
      CliNonProtocolLoaded bug09Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug09LoadedCtx_eq]
  refine Entails.trans bug09LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug09_core_loaded_ok
    (dup_entails bug09_panicHook_loaded_ok
      (dup_entails bug09_cryptoFull_loaded_ok
        (dup_entails bug09_protocolExtRo_loaded_ok
          (dup_entails bug09_spqrFull_loaded_ok
            (dup_entails bug09_spqrExtRo_loaded_ok
              (dup_entails bug09_wire_loaded_ok
                (dup_entails bug09_cliAll_loaded_ok
                  bug09_extra_loaded_ok)))))))

/-- Spatial projection of `ProtocolCoreSubCtxs` from `bug09LoadedCtx` (`0-sorry`). -/
theorem bug09_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug09Pl bug09LoadedCtx :=
  { core := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    crypto := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    codecsCore := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    session := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    allocDrop := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    ratchetCore := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    extra := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)
    fmtPrimary := bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx) }

theorem bug09_protocolCodecsCore_loaded_ok :
    bug09LoadedCtx ⊢ ProtocolCodecsCoreCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCtx` (needed for `SignalMessage::{new,verify_mac}`)
from `bug09LoadedCtx` (`0-sorry`). -/
theorem bug09_protocolCodecs_loaded_ok :
    bug09LoadedCtx ⊢ ProtocolCodecsCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_protocolSession_loaded_ok :
    bug09LoadedCtx ⊢ ProtocolSessionCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_setSessionState_ok :
    bug09LoadedCtx ⊢ ProtocolSetSessionStateCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_sessionSerialize_ok :
    bug09LoadedCtx ⊢ ProtocolSessionSerializeCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_handshakeKeysDerive_ok :
    bug09LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_pqxdhInfoRo_ok :
    bug09LoadedCtx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
        bug09Pl :=
  bug09_handshakeKeysDerive_ok.trans (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel)

theorem bug09_initBobSession_ok :
    bug09LoadedCtx ⊢ ProtocolInitBobSessionCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_rootKeyCreateChain_ok :
    bug09LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_mkgGen_ok :
    bug09LoadedCtx ⊢ ProtocolMkgGenCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_findRecvChain_ok :
    bug09LoadedCtx ⊢ ProtocolFindRecvChainCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug09LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug09Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug09_consumeMk_ok :
    bug09LoadedCtx ⊢ ProtocolConsumeMkCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_ckMsgKeys_ok :
    bug09LoadedCtx ⊢ ProtocolChainKeyMsgKeysCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_ckNext_ok :
    bug09LoadedCtx ⊢ ProtocolChainKeyNextCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug09_ratchetPanicLoc_ok :
    bug09LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug09Pl :=
  bug09LoadedCtx_eq ▸ Entails.trans bug09LoadedCtx_to_plus
    (by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx)

/-- Spatial projection of the mutated `<Pqxdh as Handshake>::accept` `MutantAtoms` code atom from
`bug09LoadedCtx` (`0-sorry`). -/
theorem bug09_mutantAccept_loaded_ok :
    bug09LoadedCtx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom bug09Pl := by
  rw [bug09LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug09WritableInit` (`0-sorry`). -/
theorem bug09_writable_ok :
    bug09WritableInit ⊢ LibsignalCliStaticWritable bug09Pl := by
  rw [bug09WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.Bug09.Carve
