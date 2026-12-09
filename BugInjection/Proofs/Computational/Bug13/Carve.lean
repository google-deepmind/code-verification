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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug13` (`Bug13.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-signal-msg-canonical-mac`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliasing:
- the 5 standard `Runtime → RustStd` code atoms (`runtimeStdAliasCanonId`), and
- the 21 recompiled `Protocol → MutantAtoms` atoms (5 code + 16 `.rodata`), transferring the 3
  unchanged `ProtocolCodecsCoreNoTryFromCtx` code atoms (`PreKeySignalMessage::new`,
  `SignalMessage::encoded_len`, `PreKeySignalMessage::encoded_len`) via `codeAtom_xfer` and the
  3 `.rodata` constants (`cst16_off{500,510,520}`) via `roData_of_merged`.

Discharges `bug13_parse_ok`, `bug13_carve_static`, `bug13TlsLayout`, `bug13FullPlacement`,
`bug13_nonProtocol_loaded_ok`, `bug13_protocolCoreSubCtxs_ok`, `bug13_signalMessageMac_loaded_ok`,
`bug13_mutantTryFrom_loaded_ok`, `bug13_mutantSmEncode_loaded_ok`, and `bug13_writable_ok`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug13.Carve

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
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolPqxdhCanonCtx
  ProtocolRatchetPqxdhCtx ProtocolSessionCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain protocolRatchetPqxdhCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPrimaryMergedRoCtx ProtocolFmtPrimaryRoCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeAddressesAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (verifyMacAtom)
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

abbrev bug13SignalMessageTryFromAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev bug13ProtoSignalMessageEncodeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto4wire13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message6encodeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEB9Atom

set_option linter.style.nameCheck false in
elab_static_carve bug13Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug13Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug13Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug13Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug13` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug13_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241b50#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug13Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug13LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug13LoadedCtx : SepPersistent bug13LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug13WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug13` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug13_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug13LoadedCtx ∗ bug13WritableInit) :=
  __static_carve_proof% bug13Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug13Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 `Runtime → RustStd` code atoms and the 49 recompiled
`Protocol → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug13AliasCanonId (id : AtomId) : Option AtomId :=
  match runtimeStdAliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_protocol" then
      if id.idx == LibsignalBinary.Generated.Protocol.cst16_off4f0Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off4f0Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off500Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off500Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off510Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off510Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off520Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off520Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off560Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off560Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off570Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off570Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off580Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off580Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off590Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off590Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off5a0Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off5a0Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off670Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off670Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off680Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst16_off680Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off148Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst8_off148Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst8_offa8Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst8_offa8Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.cst8_offc8Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst8_offc8Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off122eAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.str1_1_off122eAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_59Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_59Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_60Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_60Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_61Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_61Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_64Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_64Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_65Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_65Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_79Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_79Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_120Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_120Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_121Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_121Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_250Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_250Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_326Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_326Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_327Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_327Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_328Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_328Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_350Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_350Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_371Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_371Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_372Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_372Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_510Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_511Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_559Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_560Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_574Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_649Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_650Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_715Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_716Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_716Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_717Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_718Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_719Atom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id.idx then
        some bug13SignalMessageTryFromAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRjNtB6_5Debug3fmtCsaH01afIOROt_18libsignal_protocolAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRjNtB6_5Debug3fmtCsaH01afIOROt_18libsignal_protocolAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom.id
      else if id.idx == LibsignalBinary.Generated.Protocol.rNvXsr_NtCslxaXlBbp2xk_5prost5errorNtB5_11EncodeErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvXsr_NtCslxaXlBbp2xk_5prost5errorNtB5_11EncodeErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtom.id
      else none
    else none

/-- Concrete `LinkPlacement` for `Bug13` `mutantCliElfBytes`. -/
@[expose] def bug13Pl : LinkPlacement :=
  rebindPl bug13AliasCanonId mutantCliBinPl

local elab "__rebind_bug13_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTreeWith ``bug13AliasCanonId ``bug13Pl body
  return prop

local elab "__rebind_bug13_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTreeWith ``bug13AliasCanonId ``bug13Pl body
  return eqPrf

private def bug13ReboundLoadedCtx : SepProp :=
  __rebind_bug13_prop% bug13LoadedCtx

private theorem bug13LoadedCtx_eq :
    bug13LoadedCtx = bug13ReboundLoadedCtx :=
  __rebind_bug13_eq% bug13LoadedCtx

private instance instSepPersistentBug13ReboundLoadedCtx :
    SepPersistent bug13ReboundLoadedCtx :=
  bug13LoadedCtx_eq ▸ instSepPersistentBug13LoadedCtx

private def bug13ReboundWritableInit : SepProp :=
  __rebind_bug13_prop% bug13WritableInit

private theorem bug13WritableInit_eq :
    bug13WritableInit = bug13ReboundWritableInit :=
  __rebind_bug13_eq% bug13WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug13Pl` (`0-sorry`). -/
theorem bug13FullPlacement :
    LibsignalCliFullPlacement bug13Pl 0x241b50#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug13` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug13TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def bug13LoadedCtxPlus : SepProp :=
  bug13ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom bug13Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off500Atom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off510Atom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off520Atom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off570Atom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom bug13Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom bug13Pl

private instance instSepPersistentBug13LoadedCtxPlus :
    SepPersistent bug13LoadedCtxPlus := by
  unfold bug13LoadedCtxPlus; infer_instance

set_option maxHeartbeats 6000000 in
private theorem bug13LoadedCtx_to_plus :
    bug13ReboundLoadedCtx ⊢ bug13LoadedCtxPlus := by
  unfold bug13LoadedCtxPlus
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
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off500Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off510Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off520Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off570Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_574Atom))))))))))))))))))

private theorem bug13_core_loaded_ok :
    bug13LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug13Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx, RuntimeLoadedCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug13_panicHook_loaded_ok :
    bug13LoadedCtxPlus ⊢ PanicHookLoadedCtx bug13Pl := by
  extract_loaded_ctx

private theorem bug13_cryptoFull_loaded_ok :
    bug13LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug13Pl := by
  extract_loaded_ctx

private theorem bug13_protocolExtRo_loaded_ok :
    bug13LoadedCtxPlus ⊢ ProtocolExtRoCtx bug13Pl :=
  protocolExtRoCtx_of_siblings bug13FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug13_spqrFull_loaded_ok :
    bug13LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug13Pl := by
  extract_loaded_ctx

private theorem bug13_spqrExtRo_loaded_ok :
    bug13LoadedCtxPlus ⊢ SpqrExtRoCtx bug13Pl := by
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

private theorem bug13_wire_loaded_ok :
    bug13LoadedCtxPlus ⊢ WireLoadedCtx bug13Pl := by
  extract_loaded_ctx

private theorem bug13_cliHrm_loaded_plus_ok :
    bug13LoadedCtxPlus ⊢ CliHrmLoadedCtx bug13Pl := by
  extract_loaded_ctx

theorem bug13_cliHrm_loaded_ok :
    bug13LoadedCtx ⊢ CliHrmLoadedCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus bug13_cliHrm_loaded_plus_ok

theorem bug13_cliHandshakeInit_loaded_ok :
    bug13LoadedCtx ⊢ CliHandshakeInitCodeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_cliTryDecrypt_loaded_ok :
    bug13LoadedCtx ⊢ CliTryDecryptCodeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug13_cliParse_loaded_ok :
    bug13LoadedCtxPlus ⊢ CliParseLoadedCtx bug13Pl := by
  have hprim : bug13LoadedCtxPlus ⊢ MutantCliParsePrimaryCtx bug13Pl := by extract_loaded_ctx
  have hsec : bug13LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off30Atom bug13Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantCliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug13_cliMisc_loaded_ok :
    bug13LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug13Pl ∗
      CodeAtomLoaded memsetAtom bug13Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug13Pl ∗
      MallocngExtCodeCtx bug13Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug13Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug13Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug13Pl := by
  extract_loaded_ctx

private theorem bug13_cliAll_loaded_ok :
    bug13LoadedCtxPlus ⊢ CliAllLoadedCtx bug13Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails (cliHrmLoadedCtx_to_mainCore bug13_cliHrm_loaded_plus_ok)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers bug13_cliHrm_loaded_plus_ok)
    (dup_entails bug13_cliParse_loaded_ok
    (dup_entails (by extract_loaded_ctx : bug13LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug13Pl)
    (dup_entails (by extract_loaded_ctx : bug13LoadedCtxPlus ⊢ CliStoresLoadedCtx bug13Pl)
    (dup_entails (by extract_loaded_ctx : bug13LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug13Pl)
      bug13_cliMisc_loaded_ok)))))

private theorem bug13_extra_loaded_ok :
    bug13LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug13Pl := by
  have hprim : bug13LoadedCtxPlus ⊢ MutantExtraPrimaryCtx bug13Pl := by extract_loaded_ctx
  have hsec : bug13LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug13Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` (`CryptoFullLoadedCtx`) from `bug13LoadedCtx`. -/
theorem bug13_nonProtocol_loaded_ok :
    bug13LoadedCtx ⊢
      CliNonProtocolLoaded bug13Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug13LoadedCtx_eq]
  refine Entails.trans bug13LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug13_core_loaded_ok
    (dup_entails bug13_panicHook_loaded_ok
      (dup_entails bug13_cryptoFull_loaded_ok
        (dup_entails bug13_protocolExtRo_loaded_ok
          (dup_entails bug13_spqrFull_loaded_ok
            (dup_entails bug13_spqrExtRo_loaded_ok
              (dup_entails bug13_wire_loaded_ok
                (dup_entails bug13_cliAll_loaded_ok
                  bug13_extra_loaded_ok)))))))

theorem bug13_protocolSession_ok : bug13LoadedCtx ⊢ ProtocolSessionCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_pqxdhCanon_ok : bug13LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_edwardsTorsionFree_ok : bug13LoadedCtx ⊢ EdwardsTorsionFreeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_cliStoresDirPut_ok : bug13LoadedCtx ⊢ CliStoresDirPutCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_protocolRatchetPqxdh_ok : bug13LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_setSessionState_ok : bug13LoadedCtx ⊢ ProtocolSetSessionStateCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_sessionSerialize_ok : bug13LoadedCtx ⊢ ProtocolSessionSerializeCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_findRecvChain_ok : bug13LoadedCtx ⊢ ProtocolFindRecvChainCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug13LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug13Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug13_ratchetPanicLoc_ok :
    bug13LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus
    (by dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
        extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` (using `ProtocolCodecsCoreNoTryFromCtx`, omitting
mutated `SignalMessage::try_from`) from `bug13LoadedCtx` (`0-sorry`). -/
theorem bug13_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug13Pl bug13LoadedCtx :=
  { core := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)
    crypto := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)
    codecsCore := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)
    session := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)
    allocDrop := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)
    ratchetCore := bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)
    fmtPrimary := bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx) }

theorem bug13_verifyMac_loaded_ok : bug13LoadedCtx ⊢ CodeAtomLoaded verifyMacAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_computeMac_loaded_ok : bug13LoadedCtx ⊢ CodeAtomLoaded computeMacAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug13_serializeAddrs_loaded_ok :
    bug13LoadedCtx ⊢ CodeAtomLoaded serializeAddressesAtom bug13Pl :=
  bug13LoadedCtx_eq ▸ Entails.trans bug13LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of the mutated `SignalMessage::try_from` code atom (`0-sorry`). -/
theorem bug13_mutantTryFrom_loaded_ok :
    bug13LoadedCtx ⊢ CodeAtomLoaded bug13SignalMessageTryFromAtom bug13Pl := by
  rw [bug13LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the `Bug13` `proto::wire::SignalMessage::encode` code atom (`0-sorry`). -/
theorem bug13_mutantSmEncode_loaded_ok :
    bug13LoadedCtx ⊢ CodeAtomLoaded bug13ProtoSignalMessageEncodeAtom bug13Pl := by
  rw [bug13LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of the `Bug13` `cst8_offa8` (8-byte `1#64`) rodata atom (`0-sorry`). -/
theorem bug13_cst8_offa8_loaded_ok :
    bug13LoadedCtx ⊢ RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.cst8_offa8Atom bug13Pl := by
  rw [bug13LoadedCtx_eq]
  exact roData_of_merged LibsignalBinary.Generated.Cli.cst8_off10Atom

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug13WritableInit` (`0-sorry`). -/
theorem bug13_writable_ok :
    bug13WritableInit ⊢ LibsignalCliStaticWritable bug13Pl := by
  rw [bug13WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.Bug13.Carve
