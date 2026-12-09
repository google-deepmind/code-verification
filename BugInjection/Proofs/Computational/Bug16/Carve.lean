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
public import BugInjection.Proofs.Computational.Bug16.StoreSession
public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug16` (`Bug16.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-exit1-eager-session-commit`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliasing:
- the 5 standard `Runtime → RustStd` code atoms (`runtimeStdAliasCanonId`),
- the unchanged `libsignal_cli` atoms placed under `MutantAtoms` (`midx == cidx`),
- the 8 moved `libsignal_cli_handshake` / `libsignal_cli_ratchet` atoms needed by `CliAllLoadedCtx`
  and `LibsignalCliExtraLoaded`.

Discharges `bug16_parse_ok`, `bug16_carve_static`, `bug16TlsLayout`, `bug16FullPlacement`,
`bug16_nonProtocol_loaded_ok`, `bug16_edwardsTorsionFree_ok`, `bug16_protocolFull_loaded_ok`,
`bug16_ratchetPanicLoc_ok`, `bug16_mutant_atoms_ok`, and `bug16_writable_ok`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.Carve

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
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullLoadedCtx ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicLocRoCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliHrmFmtHelpersCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs protocolCoreSubCtxs_of_full)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantCarveBase (
  MutantCliParsePrimaryCtx MutantExtraPrimaryCtx codeAtom_xfer dup_entails
  rebindPl rebindSepTreeWith roData_of_merged roData_xfer_relocs runtimeStdAliasCanonId
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  bug16DirPutStringAtom bug16StoreSessionPollAtom
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (
  bug16MdpClosureAtom bug16DecryptPrekeyAtom
  b16Cst16Off20Atom b16Cst16Off30Atom b16Lanon89Atom b16Cst16Off40Atom b16Lanon20Atom
)

set_option linter.style.nameCheck false in
elab_static_carve bug16Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug16Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug16Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug16Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug16` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug16_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ad0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug16Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug16LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug16LoadedCtx : SepPersistent bug16LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug16WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug16` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug16_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug16LoadedCtx ∗ bug16WritableInit) :=
  __static_carve_proof% bug16Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug16Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

/-- Alias map redirecting `Runtime → RustStd`, moved `libsignal_cli` atoms (`midx == cidx`), and
moved `libsignal_cli_handshake` / `libsignal_cli_ratchet` atoms to their `MutantAtoms` IDs. -/
@[expose] def bug16AliasCanonId (id : AtomId) : Option AtomId :=
  match runtimeStdAliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_cli" then
      if id.idx == 48 || id.idx == 49 || id.idx == 81 || id.idx == 136 || id.idx == 137 then none
      else some ⟨"libsignal_cli_cebd37ce25ee01b2_libsignal_cli_13ed03f358ba13f3_cgu_0_rcgu", id.idx⟩
    else if id.unit == "libsignal_cli_handshake" then
      let u := "libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu"
      match id.idx with
      | 3 | 4 | 21 | 33 | 34 | 138 | 140 | 143 | 146 | 147 | 155 => some ⟨u, id.idx⟩
      | 170 | 171 | 180 => some ⟨u, id.idx - 1⟩
      | _ => none
    else if id.unit == "libsignal_cli_ratchet" then
      let u := "libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu"
      match id.idx with
      | 41 | 57 | 248 | 250 | 253 | 255 | 257 => some ⟨u, id.idx⟩
      | 271 => some ⟨u, 269⟩
      | 291 | 305 => some ⟨u, id.idx - 3⟩
      | _ => none
    else none

/-- Concrete `LinkPlacement` for `Bug16` `mutantCliElfBytes`. -/
@[expose] def bug16Pl : LinkPlacement :=
  rebindPl bug16AliasCanonId mutantCliBinPl

local elab "__rebind_bug16_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTreeWith ``bug16AliasCanonId ``bug16Pl body
  return prop

local elab "__rebind_bug16_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTreeWith ``bug16AliasCanonId ``bug16Pl body
  return eqPrf

private def bug16ReboundLoadedCtx : SepProp :=
  __rebind_bug16_prop% bug16LoadedCtx

private theorem bug16LoadedCtx_eq :
    bug16LoadedCtx = bug16ReboundLoadedCtx :=
  __rebind_bug16_eq% bug16LoadedCtx

private instance instSepPersistentBug16ReboundLoadedCtx :
    SepPersistent bug16ReboundLoadedCtx :=
  bug16LoadedCtx_eq ▸ instSepPersistentBug16LoadedCtx

private def bug16ReboundWritableInit : SepProp :=
  __rebind_bug16_prop% bug16WritableInit

private theorem bug16WritableInit_eq :
    bug16WritableInit = bug16ReboundWritableInit :=
  __rebind_bug16_eq% bug16WritableInit

set_option maxHeartbeats 4000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug16Pl` (`0-sorry`). -/
theorem bug16FullPlacement :
    LibsignalCliFullPlacement bug16Pl 0x241ad0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug16` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug16TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

/-! ## 1. Transferred Clean `Cli` & `Runtime` Atoms -/

private def bug16XferChunk0 : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off40Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off50Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off60Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off70Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off80Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off90Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_offa0Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_13Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_17Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_29Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_32Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_34Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_35Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_36Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_37Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_38Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_50Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_54Atom bug16Pl

private instance instSepPersistentBug16XferChunk0 : SepPersistent bug16XferChunk0 := by
  unfold bug16XferChunk0; infer_instance

set_option maxHeartbeats 2000000 in
private theorem bug16_xfer_chunk0_ok : bug16ReboundLoadedCtx ⊢ bug16XferChunk0 := by
  unfold bug16XferChunk0
  exact dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off0Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off50Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off70Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off90Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_offa0Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst4_offcAtom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_13Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_17Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_29Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_32Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_34Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_35Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_36Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_37Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_38Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_46Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_47Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_48Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_49Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_50Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_51Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_53Atom)
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_54Atom)))))))))))))))))))))))))))

private def bug16XferChunk1 : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_61Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_62Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_80Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_81Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_82Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_83Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_84Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_85Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_86Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_87Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_89Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_91Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_92Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_94Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_97Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.mainAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl

private instance instSepPersistentBug16XferChunk1 : SepPersistent bug16XferChunk1 := by
  unfold bug16XferChunk1; infer_instance

set_option maxHeartbeats 2000000 in
private theorem bug16_xfer_chunk1_ok : bug16ReboundLoadedCtx ⊢ bug16XferChunk1 := by
  unfold bug16XferChunk1
  exact dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_61Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_62Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_64Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_65Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_67Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_80Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_81Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_82Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_83Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_84Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_85Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_86Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_87Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_89Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_91Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_92Atom)
    (dup_entails
    (roData_xfer_relocs CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_94Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_97Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom)
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_cebd37ce25ee01b2_libsignal_cli_13ed03f358ba13f3_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom)
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.mainAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores12SessionFilesEBEAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores13IdentityFilesEBEAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCs1I412x8Eqqt_13libsignal_cli6stores6StoresEBEAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol3kem7KeyPairECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))))))))))))))))))))))))))))

private def bug16XferChunk2 : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom bug16Pl

private instance instSepPersistentBug16XferChunk2 : SepPersistent bug16XferChunk2 := by
  unfold bug16XferChunk2; infer_instance

set_option maxHeartbeats 2000000 in
private theorem bug16_xfer_chunk2_ok : bug16ReboundLoadedCtx ⊢ bug16XferChunk2 := by
  unfold bug16XferChunk2
  exact dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol13SignalMessageECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey12PreKeyRecordECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli3runAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom _ (by extract_loaded_ctx))))))))))))))))))))))))))))

private def bug16XferChunk3 : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off2faAtom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off89Atom bug16Pl

private instance instSepPersistentBug16XferChunk3 : SepPersistent bug16XferChunk3 := by
  unfold bug16XferChunk3; infer_instance

set_option maxHeartbeats 2000000 in
private theorem bug16_xfer_chunk3_ok : bug16ReboundLoadedCtx ⊢ bug16XferChunk3 := by
  unfold bug16XferChunk3
  exact dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom _ (by extract_loaded_ctx))
    (dup_entails
    (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom _ (by extract_loaded_ctx))
    (dup_entails
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off2faAtom)
    (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off89Atom)))))))))))))))))))))))))


private def bug16RuntimeXfer : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug16Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug16Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom bug16Pl

private instance instSepPersistentBug16RuntimeXfer : SepPersistent bug16RuntimeXfer := by
  unfold bug16RuntimeXfer; infer_instance

set_option maxHeartbeats 2000000 in
private theorem bug16_runtime_xfer_ok : bug16ReboundLoadedCtx ⊢ bug16RuntimeXfer := by
  unfold bug16RuntimeXfer
  exact dup_entails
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
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom))))))

private def bug16LoadedCtxPlus : SepProp :=
  bug16ReboundLoadedCtx ∗
  bug16RuntimeXfer ∗
  bug16XferChunk0 ∗
  bug16XferChunk1 ∗
  bug16XferChunk2 ∗
  bug16XferChunk3

private instance instSepPersistentBug16LoadedCtxPlus : SepPersistent bug16LoadedCtxPlus := by
  unfold bug16LoadedCtxPlus; infer_instance

private theorem bug16LoadedCtx_to_plus :
    bug16ReboundLoadedCtx ⊢ bug16LoadedCtxPlus := by
  unfold bug16LoadedCtxPlus
  exact dup_entails Entails.rfl (dup_entails bug16_runtime_xfer_ok (dup_entails bug16_xfer_chunk0_ok (dup_entails bug16_xfer_chunk1_ok (dup_entails bug16_xfer_chunk2_ok (bug16_xfer_chunk3_ok)))))

/-! ## 2. Clean Subsystem & Mutant Atom Projections -/

private theorem bug16_core_loaded_ok :
    bug16LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug16Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3,
    LibsignalCliCoreLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx, RuntimeLoadedCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug16_panicHook_loaded_ok :
    bug16LoadedCtxPlus ⊢ PanicHookLoadedCtx bug16Pl := by
  dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx

private theorem bug16_cryptoFull_loaded_ok :
    bug16LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug16Pl := by
  dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx

private theorem bug16_protocolExtRo_loaded_ok :
    bug16LoadedCtxPlus ⊢ ProtocolExtRoCtx bug16Pl :=
  protocolExtRoCtx_of_siblings bug16FullPlacement.protocolFull.ext
    (by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
    (by dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug16_spqrFull_loaded_ok :
    bug16LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug16Pl := by
  dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx

private theorem bug16_spqrExtRo_loaded_ok :
    bug16LoadedCtxPlus ⊢ SpqrExtRoCtx bug16Pl := by
  unfold SpqrExtRoCtx
  have h1 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst32_off0Atom bug16Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.cst32_off0Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h2 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst32_off40Atom bug16Pl :=
    roData_of_merged LibsignalBinary.Generated.Protocol.cst32_off100Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h3 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_offb0Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h4 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off100Atom bug16Pl :=
    roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off170Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h5 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst8_off0Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h6 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst8_off48Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h7 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off0Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h8 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off10Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h9 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off20Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h10 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off30Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h11 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off40Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h12 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off50Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h13 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off60Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  have h14 : bug16LoadedCtxPlus ⊢ RODataAtomLoaded LibsignalBinary.Generated.Spqr.cst16_off70Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  exact dup_entails h1 (dup_entails h2 (dup_entails h3 (dup_entails h4 (dup_entails h5
    (dup_entails h6 (dup_entails h7 (dup_entails h8 (dup_entails h9 (dup_entails h10
    (dup_entails h11 (dup_entails h12 (dup_entails h13 h14))))))))))))

private theorem bug16_wire_loaded_ok :
    bug16LoadedCtxPlus ⊢ WireLoadedCtx bug16Pl := by
  dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx

private theorem bug16_cliParse_loaded_ok :
    bug16LoadedCtxPlus ⊢ CliParseLoadedCtx bug16Pl := by
  have hprim : bug16LoadedCtxPlus ⊢ MutantCliParsePrimaryCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  have hsec : bug16LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off30Atom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantCliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug16_cliMisc_loaded_ok :
    bug16LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug16Pl ∗
      CodeAtomLoaded memsetAtom bug16Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug16Pl ∗
      MallocngExtCodeCtx bug16Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug16Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug16Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug16Pl := by
  dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx

private theorem bug16_cliAll_loaded_ok :
    bug16LoadedCtxPlus ⊢ CliAllLoadedCtx bug16Pl := by
  unfold CliAllLoadedCtx
  have hmc : bug16LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  have hfmt : bug16LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  have hdrop : bug16LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  have hst : bug16LoadedCtxPlus ⊢ CliStoresLoadedCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  have hspqr : bug16LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  exact dup_entails hmc
    (dup_entails hfmt
    (dup_entails bug16_cliParse_loaded_ok
    (dup_entails hdrop
    (dup_entails hst
    (dup_entails hspqr bug16_cliMisc_loaded_ok)))))

private theorem bug16_extra_loaded_ok :
    bug16LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug16Pl := by
  have hprim : bug16LoadedCtxPlus ⊢ MutantExtraPrimaryCtx bug16Pl := by
    dsimp only [bug16LoadedCtxPlus, bug16RuntimeXfer, bug16XferChunk0, bug16XferChunk1, bug16XferChunk2, bug16XferChunk3]
    extract_loaded_ctx
  have hsec : bug16LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug16Pl :=
    roData_of_merged CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_str1_1_off0Atom
      (hprim := by dsimp only [bug16LoadedCtxPlus]; extract_loaded_ctx)
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` from `bug16LoadedCtx` (`0-sorry`). -/
theorem bug16_nonProtocol_loaded_ok :
    bug16LoadedCtx ⊢
      CliNonProtocolLoaded bug16Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug16LoadedCtx_eq]
  refine Entails.trans bug16LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug16_core_loaded_ok
    (dup_entails bug16_panicHook_loaded_ok
      (dup_entails bug16_cryptoFull_loaded_ok
        (dup_entails bug16_protocolExtRo_loaded_ok
          (dup_entails bug16_spqrFull_loaded_ok
            (dup_entails bug16_spqrExtRo_loaded_ok
              (dup_entails bug16_wire_loaded_ok
                (dup_entails bug16_cliAll_loaded_ok
                  bug16_extra_loaded_ok)))))))

theorem bug16_edwardsTorsionFree_ok : bug16LoadedCtx ⊢ EdwardsTorsionFreeCtx bug16Pl :=
  bug16LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug16_protocolFull_loaded_ok : bug16LoadedCtx ⊢ ProtocolFullLoadedCtx bug16Pl :=
  bug16LoadedCtx_eq ▸ by extract_loaded_ctx

theorem bug16_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs bug16Pl bug16LoadedCtx :=
  protocolCoreSubCtxs_of_full bug16_protocolFull_loaded_ok

theorem bug16_ratchetPanicLoc_ok : bug16LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx bug16Pl :=
  bug16LoadedCtx_eq ▸ by dsimp only [ProtocolRatchetPanicLocRoCtx]; extract_loaded_ctx

/-- Mutant `Bug16` code and `.rodata` atoms needed by `StoreSession` and `Bug16MdpDeps` (`0-sorry`). -/
theorem bug16_mutant_atoms_ok :
    bug16LoadedCtx ⊢
      CodeAtomLoaded bug16DirPutStringAtom bug16Pl ∗
      CodeAtomLoaded bug16StoreSessionPollAtom bug16Pl ∗
      CodeAtomLoaded bug16MdpClosureAtom bug16Pl ∗
      CodeAtomLoaded bug16DecryptPrekeyAtom bug16Pl ∗
      RODataAtomLoaded b16Cst16Off20Atom bug16Pl ∗
      RODataAtomLoaded b16Cst16Off30Atom bug16Pl ∗
      RODataAtomLoaded b16Lanon89Atom bug16Pl ∗
      RODataAtomLoaded b16Cst16Off40Atom bug16Pl ∗
      RODataAtomLoaded b16Lanon20Atom bug16Pl ∗
      CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom bug16Pl ∗
      CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug16Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl ∗
      RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug16Pl := by
  rw [bug16LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug16WritableInit` (`0-sorry`). -/
theorem bug16_writable_ok :
    bug16WritableInit ⊢ LibsignalCliStaticWritable bug16Pl := by
  rw [bug16WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.Bug16.Carve
