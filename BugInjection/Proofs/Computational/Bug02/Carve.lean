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
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantCarveBase
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug02` (`Bug02.Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-unack-prekey-omitted`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliasing:
- the 5 standard `Runtime → RustStd` code atoms (`runtimeStdAliasCanonId`), and
- the 7 recompiled `libsignal_cli_handshake → MutantAtoms` atoms (3 code + 4 `.rodata`),
  transferring the 2 unchanged code atoms (`map_or_else`, `kem::Public::serialize`) via
  `codeAtom_xfer` and the 4 `.rodata` atoms (`cst8_off48`, `lanon_..._64`, `str1_1_off3d5`,
  `str1_1_off43e`) via `roData_of_merged`.

Note that the two `SessionState::set_unacknowledged_{pre_key_message,kyber_pre_key_id}` functions
are dead-code stripped from `Bug02`'s binary; every other `CliNonProtocolLoaded`, `ProtocolCoreSubCtxs`
(via `ProtocolSessionCoreCtx`), and `Bug02`-specific atom is projected directly from
`bug02LoadedCtx` (`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Bug02.Carve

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
  ProtocolRatchetPqxdhCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx
  ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
  protocolRatchetPqxdhCtx_to_core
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
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeDataCtxPart1
  cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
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

abbrev bug02InitiateAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom

set_option linter.style.nameCheck false in
elab_static_carve bug02Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug02Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug02Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug02Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug02` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug02_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241a20#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug02Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug02LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug02LoadedCtx : SepPersistent bug02LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug02WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug02` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug02_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug02LoadedCtx ∗ bug02WritableInit) :=
  __static_carve_proof% bug02Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug02Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 `Runtime → RustStd` code atoms and the 7 recompiled
`libsignal_cli_handshake → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug02AliasCanonId (id : AtomId) : Option AtomId :=
  match runtimeStdAliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_cli_handshake" then
      if id.idx == LibsignalBinary.Generated.Cli.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom.id.idx then
        some bug02InitiateAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
      else if id.idx == LibsignalBinary.Generated.Cli.cst8_off48Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_64Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_64Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off3d5Atom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom.id
      else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off43eAtom.id.idx then
        some CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom.id
      else none
    else none

/-- Concrete `LinkPlacement` for `Bug02` `mutantCliElfBytes`. -/
@[expose] def bug02Pl : LinkPlacement :=
  rebindPl bug02AliasCanonId mutantCliBinPl

local elab "__rebind_bug02_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTreeWith ``bug02AliasCanonId ``bug02Pl body
  return prop

local elab "__rebind_bug02_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTreeWith ``bug02AliasCanonId ``bug02Pl body
  return eqPrf

private def bug02ReboundLoadedCtx : SepProp :=
  __rebind_bug02_prop% bug02LoadedCtx

private theorem bug02LoadedCtx_eq :
    bug02LoadedCtx = bug02ReboundLoadedCtx :=
  __rebind_bug02_eq% bug02LoadedCtx

private instance instSepPersistentBug02ReboundLoadedCtx :
    SepPersistent bug02ReboundLoadedCtx :=
  bug02LoadedCtx_eq ▸ instSepPersistentBug02LoadedCtx

private def bug02ReboundWritableInit : SepProp :=
  __rebind_bug02_prop% bug02WritableInit

private theorem bug02WritableInit_eq :
    bug02WritableInit = bug02ReboundWritableInit :=
  __rebind_bug02_eq% bug02WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug02Pl` (`0-sorry`). -/
theorem bug02FullPlacement :
    LibsignalCliFullPlacement bug02Pl 0x241a20#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug02` `mutantCliElfBytes` (`0-sorry`). -/
theorem bug02TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

private def bug02LoadedCtxPlus : SepProp :=
  bug02ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom bug02Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off48Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_64Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off3d5Atom bug02Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off43eAtom bug02Pl

private instance instSepPersistentBug02LoadedCtxPlus :
    SepPersistent bug02LoadedCtxPlus := by
  unfold bug02LoadedCtxPlus; infer_instance

set_option maxHeartbeats 6000000 in
private theorem roData_xfer_single_reloc {pl : LinkPlacement}
    {a1 a2 : AtomSep.ObjLink.ObjDataAtom} {r1 r2 : AtomSep.ObjLink.RelocSite}
    (haddr : pl.atomAddr a1.id = pl.atomAddr a2.id)
    (hsize : a1.size = a2.size) (halign : a1.align = a2.align) (hbytes : a1.bytes = a2.bytes)
    (hr1 : a1.relocs = [r1]) (hr2 : a2.relocs = [r2])
    (hoff : r1.offset = r2.offset) (hrk : r1.kind = r2.kind)
    (hres : pl.resolveTarget r1.target r1.addend = pl.resolveTarget r2.target r2.addend) :
    RODataAtomLoaded a1 pl ⊢ RODataAtomLoaded a2 pl := by
  have hreal : ∀ (base : BitVec 64) (fuel off : Nat) (aR sR : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes a1 pl base fuel off aR sR =
      AtomSep.ObjLink.dataAtomRealizesBytes a2 pl base fuel off aR sR := by
    intro base fuel; induction fuel with
    | zero => intro _ _ _; simp [AtomSep.ObjLink.dataAtomRealizesBytes, hsize]
    | succ fuel ih =>
      intro off aR sR
      simp only [AtomSep.ObjLink.dataAtomRealizesBytes, ← hsize]
      split
      · rfl
      · simp only [AtomSep.ObjLink.relocSiteAt, hr1, hr2, List.find?, ← hoff]
        cases he : (r1.offset == off)
        · simp only [ih]
        · simp only [hrk, hres]
          cases r2.kind <;> simp only [ih]
  unfold RODataAtomLoaded
  refine AtomSep.sepExists_elim fun slice => AtomSep.pure_sepConj_elim_left fun h => ?_
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ slice)
  refine AtomSep.pure_sepConj_intro_left ?_ (by rw [haddr]; exact Entails.rfl)
  unfold AtomSep.ObjLink.dataAtomRealizesSlice at h ⊢
  dsimp only at h ⊢
  rw [← haddr, ← hsize, ← halign, ← hbytes, ← hreal]
  exact h

private theorem bug02LoadedCtx_to_plus :
    bug02ReboundLoadedCtx ⊢ bug02LoadedCtxPlus := by
  unfold bug02LoadedCtxPlus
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
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_7session21process_prekey_bundleNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE00NCB2z_s_0EB3gAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off48Atom)
    (dup_entails
      (Entails.trans (by extract_loaded_ctx : _ ⊢ RODataAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_64Atom bug02Pl)
        (roData_xfer_single_reloc (by decide) rfl rfl rfl rfl rfl rfl rfl (by decide)))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off3d5Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off43eAtom))))))))))))

private theorem bug02_core_loaded_ok :
    bug02LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug02Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, MuslAllocDepsCtx, blockAppSigsCodeCtx, RuntimeLoadedCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug02_panicHook_loaded_ok :
    bug02LoadedCtxPlus ⊢ PanicHookLoadedCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_cryptoFull_loaded_ok :
    bug02LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_protocolExtRo_loaded_ok :
    bug02LoadedCtxPlus ⊢ ProtocolExtRoCtx bug02Pl :=
  protocolExtRoCtx_of_siblings bug02FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug02_spqrFull_loaded_ok :
    bug02LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_spqrExtRo_loaded_ok :
    bug02LoadedCtxPlus ⊢ SpqrExtRoCtx bug02Pl := by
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

private theorem bug02_wire_loaded_ok :
    bug02LoadedCtxPlus ⊢ WireLoadedCtx bug02Pl := by
  extract_loaded_ctx

private theorem bug02_cliHrm_loaded_plus_ok :
    bug02LoadedCtxPlus ⊢ CliHrmLoadedCtx bug02Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` from `bug02LoadedCtx` (`0-sorry`). -/
theorem bug02_cliHrm_loaded_ok :
    bug02LoadedCtx ⊢ CliHrmLoadedCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus bug02_cliHrm_loaded_plus_ok

/-- Spatial projection of `CliHandshakeDataCtxPart1` from `bug02LoadedCtx` (`0-sorry`). -/
theorem bug02_cliHandshakeData1_ok :
    bug02LoadedCtx ⊢ CliHandshakeDataCtxPart1 bug02Pl :=
  Entails.trans bug02_cliHrm_loaded_ok
    (by unfold CliHrmLoadedCtx LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeDataCtx; sep_cancel)

private theorem bug02_cliParse_loaded_ok :
    bug02LoadedCtxPlus ⊢ CliParseLoadedCtx bug02Pl := by
  have hprim : bug02LoadedCtxPlus ⊢ MutantCliParsePrimaryCtx bug02Pl := by extract_loaded_ctx
  have hsec : bug02LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off30Atom bug02Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantCliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug02_cliMisc_loaded_ok :
    bug02LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug02Pl ∗
      CodeAtomLoaded memsetAtom bug02Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug02Pl ∗
      MallocngExtCodeCtx bug02Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug02Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug02Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug02Pl := by
  extract_loaded_ctx

private theorem bug02_cliAll_loaded_ok :
    bug02LoadedCtxPlus ⊢ CliAllLoadedCtx bug02Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails (cliHrmLoadedCtx_to_mainCore bug02_cliHrm_loaded_plus_ok)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers bug02_cliHrm_loaded_plus_ok)
    (dup_entails bug02_cliParse_loaded_ok
    (dup_entails (by extract_loaded_ctx : bug02LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug02Pl)
    (dup_entails (by extract_loaded_ctx : bug02LoadedCtxPlus ⊢ CliStoresLoadedCtx bug02Pl)
    (dup_entails (by extract_loaded_ctx : bug02LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug02Pl)
      bug02_cliMisc_loaded_ok)))))

private theorem bug02_extra_loaded_ok :
    bug02LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug02Pl := by
  have hprim : bug02LoadedCtxPlus ⊢ MutantExtraPrimaryCtx bug02Pl := by extract_loaded_ctx
  have hsec : bug02LoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom bug02Pl :=
    roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
  refine Entails.trans (dup_entails hprim hsec) ?_
  unfold MutantExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` from `bug02LoadedCtx` (`0-sorry`). -/
theorem bug02_nonProtocol_loaded_ok :
    bug02LoadedCtx ⊢
      CliNonProtocolLoaded bug02Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug02LoadedCtx_eq]
  refine Entails.trans bug02LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug02_core_loaded_ok
    (dup_entails bug02_panicHook_loaded_ok
      (dup_entails bug02_cryptoFull_loaded_ok
        (dup_entails bug02_protocolExtRo_loaded_ok
          (dup_entails bug02_spqrFull_loaded_ok
            (dup_entails bug02_spqrExtRo_loaded_ok
              (dup_entails bug02_wire_loaded_ok
                (dup_entails bug02_cliAll_loaded_ok
                  bug02_extra_loaded_ok)))))))

theorem bug02_protocolCodecs_ok : bug02LoadedCtx ⊢ ProtocolCodecsCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_protocolCodecsCore_ok : bug02LoadedCtx ⊢ ProtocolCodecsCoreCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_pqxdhCanon_ok : bug02LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_edwardsTorsionFree_ok : bug02LoadedCtx ⊢ EdwardsTorsionFreeCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_cliStoresDirPut_ok : bug02LoadedCtx ⊢ CliStoresDirPutCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_protocolRatchetPqxdh_ok : bug02LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_setSessionState_ok : bug02LoadedCtx ⊢ ProtocolSetSessionStateCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_sessionSerialize_ok : bug02LoadedCtx ⊢ ProtocolSessionSerializeCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)

theorem bug02_findRecvChain_ok : bug02LoadedCtx ⊢ ProtocolFindRecvChainCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus
    (Entails.trans (by extract_loaded_ctx : bug02LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug02Pl)
      protocolFindRecvChainCleanCtx_to_findRecvChain)

theorem bug02_ratchetPanicLoc_ok :
    bug02LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug02Pl :=
  bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus
    (by dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
        extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreSubCtxs` (using `ProtocolSessionCoreCtx`, omitting the
two linker-stripped `set_unacknowledged_*` atoms) from `bug02LoadedCtx` (`0-sorry`). -/
theorem bug02_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug02Pl bug02LoadedCtx :=
  { core := bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)
    crypto := bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)
    codecsCore := bug02_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)
    allocDrop := bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)
    ratchetCore := bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx)
    fmtPrimary := bug02LoadedCtx_eq ▸ Entails.trans bug02LoadedCtx_to_plus (by extract_loaded_ctx) }

/-- Spatial projection of the mutated `libsignal_cli_handshake::initiate` code atom (`0-sorry`). -/
theorem bug02_mutantInitiate_loaded_ok :
    bug02LoadedCtx ⊢ CodeAtomLoaded bug02InitiateAtom bug02Pl := by
  rw [bug02LoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug02WritableInit` (`0-sorry`). -/
theorem bug02_writable_ok :
    bug02WritableInit ⊢ LibsignalCliStaticWritable bug02Pl := by
  rw [bug02WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.Bug02.Carve
