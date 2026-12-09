/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public meta import GeneratedLean.BugInjectionMutant -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantPlacement -- proof-setup: allow-public-import
public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Natural/Bug21` (`NatTail.Bug21Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes`
(`natural-21-receiver-chain-eviction-pop-newest`) against
`GeneratedLean.BugInjectionMutantPlacement`, aliases the overlapping `Runtime → RustStd` and
moved `libsignal_cli_{handshake,ratchet}` atoms to their canonical `MutantPlacement` IDs, and
projects:
- `bug21_parse_ok`, `bug21_carve_static`, `bug21TlsLayout`, `bug21FullPlacement`,
  `bug21TdPlacement`, `bug21_td_atom_eq`,
- `bug21_nonProtocol_loaded_ok` (`CliNonProtocolLoaded`),
- `bug21_protocolFull_loaded_ok` (`ProtocolFullLoadedCtx`),
- `bug21_td_ctx_ok` (`Bug21TryDecryptCtx`),
- `bug21_writable_ok` (`LibsignalCliStaticWritable`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug21Carve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom StaticElfConfig
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memcpyAtom memsetAtom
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
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliHrmFmtHelpersCtx CliRatchetDecryptLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.RatchetDefs (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (codeAtomLoaded_transfer)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms (bug21TryDecryptAtom)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1 (
  Bug21TryDecryptPlacement Bug21TryDecryptCtx
)

#guard CryptoVerification.BugInjection.mutant == "natural-21-receiver-chain-eviction-pop-newest"

set_option linter.style.nameCheck false in
elab_static_carve bug21Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug21Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug21Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug21Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug21` `mutantCliElfBytes`. -/
theorem bug21_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241aa0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug21Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug21LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug21LoadedCtx : SepPersistent bug21LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug21WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Natural/Bug21` `mutantCliElfBytes`. -/
theorem bug21_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug21LoadedCtx ∗ bug21WritableInit) :=
  __static_carve_proof% bug21Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug21Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and moved
`libsignal_cli_{handshake,ratchet}` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug21AliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    if id.idx == LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id.idx then
      some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
    else none
  else if id.unit == "libsignal_cli_handshake" then
    if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off89Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off2faAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom.id.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom.id.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id
    else none
  else if id.unit == "libsignal_cli_ratchet" then
    if id.idx == LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_35Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_44Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_94Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_97Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off70Atom.id.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off80Atom.id.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off24fAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off5a8Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom.id
    else none
  else none

/-- Rebind the aliased `Runtime` and `libsignal_cli_{handshake,ratchet}` atom IDs in `pl`. -/
@[expose] def rebindBug21Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug21AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Natural/Bug21` `mutantCliElfBytes`. -/
@[expose] def bug21Pl : LinkPlacement :=
  rebindBug21Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug21AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug21Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug21AliasCanonId id).isNone = true) :
    (rebindBug21Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug21Pl
  cases hc : bug21AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug21Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug21Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug21Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug21Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug21Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug21Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug21Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug21Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug21Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug21Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug21Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug21Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug21Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug21Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug21Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug21Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug21Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug21Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug21Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug21Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug21Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug21Pl pl)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindBug21Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug21Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug21Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug21Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug21Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug21Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug21Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug21Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug21AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug21Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug21Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug21Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug21Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug21AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug21Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug21Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug21Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug21Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug21AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug21Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug21Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug21Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug21Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug21AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug21Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug21Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug21Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug21Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug21Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug21Pl
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (a', ha) ← rebindSepTree a
    let (b', hb) ← rebindSepTree b
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a' b',
      Lean.mkAppN (Lean.mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug21Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug21Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug21Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug21Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug21Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug21_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug21_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug21ReboundLoadedCtx : SepProp :=
  __rebind_bug21_prop% bug21LoadedCtx

private theorem bug21LoadedCtx_eq :
    bug21LoadedCtx = bug21ReboundLoadedCtx :=
  __rebind_bug21_eq% bug21LoadedCtx

private instance instSepPersistentBug21ReboundLoadedCtx :
    SepPersistent bug21ReboundLoadedCtx :=
  bug21LoadedCtx_eq ▸ instSepPersistentBug21LoadedCtx

private def bug21ReboundWritableInit : SepProp :=
  __rebind_bug21_prop% bug21WritableInit

private theorem bug21WritableInit_eq :
    bug21WritableInit = bug21ReboundWritableInit :=
  __rebind_bug21_eq% bug21WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug21Pl`. -/
theorem bug21FullPlacement :
    LibsignalCliFullPlacement bug21Pl 0x241aa0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Natural/Bug21` `mutantCliElfBytes`. -/
theorem bug21TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

/-- Concrete `Bug21TryDecryptPlacement` proof for `bug21Pl`. -/
theorem bug21TdPlacement : Bug21TryDecryptPlacement bug21Pl where
  hrm := bug21FullPlacement.cliAll.hrm
  drop_chain_eq := by decide
  fmt_write_vt_eq := by decide

/-- Placement equality binding `tryDecryptWithStateAtom` to `bug21TryDecryptAtom`. -/
theorem bug21_td_atom_eq :
    bug21Pl.atomAddr tryDecryptWithStateAtom.id = bug21Pl.atomAddr bug21TryDecryptAtom.id := by
  decide

private theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

private theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx]
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary bug21Pl := by extract_loaded_ctx)
    (haddr : bug21Pl.atomAddr secondary.id = bug21Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug21Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug21Pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary bug21Pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr bug21Pl (bug21Pl.atomAddr primary.id)
      hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary bug21Pl s = true⌝ ∗
      ptsTo (bug21Pl.atomAddr secondary.id) .discarded s) slice)

private def bug21LoadedCtxPlus : SepProp :=
  bug21ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug21Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug21Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off89Atom bug21Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.str1_1_off2faAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug21Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom bug21Pl

private instance instSepPersistentBug21LoadedCtxPlus :
    SepPersistent bug21LoadedCtxPlus := by
  unfold bug21LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug21LoadedCtx_to_plus :
    bug21ReboundLoadedCtx ⊢ bug21LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug21ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug21Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary bug21Pl bug21Pl = true) →
      bug21ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug21Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold bug21LoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off54Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off2c5Atom)
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom _
        (by extract_loaded_ctx) (by decide))
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom _
        (by extract_loaded_ctx) (by decide))))))))))))))

private theorem bug21_core_loaded_ok :
    bug21LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug21Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug21_panicHook_loaded_ok :
    bug21LoadedCtxPlus ⊢ PanicHookLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cryptoFull_loaded_ok :
    bug21LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_protocolExtRo_loaded_ok :
    bug21LoadedCtxPlus ⊢ ProtocolExtRoCtx bug21Pl :=
  protocolExtRoCtx_of_siblings bug21FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug21_spqrFull_loaded_ok :
    bug21LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_spqrExtRo_loaded_ok :
    bug21LoadedCtxPlus ⊢ SpqrExtRoCtx bug21Pl := by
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

private theorem bug21_wire_loaded_ok :
    bug21LoadedCtxPlus ⊢ WireLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliMainCore_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliHrmFmtHelpers_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug21Pl := by
  extract_loaded_ctx

private def Bug21CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom pl

private theorem bug21_cliParsePrimary_loaded_ok :
    bug21LoadedCtxPlus ⊢ Bug21CliParsePrimaryCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliParse_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliParseLoadedCtx bug21Pl := by
  refine Entails.trans (dup_entails bug21_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug21CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug21_cliStoresDrop_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliStores_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliStoresLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliSpqrSend_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliMisc_loaded_ok :
    bug21LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug21Pl ∗
      CodeAtomLoaded memsetAtom bug21Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug21Pl ∗
      MallocngExtCodeCtx bug21Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug21Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug21Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug21Pl := by
  extract_loaded_ctx

private theorem bug21_cliAll_loaded_ok :
    bug21LoadedCtxPlus ⊢ CliAllLoadedCtx bug21Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug21_cliMainCore_loaded_ok
    (dup_entails bug21_cliHrmFmtHelpers_loaded_ok
    (dup_entails bug21_cliParse_loaded_ok
    (dup_entails bug21_cliStoresDrop_loaded_ok
    (dup_entails bug21_cliStores_loaded_ok
    (dup_entails bug21_cliSpqrSend_loaded_ok
      bug21_cliMisc_loaded_ok)))))

private theorem bug21_extra_loaded_ok :
    bug21LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug21Pl := by
  extract_loaded_ctx

/-- Spatial projection of `CliNonProtocolLoaded` from `bug21LoadedCtx`. -/
theorem bug21_nonProtocol_loaded_ok :
    bug21LoadedCtx ⊢
      CliNonProtocolLoaded bug21Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug21LoadedCtx_eq]
  refine Entails.trans bug21LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug21_core_loaded_ok
    (dup_entails bug21_panicHook_loaded_ok
      (dup_entails bug21_cryptoFull_loaded_ok
        (dup_entails bug21_protocolExtRo_loaded_ok
          (dup_entails bug21_spqrFull_loaded_ok
            (dup_entails bug21_spqrExtRo_loaded_ok
              (dup_entails bug21_wire_loaded_ok
                (dup_entails bug21_cliAll_loaded_ok
                  bug21_extra_loaded_ok)))))))

private theorem bug21_protocolFull_loaded_plus_ok :
    bug21LoadedCtxPlus ⊢ ProtocolFullLoadedCtx bug21Pl := by
  extract_loaded_ctx

/-- Spatial projection of clean `ProtocolFullLoadedCtx` from `bug21LoadedCtx`. -/
theorem bug21_protocolFull_loaded_ok :
    bug21LoadedCtx ⊢ ProtocolFullLoadedCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus bug21_protocolFull_loaded_plus_ok

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug21LoadedCtx`. -/
theorem bug21_edwardsTorsionFree_ok :
    bug21LoadedCtx ⊢ EdwardsTorsionFreeCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliStoresDirPutCtx` from `bug21LoadedCtx`. -/
theorem bug21_cliStoresDirPut_ok :
    bug21LoadedCtx ⊢ CliStoresDirPutCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug21_ratchetPanicLoc_loaded_plus_ok :
    bug21LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug21Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `bug21LoadedCtx`. -/
theorem bug21_ratchetPanicLoc_loaded_ok :
    bug21LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus bug21_ratchetPanicLoc_loaded_plus_ok

private theorem bug21_td_ctx_plus_ok :
    bug21LoadedCtxPlus ⊢ Bug21TryDecryptCtx bug21Pl := by
  dsimp only [Bug21TryDecryptCtx, CliRatchetDecryptLoadedCtx, CliMainCoreLoadedCtx]
  extract_loaded_ctx

/-- Spatial projection of `Bug21TryDecryptCtx` from `bug21LoadedCtx`. -/
theorem bug21_td_ctx_ok :
    bug21LoadedCtx ⊢ Bug21TryDecryptCtx bug21Pl :=
  bug21LoadedCtx_eq ▸ Entails.trans bug21LoadedCtx_to_plus bug21_td_ctx_plus_ok

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug21WritableInit`. -/
theorem bug21_writable_ok :
    bug21WritableInit ⊢ LibsignalCliStaticWritable bug21Pl := by
  rw [bug21WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.NatTail.Bug21Carve
