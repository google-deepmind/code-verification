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
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.SynOpk.Bug04Atoms
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Static ELF64 Carving & Placement Projection for `Synthetic/Bug04` (`SynOpk.Bug04Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes` (`synthetic-keep-opk`)
against `GeneratedLean.BugInjectionMutantPlacement`, aliases the 5 `Runtime → RustStd`
and 24 `libsignal_cli_handshake → MutantAtoms` atoms into `bug04Pl`, transfers the 3
byte-identical recompiled code atoms and 4 `.rodata` constants, and projects all static
loaded/writable contexts needed for `Bug04/DisproofComputational`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04Carve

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
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolPqxdhCanonCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx protocolSessionCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCleanCtx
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
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliHrmFmtHelpersCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueChainAtom handshakeDropGlueSpeJtAtom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (codeAtomLoaded_transfer)
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04Cst16Off20Atom bug04Cst16Off30Atom bug04DropPpiAtom bug04DropSpeAtom
  bug04DropSpeJtAtom bug04Lanon89Atom bug04MdpAtom bug04OuterAtom
)

abbrev bug04ChainCloneAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev cleanHsDropSsAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

set_option linter.style.nameCheck false in
elab_static_carve bug04Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug04Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug04Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug04Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Bug04` `mutantCliElfBytes`. -/
theorem bug04_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ab0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug04Hdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug04LoadedCtx : SepProp :=
  __static_carve_prop% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig

instance instSepPersistentBug04LoadedCtx : SepPersistent bug04LoadedCtx :=
  __static_carve_prop% 1 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def bug04WritableInit : SepProp :=
  __static_carve_prop% 2 CryptoVerification.BugInjection.mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `Bug04` `mutantCliElfBytes`. -/
theorem bug04_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug04LoadedCtx ∗ bug04WritableInit) :=
  __static_carve_proof% bug04Hdr CryptoVerification.BugInjection.mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes bug04Hdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

set_option maxHeartbeats 2000000 in
/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms and the 24
recompiled `libsignal_cli_handshake → MutantAtoms` atoms to their canonical `MutantPlacement` IDs. -/
@[expose] def bug04AliasCanonId (id : AtomId) : Option AtomId :=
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
    if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off60Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off70Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off80Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offc0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offc0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offd0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offd0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst16_offe0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_offe0Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off8Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off8Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off10Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off18Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off18Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off20Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off20Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off28Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off28Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off30Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off30Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off38Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off38Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off50Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off60Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off60Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.cst8_off68Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.str1_1_off226Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off226Atom.id
    else none
  else none

/-- Rebind the aliased `Runtime` and `libsignal_cli_handshake` atom IDs in `pl` to their
canonical mutant addresses while leaving `symAddr`, `undefWeak`, `gotSlot`, `veneerAt`, and all
other `atomAddr` entries identical. -/
@[expose] def rebindBug04Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug04AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Bug04` `mutantCliElfBytes`. -/
@[expose] def bug04Pl : LinkPlacement :=
  rebindBug04Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug04AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug04Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug04AliasCanonId id).isNone = true) :
    (rebindBug04Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug04Pl
  cases hc : bug04AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug04Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug04Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug04Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug04Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug04Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug04Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug04Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug04Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug04Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug04Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug04Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug04Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug04Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug04Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug04Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug04Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug04Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug04Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug04Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug04Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug04Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug04Pl pl)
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
              exact singleRelocRealizesWord_rebindBug04Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug04Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug04Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug04Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug04Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug04Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug04Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug04Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug04AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug04Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug04Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug04Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug04Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug04AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug04Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug04Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug04Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug04Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug04AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug04Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug04Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug04Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug04Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug04AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug04Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug04Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug04Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug04Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug04Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug04Pl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug04Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug04Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug04Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug04Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug04Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug04_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug04_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug04ReboundLoadedCtx : SepProp :=
  __rebind_bug04_prop% bug04LoadedCtx

private theorem bug04LoadedCtx_eq :
    bug04LoadedCtx = bug04ReboundLoadedCtx :=
  __rebind_bug04_eq% bug04LoadedCtx

private instance instSepPersistentBug04ReboundLoadedCtx :
    SepPersistent bug04ReboundLoadedCtx :=
  bug04LoadedCtx_eq ▸ instSepPersistentBug04LoadedCtx

private def bug04ReboundWritableInit : SepProp :=
  __rebind_bug04_prop% bug04WritableInit

private theorem bug04WritableInit_eq :
    bug04WritableInit = bug04ReboundWritableInit :=
  __rebind_bug04_eq% bug04WritableInit

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `bug04Pl`. -/
theorem bug04FullPlacement :
    LibsignalCliFullPlacement bug04Pl 0x241ab0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Bug04` `mutantCliElfBytes`. -/
theorem bug04TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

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
    (hprim : ctx ⊢ RODataAtomLoaded primary bug04Pl := by extract_loaded_ctx)
    (haddr : bug04Pl.atomAddr secondary.id = bug04Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug04Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug04Pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary bug04Pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr bug04Pl (bug04Pl.atomAddr primary.id)
      hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary bug04Pl s = true⌝ ∗
      ptsTo (bug04Pl.atomAddr secondary.id) .discarded s) slice)

private def bug04LoadedCtxPlus : SepProp :=
  bug04ReboundLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug04Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug04Pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom bug04Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom bug04Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40Atom bug04Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom bug04Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom bug04Pl

private instance instSepPersistentBug04LoadedCtxPlus :
    SepPersistent bug04LoadedCtxPlus := by
  unfold bug04LoadedCtxPlus; infer_instance

set_option maxHeartbeats 4000000 in
private theorem bug04LoadedCtx_to_plus :
    bug04ReboundLoadedCtx ⊢ bug04LoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug04ReboundLoadedCtx ⊢ CodeAtomLoaded primary bug04Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary bug04Pl bug04Pl = true) →
      bug04ReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug04Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold bug04LoadedCtxPlus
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom)))))))))))))

private theorem bug04_core_loaded_ok :
    bug04LoadedCtxPlus ⊢
      LibsignalCliCoreLoaded bug04Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem bug04_panicHook_loaded_ok :
    bug04LoadedCtxPlus ⊢ PanicHookLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cryptoFull_loaded_ok :
    bug04LoadedCtxPlus ⊢ CryptoFullLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolExtRo_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolExtRoCtx bug04Pl :=
  protocolExtRoCtx_of_siblings bug04FullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem bug04_spqrFull_loaded_ok :
    bug04LoadedCtxPlus ⊢ SpqrFullLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_spqrExtRo_loaded_ok :
    bug04LoadedCtxPlus ⊢ SpqrExtRoCtx bug04Pl := by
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

private theorem bug04_wire_loaded_ok :
    bug04LoadedCtxPlus ⊢ WireLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliMainCore_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliHrmFmtHelpers_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug04Pl := by
  extract_loaded_ctx

private def Bug04CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem bug04_cliParsePrimary_loaded_ok :
    bug04LoadedCtxPlus ⊢ Bug04CliParsePrimaryCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliParse_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliParseLoadedCtx bug04Pl := by
  refine Entails.trans (dup_entails bug04_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug04CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug04_cliStoresDrop_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliStores_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliStoresLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliSpqrSend_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliMisc_loaded_ok :
    bug04LoadedCtxPlus ⊢
      MuslAllocDepsCtx bug04Pl ∗
      CodeAtomLoaded memsetAtom bug04Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug04Pl ∗
      MallocngExtCodeCtx bug04Pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom bug04Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug04Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug04Pl := by
  extract_loaded_ctx

private theorem bug04_cliAll_loaded_ok :
    bug04LoadedCtxPlus ⊢ CliAllLoadedCtx bug04Pl := by
  unfold CliAllLoadedCtx
  exact dup_entails bug04_cliMainCore_loaded_ok
    (dup_entails bug04_cliHrmFmtHelpers_loaded_ok
    (dup_entails bug04_cliParse_loaded_ok
    (dup_entails bug04_cliStoresDrop_loaded_ok
    (dup_entails bug04_cliStores_loaded_ok
    (dup_entails bug04_cliSpqrSend_loaded_ok
      bug04_cliMisc_loaded_ok)))))

private def Bug04ExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

private theorem bug04_extraPrimary_loaded_ok :
    bug04LoadedCtxPlus ⊢ Bug04ExtraPrimaryCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_extra_loaded_ok :
    bug04LoadedCtxPlus ⊢ LibsignalCliExtraLoaded bug04Pl := by
  refine Entails.trans (dup_entails bug04_extraPrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
      (secondary := LibsignalBinary.Generated.Protocol.str1_1_off4dAtom))) ?_
  unfold Bug04ExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_nonProtocol_loaded_ok :
    bug04LoadedCtx ⊢
      CliNonProtocolLoaded bug04Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [bug04LoadedCtx_eq]
  refine Entails.trans bug04LoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails bug04_core_loaded_ok
    (dup_entails bug04_panicHook_loaded_ok
      (dup_entails bug04_cryptoFull_loaded_ok
        (dup_entails bug04_protocolExtRo_loaded_ok
          (dup_entails bug04_spqrFull_loaded_ok
            (dup_entails bug04_spqrExtRo_loaded_ok
              (dup_entails bug04_wire_loaded_ok
                (dup_entails bug04_cliAll_loaded_ok
                  bug04_extra_loaded_ok)))))))

private theorem bug04_protocolCore_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolCoreCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolCrypto_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolCryptoCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolCodecsCore_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolCodecsCoreCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolCodecs_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolCodecsCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolSession_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolSessionCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolAllocDrop_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolAllocDropCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolRatchetPqxdh_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolRatchetPqxdhCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_setSessionState_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolSetSessionStateCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_sessionSerialize_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolSessionSerializeCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_ratchetPanicLoc_loaded_ok :
    bug04LoadedCtxPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug04Pl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem bug04_findRecvChain_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug04Pl :=
  Entails.trans (by extract_loaded_ctx : bug04LoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx bug04Pl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem bug04_protocolExtra_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolExtraCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_protocolFmtPrimary_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_tryDecrypt_loaded_plus_ok :
    bug04LoadedCtxPlus ⊢ TryDecryptLoadedCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_pqxdhCanon_loaded_ok :
    bug04LoadedCtxPlus ⊢ ProtocolPqxdhCanonCtx bug04Pl := by
  extract_loaded_ctx

private theorem bug04_edwardsTorsionFree_loaded_ok :
    bug04LoadedCtxPlus ⊢ EdwardsTorsionFreeCtx bug04Pl := by
  extract_loaded_ctx

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_protocolCodecsCore_ok :
    bug04LoadedCtx ⊢ ProtocolCodecsCoreCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolCodecsCore_loaded_ok

/-- Spatial projection of `ProtocolSessionCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_protocolSession_ok :
    bug04LoadedCtx ⊢ ProtocolSessionCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolSession_loaded_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_pqxdhCanon_ok :
    bug04LoadedCtx ⊢ ProtocolPqxdhCanonCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_pqxdhCanon_loaded_ok

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_edwardsTorsionFree_ok :
    bug04LoadedCtx ⊢ EdwardsTorsionFreeCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_edwardsTorsionFree_loaded_ok

/-- Spatial projection of `CliStoresDirPutCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_cliStoresDirPut_ok :
    bug04LoadedCtx ⊢ CliStoresDirPutCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_protocolCodecs_ok :
    bug04LoadedCtx ⊢ ProtocolCodecsCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolCodecs_loaded_ok

/-- Spatial projection of `ProtocolRatchetPqxdhCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_protocolRatchetPqxdh_ok :
    bug04LoadedCtx ⊢ ProtocolRatchetPqxdhCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolRatchetPqxdh_loaded_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_setSessionState_ok :
    bug04LoadedCtx ⊢ ProtocolSetSessionStateCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_setSessionState_loaded_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_sessionSerialize_ok :
    bug04LoadedCtx ⊢ ProtocolSessionSerializeCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_sessionSerialize_loaded_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_findRecvChain_ok :
    bug04LoadedCtx ⊢ ProtocolFindRecvChainCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_findRecvChain_loaded_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_ratchetPanicLoc_ok :
    bug04LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_ratchetPanicLoc_loaded_ok

/-- Spatial projection of `ProtocolCoreSubCtxs` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs bug04Pl bug04LoadedCtx :=
  { core := bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolCore_loaded_ok
    crypto := bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolCrypto_loaded_ok
    codecsCore := bug04_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
    session := bug04_protocolSession_ok.trans protocolSessionCtx_to_core
    allocDrop := bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolAllocDrop_loaded_ok
    ratchetCore := bug04_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
    extra := bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolExtra_loaded_ok
    fmtPrimary := bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_protocolFmtPrimary_loaded_ok }

/-- Spatial projection of `TryDecryptLoadedCtx` from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_tryDecrypt_loaded_ok :
    bug04LoadedCtx ⊢ TryDecryptLoadedCtx bug04Pl :=
  bug04LoadedCtx_eq ▸ Entails.trans bug04LoadedCtx_to_plus bug04_tryDecrypt_loaded_plus_ok

/-- Spatial projection of mutated `decrypt_prekey` outer atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_outerAtom_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded bug04OuterAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `message_decrypt_prekey::{closure#0}` atom from
`bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_mdpAtom_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded bug04MdpAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `drop_glue<process_prekey_impl>` atom from
`bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_dropPpiAtom_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded bug04DropPpiAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `drop_glue<SignalProtocolError>` atom from
`bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_dropSpeAtom_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded bug04DropSpeAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of `drop_glue<SignalProtocolError>` jump-table `.rodata` atom from
`bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_dropSpeJtAtom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04DropSpeJtAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]
  exact roData_of_merged handshakeDropGlueSpeJtAtom

/-- Spatial projection of mutated `cst16+0x20` `.rodata` atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_cst16Off20Atom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04Cst16Off20Atom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `cst16+0x30` `.rodata` atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_cst16Off30Atom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04Cst16Off30Atom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `lanon.89` `.rodata` atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_lanon89Atom_loaded_ok :
    bug04LoadedCtx ⊢ RODataAtomLoaded bug04Lanon89Atom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of mutated `Chain::clone` atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_chainClone_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded bug04ChainCloneAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of clean `drop_glue<SessionStructure>` atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_dropSs_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded cleanHsDropSsAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of clean `drop_glue<Chain>` atom from `bug04LoadedCtx` (`0-sorry`). -/
theorem bug04_dropChain_loaded_ok :
    bug04LoadedCtx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom bug04Pl := by
  rw [bug04LoadedCtx_eq]; extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug04WritableInit` (`0-sorry`). -/
theorem bug04_writable_ok :
    bug04WritableInit ⊢ LibsignalCliStaticWritable bug04Pl := by
  rw [bug04WritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.SynOpk.Bug04Carve
