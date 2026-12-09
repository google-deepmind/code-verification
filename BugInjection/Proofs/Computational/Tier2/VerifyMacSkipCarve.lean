/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantAtoms
public import GeneratedLean.BugInjectionMutantPlacement
public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs
public import LibsignalBinary.Proofs.Cli.KeygenPlacement
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Concrete `Synthetic/Bug05` Mutant ELF Static Carving & Context Projections (`VerifyMacSkipCarve`)

Carves the `StaticAtomEntry` slices of `CryptoVerification.BugInjection.mutantCliElfBytes`
(`synthetic-verify-mac-skip`, `mutantCliBinPl`, `entryAddr = 0x241ac0#64`, `phdrAddr = 0x200040#64`,
`tdataVaddr = mutantCliBinTlsVaddr`, `phnum = 9`, `tlsIdx = mutantCliBinTlsIdx`) and discharges:
- `mutantCliBinFullPlacement : LibsignalCliFullPlacement mutantPl 0x241ac0#64`
- `mutantCliBinTlsLayout : MuslRustTlsPhdrLayout ...`
- `mutantCliBin_nonProtocol_loaded_ok : mutantCliBinLoadedCtx ⊢ CliNonProtocolLoaded ...`
- `mutantCliBin_protocolCoreSubCtxs_ok : ProtocolCoreSubCtxs mutantPl mutantCliBinLoadedCtx`
- `KeygenCryptoPrimaryCtx`, `ProtocolKeygenLoadedCtx`, `CliKeygenLoadedCtx`
- `CodeAtomLoaded` for unchanged `SignalMessage::{compute_mac, serialize_addresses}` (via
  `MutantStartup.codeAtomLoaded_transfer`) and for Bug05's patched
  `SignalMessage::verify_mac_with_addresses` (`MutantAtoms`)
- `mutantCliBin_writable_ok : mutantCliBinWritableInit ⊢ LibsignalCliStaticWritable mutantPl`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo codeAt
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
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom)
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
  ProtocolRatchetPqxdhCtx ProtocolSessionCtx protocolSessionCtx_to_core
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
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolFmtPrimaryRoCtx ProtocolPrimaryMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (ProtocolKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (KeygenCryptoPrimaryCtx)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement codeAtomLoaded_transfer
)

/-! ## 1. Static ELF64 Carving of `mutantCliElfBytes` -/

set_option linter.style.nameCheck false in
elab_static_carve mutantCliBinHdr from CryptoVerification.BugInjection.mutantCliElfBytes using mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __mutantCliBinHdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __mutantCliBinHdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __mutantCliBinHdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `mutantCliElfBytes` (`0-sorry`). -/
theorem mutantCliBin_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241ac0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  mutantCliBinHdr_parse_ok

/-- Balanced persistent `LoadedCtx` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def mutantCliBinLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

instance instSepPersistentMutantCliBinLoadedCtx : SepPersistent mutantCliBinLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

/-- Balanced writable `WritableInit` tree carved across all entries of `mutantCliElfBytes`. -/
@[expose] def mutantCliBinWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

/-- Binary-tree static segment carving theorem for `mutantCliElfBytes` (`0-sorry`). -/
theorem mutantCliBin_carve_static {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse CryptoVerification.BugInjection.mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (mutantCliBinLoadedCtx ∗ mutantCliBinWritableInit) :=
  __static_carve_proof% mutantCliBinHdr mutantCliBinCarveConfig
    CryptoVerification.BugInjection.mutantCliElfBytes mutantCliBinHdr_hdr_eq
    img inputs s0 (s0.mem) hparse hload

/-! ## 2. Placement Rebinding (`Runtime → RustStd` and `Protocol → MutantAtoms`) -/

/-- Alias map redirecting the 5 overlapping `Runtime → RustStd` code atoms plus the 19
1-to-1 `Protocol → MutantAtoms` atoms placed from the recompiled `libsignal_protocol` object.
Uses `*AtomId` constants and literal indices so kernel reduction never unfolds atom byte lists. -/
@[expose] def aliasMutantId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    match id.idx with
    | 22 => some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8AtomId
    | 8 => some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtomId
    | 9 => some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtomId
    | 50 => some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtomId
    | 44 => some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtomId
    | _ => none
  else if id.unit == "libsignal_protocol" then
    match id.idx with
    | 34 => some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsaH01afIOROt_18libsignal_protocolAtomId
    | 170 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtomId
    | 221 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
    | 222 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId
    | 223 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtomId
    | 224 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId
    | 372 => some CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
    | 435 => some CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
    | 721 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId
    | 781 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_326AtomId
    | 782 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_327AtomId
    | 783 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_328AtomId
    | 814 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_363AtomId
    | 815 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_364AtomId
    | 817 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId
    | 818 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_368AtomId
    | 819 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_369AtomId
    | 950 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_559AtomId
    | 1033 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_649AtomId
    | 1143 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off90AtomId
    | 1227 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off3c0AtomId
    | 1228 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off3d0AtomId
    | 1320 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off962AtomId
    | 1321 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off98cAtomId
    | _ => none
  else none

/-- Predicate identifying the single unplaced clean `SignalMessage::new` atom ID (unused in
`keygen`/`init`/`recv`, bound to its symbol address for `ProtocolPlacementCore.sym_42`). -/
@[expose] def isSignalMsgNewId (id : AtomId) : Bool :=
  id.unit == "libsignal_protocol" && id.idx == 224

/-- Rebinds the aliased `Runtime` and `Protocol` atom IDs in `pl` to their canonical placed
addresses while keeping `symAddr`, `undefWeak`, `gotSlot`, `veneerAt`, and all other `atomAddr`s
identical. -/
@[expose] def rebindMutantPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match aliasMutantId id with
      | some canon => pl.atomAddr canon
      | none =>
        if isSignalMsgNewId id then
          pl.symAddr "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3new"
        else pl.atomAddr id }

/-- Concrete `LinkPlacement` for `mutantCliElfBytes` with `Runtime` and `Protocol` aliases
unified. -/
@[expose] def mutantPl : LinkPlacement :=
  rebindMutantPl mutantCliBinPl

private def isUnaliasedId (id : AtomId) : Bool :=
  (aliasMutantId id).isNone && !isSignalMsgNewId id

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => isUnaliasedId id
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindMutantPl_atomAddr_of_unaliased (pl : LinkPlacement) (id : AtomId)
    (h : isUnaliasedId id = true) :
    (rebindMutantPl pl).atomAddr id = pl.atomAddr id := by
  unfold isUnaliasedId at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hnone, hnew⟩
  unfold rebindMutantPl
  cases hc : aliasMutantId id with
  | none => simp [hc, hnew]
  | some _ => simp [hc] at hnone

private theorem rebindMutantPl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindMutantPl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindMutantPl_atomAddr_of_unaliased pl id h]

private theorem rebindMutantPl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef) (a : Int)
    (h : noAliasedTarget t = true) :
    (rebindMutantPl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindMutantPl_targetBase_of_noAlias pl t h]

private theorem rebindMutantPl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindMutantPl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindMutantPl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindMutantPl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindMutantPl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindMutantPl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindMutantPl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindMutantPl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindMutantPl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindMutantPl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindMutantPl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindMutantPl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindMutantPl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindMutantPl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindMutantPl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindMutantPl pl)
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
              exact singleRelocRealizesWord_rebindMutantPl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindMutantPl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindMutantPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindMutantPl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindMutantPl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindMutantPl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindMutantPl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindMutantPl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : isUnaliasedId atom.id = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindMutantPl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindMutantPl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself,
      codeAtomRealizesWords_rebindMutantPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindMutantPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : isUnaliasedId atom.id = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindMutantPl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindMutantPl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself,
      dataAtomRealizesBytes_rebindMutantPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindMutantPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : isUnaliasedId atom.id = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindMutantPl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindMutantPl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself,
      dataAtomRealizesBytes_rebindMutantPl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindMutantPl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : isUnaliasedId atom.id = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindMutantPl pl) := by
  unfold BssDataAtomInit
  simp only [rebindMutantPl_atomAddr_of_unaliased pl atom.id hself]

private theorem gotSlotFrozen_rebindMutantPl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindMutantPl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindMutantPl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``mutantPl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindMutantPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindMutantPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindMutantPl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindMutantPl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindMutantPl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_mut_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_mut_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def mutLoadedCtx : SepProp :=
  __rebind_mut_prop% mutantCliBinLoadedCtx

private theorem mutantCliBinLoadedCtx_eq :
    mutantCliBinLoadedCtx = mutLoadedCtx :=
  __rebind_mut_eq% mutantCliBinLoadedCtx

private instance instSepPersistentMutLoadedCtx : SepPersistent mutLoadedCtx :=
  mutantCliBinLoadedCtx_eq ▸ instSepPersistentMutantCliBinLoadedCtx

private def mutWritableInit : SepProp :=
  __rebind_mut_prop% mutantCliBinWritableInit

private theorem mutantCliBinWritableInit_eq :
    mutantCliBinWritableInit = mutWritableInit :=
  __rebind_mut_eq% mutantCliBinWritableInit

/-! ## 3. Placement & TLS Layout Certificates (`0-sorry`) -/

set_option maxHeartbeats 2000000 in
/-- Concrete `LibsignalCliFullPlacement` proof for `mutantPl` (`0-sorry`). -/
theorem mutantCliBinFullPlacement :
    LibsignalCliFullPlacement mutantPl 0x241ac0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MutantCliStartupPlacement` proof for `mutantPl` (`0-sorry`). -/
theorem mutantCliBinStartupPlacement :
    MutantCliStartupPlacement mutantPl 0x241ac0#64 :=
  { startup := mutantCliBinFullPlacement.startup
    mallocng := mutantCliBinFullPlacement.mallocng
    cliAll := mutantCliBinFullPlacement.cliAll
    entry_eq := mutantCliBinFullPlacement.entry_eq
    entry_ge_mmap_min := mutantCliBinFullPlacement.entry_ge_mmap_min
    reg_frame_zero := mutantCliBinFullPlacement.reg_frame_zero
    cxa_fin_zero := mutantCliBinFullPlacement.cxa_fin_zero
    dereg_frame_zero := mutantCliBinFullPlacement.dereg_frame_zero
    init_arr0 := mutantCliBinFullPlacement.init_arr0
    init_arr1 := mutantCliBinFullPlacement.init_arr1
    init_arr2 := mutantCliBinFullPlacement.init_arr2
    fini_arr0 := mutantCliBinFullPlacement.fini_arr0
    sym_errno := mutantCliBinFullPlacement.extra.sym_errno
    sym_getauxval := mutantCliBinFullPlacement.extra.sym_getauxval
    ven_getauxval_errno := mutantCliBinFullPlacement.extra.ven_getauxval_errno
    sym_memset := mutantCliBinFullPlacement.extra.sym_memset }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `mutantCliBinPhdrBytes` and
`mutantCliBinPtTlsInitBytes` (`0-sorry`). -/
theorem mutantCliBinTlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

/-! ## 4. Merged-Atom Transfers & Subsystem Loaded Projections (`0-sorry`) -/

private theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem codeAtom_of_transfer (src : CodeAtom) {dst : CodeAtom}
    (hsrc : mutLoadedCtx ⊢ CodeAtomLoaded src mutantPl := by extract_loaded_ctx)
    (hmatch : BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
      dst src mutantPl mutantPl = true := by decide) :
    mutLoadedCtx ⊢ CodeAtomLoaded dst mutantPl :=
  Entails.trans hsrc (codeAtomLoaded_transfer hmatch)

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
    (hprim : ctx ⊢ RODataAtomLoaded primary mutantPl := by extract_loaded_ctx)
    (haddr : mutantPl.atomAddr secondary.id = mutantPl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (mutantPl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary mutantPl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary mutantPl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr mutantPl (mutantPl.atomAddr primary.id)
      hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary mutantPl s = true⌝ ∗
      ptsTo (mutantPl.atomAddr secondary.id) .discarded s) slice)

private def mutLoadedCtxPlus : SepProp :=
  mutLoadedCtx ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom mutantPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom mutantPl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom mutantPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off3c0Atom mutantPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off3d0Atom mutantPl

private instance instSepPersistentMutLoadedCtxPlus : SepPersistent mutLoadedCtxPlus := by
  unfold mutLoadedCtxPlus
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem mutLoadedCtx_to_plus :
    mutLoadedCtx ⊢ mutLoadedCtxPlus := by
  unfold mutLoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (codeAtom_of_transfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom)
    (dup_entails
      (roData_of_merged VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
    (dup_entails
      (codeAtom_of_transfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom)
    (dup_entails
      (codeAtom_of_transfer VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom)
    (dup_entails
      (codeAtom_of_transfer VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_transfer VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom)
    (dup_entails
      (codeAtom_of_transfer CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom)
    (dup_entails
      (codeAtom_of_transfer CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom)
    (dup_entails
      (codeAtom_of_transfer CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom)
    (dup_entails
      (codeAtom_of_transfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom)
    (dup_entails
      (codeAtom_of_transfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom)
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off3c0Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off3d0Atom)))))))))))))

private theorem mut_core_loaded_ok :
    mutLoadedCtxPlus ⊢
      LibsignalCliCoreLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
    CliLoadedCtx, CryptoLoadedCtx]
  extract_loaded_ctx

private theorem mut_panicHook_loaded_ok :
    mutLoadedCtxPlus ⊢ PanicHookLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_cryptoFull_loaded_ok :
    mutLoadedCtxPlus ⊢ CryptoFullLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_protocolExtRo_loaded_ok :
    mutLoadedCtxPlus ⊢ ProtocolExtRoCtx mutantPl :=
  protocolExtRoCtx_of_siblings mutantCliBinFullPlacement.protocolFull.ext
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

private theorem mut_spqrFull_loaded_ok :
    mutLoadedCtxPlus ⊢ SpqrFullLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_spqrExtRo_loaded_ok :
    mutLoadedCtxPlus ⊢ SpqrExtRoCtx mutantPl := by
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

private theorem mut_wire_loaded_ok :
    mutLoadedCtxPlus ⊢ WireLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_cliHrm_loaded_ok :
    mutLoadedCtxPlus ⊢ CliHrmLoadedCtx mutantPl := by
  extract_loaded_ctx

private def MutCliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem mut_cliParsePrimary_loaded_ok :
    mutLoadedCtxPlus ⊢ MutCliParsePrimaryCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_cliParse_loaded_ok :
    mutLoadedCtxPlus ⊢ CliParseLoadedCtx mutantPl := by
  refine Entails.trans (dup_entails mut_cliParsePrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold MutCliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem mut_cliStoresDrop_loaded_ok :
    mutLoadedCtxPlus ⊢ CliStoresDropLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_cliStores_loaded_ok :
    mutLoadedCtxPlus ⊢ CliStoresLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_cliSpqrSend_loaded_ok :
    mutLoadedCtxPlus ⊢ CliSpqrSendLoadedCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_cliMisc_loaded_ok :
    mutLoadedCtxPlus ⊢
      MuslAllocDepsCtx mutantPl ∗
      CodeAtomLoaded memsetAtom mutantPl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom mutantPl ∗
      MallocngExtCodeCtx mutantPl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom mutantPl ∗
      CodeAtomLoaded init_cpu_featuresAtom mutantPl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom mutantPl := by
  extract_loaded_ctx

private theorem mut_cliAll_loaded_ok :
    mutLoadedCtxPlus ⊢ CliAllLoadedCtx mutantPl := by
  unfold CliAllLoadedCtx
  exact dup_entails (cliHrmLoadedCtx_to_mainCore mut_cliHrm_loaded_ok)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers mut_cliHrm_loaded_ok)
    (dup_entails mut_cliParse_loaded_ok
    (dup_entails mut_cliStoresDrop_loaded_ok
    (dup_entails mut_cliStores_loaded_ok
    (dup_entails mut_cliSpqrSend_loaded_ok
      mut_cliMisc_loaded_ok)))))

private def MutCliExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem mut_extraPrimary_loaded_ok :
    mutLoadedCtxPlus ⊢ MutCliExtraPrimaryCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_extra_loaded_ok :
    mutLoadedCtxPlus ⊢ LibsignalCliExtraLoaded mutantPl := by
  refine Entails.trans (dup_entails mut_extraPrimary_loaded_ok
    (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
      (secondary := LibsignalBinary.Generated.Protocol.str1_1_off4dAtom))) ?_
  unfold MutCliExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Spatial projection of `CliNonProtocolLoaded` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_nonProtocol_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CliNonProtocolLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  unfold CliNonProtocolLoaded
  exact dup_entails mut_core_loaded_ok
    (dup_entails mut_panicHook_loaded_ok
      (dup_entails mut_cryptoFull_loaded_ok
        (dup_entails mut_protocolExtRo_loaded_ok
          (dup_entails mut_spqrFull_loaded_ok
            (dup_entails mut_spqrExtRo_loaded_ok
              (dup_entails mut_wire_loaded_ok
                (dup_entails mut_cliAll_loaded_ok
                  mut_extra_loaded_ok)))))))

private theorem mut_proto_core_ok : mutLoadedCtxPlus ⊢ ProtocolCoreCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_crypto_ok : mutLoadedCtxPlus ⊢ ProtocolCryptoCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_codecsCore_ok : mutLoadedCtxPlus ⊢ ProtocolCodecsCoreCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_session_ok : mutLoadedCtxPlus ⊢ ProtocolSessionCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_allocDrop_ok : mutLoadedCtxPlus ⊢ ProtocolAllocDropCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_ratchetPqxdh_ok : mutLoadedCtxPlus ⊢ ProtocolRatchetPqxdhCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_setSessionState_ok : mutLoadedCtxPlus ⊢ ProtocolSetSessionStateCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_sessionSerialize_ok : mutLoadedCtxPlus ⊢ ProtocolSessionSerializeCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_findRecvChain_ok : mutLoadedCtxPlus ⊢ ProtocolFindRecvChainCtx mutantPl :=
  Entails.trans (by extract_loaded_ctx : mutLoadedCtxPlus ⊢ ProtocolFindRecvChainCleanCtx mutantPl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem mut_ratchetPanicLoc_ok :
    mutLoadedCtxPlus ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx mutantPl := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx]
  extract_loaded_ctx

private theorem mut_proto_extra_ok : mutLoadedCtxPlus ⊢ ProtocolExtraCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_proto_fmtPrimary_ok : mutLoadedCtxPlus ⊢ ProtocolFmtPrimaryRoCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_pqxdhCanon_ok : mutLoadedCtxPlus ⊢ ProtocolPqxdhCanonCtx mutantPl := by
  extract_loaded_ctx

private theorem mut_edwardsTorsionFree_ok : mutLoadedCtxPlus ⊢ EdwardsTorsionFreeCtx mutantPl := by
  extract_loaded_ctx

/-- Spatial projection of `CliHrmLoadedCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_cliHrm_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliHrmLoadedCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_cliHrm_loaded_ok

/-- Spatial projection of `CliHandshakeInitCodeCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_cliHandshakeInit_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliHandshakeInitCodeCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) (by extract_loaded_ctx)

/-- Spatial projection of `CliTryDecryptCodeCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_cliTryDecrypt_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliTryDecryptCodeCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_protocolCodecsCore_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolCodecsCoreCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_proto_codecsCore_ok

/-- Spatial projection of `ProtocolSessionCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_protocolSession_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolSessionCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_proto_session_ok

/-- Spatial projection of `ProtocolPqxdhCanonCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_pqxdhCanon_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolPqxdhCanonCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_pqxdhCanon_ok

/-- Spatial projection of `EdwardsTorsionFreeCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_edwardsTorsionFree_ok :
    mutantCliBinLoadedCtx ⊢ EdwardsTorsionFreeCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_edwardsTorsionFree_ok

/-- Spatial projection of `ProtocolRatchetPqxdhCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_protocolRatchetPqxdh_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolRatchetPqxdhCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_proto_ratchetPqxdh_ok

/-- Spatial projection of `ProtocolSetSessionStateCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_setSessionState_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolSetSessionStateCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_proto_setSessionState_ok

/-- Spatial projection of `ProtocolSessionSerializeCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_sessionSerialize_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolSessionSerializeCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_proto_sessionSerialize_ok

/-- Spatial projection of `ProtocolFindRecvChainCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_findRecvChain_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolFindRecvChainCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_proto_findRecvChain_ok

/-- Spatial projection of `ProtocolRatchetPanicLocRoCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_ratchetPanicLoc_ok :
    mutantCliBinLoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx mutantPl :=
  Entails.trans (mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus) mut_ratchetPanicLoc_ok

/-- Spatial projection of `ProtocolCoreSubCtxs` (all `Protocol` sub-contexts except the 4
`SignalMessage` atoms) from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_protocolCoreSubCtxs_ok :
    ProtocolCoreSubCtxs mutantPl mutantCliBinLoadedCtx := by
  have h : mutantCliBinLoadedCtx ⊢ mutLoadedCtxPlus :=
    mutantCliBinLoadedCtx_eq ▸ mutLoadedCtx_to_plus
  exact
    { core := Entails.trans h mut_proto_core_ok
      crypto := Entails.trans h mut_proto_crypto_ok
      codecsCore := mutantCliBin_protocolCodecsCore_ok.trans protocolCodecsCoreCtx_to_noTryFrom
      session := mutantCliBin_protocolSession_ok.trans protocolSessionCtx_to_core
      allocDrop := Entails.trans h mut_proto_allocDrop_ok
      ratchetCore := mutantCliBin_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_core
      extra := Entails.trans h mut_proto_extra_ok
      fmtPrimary := Entails.trans h mut_proto_fmtPrimary_ok }

/-- Spatial projection of `KeygenCryptoPrimaryCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_keygenCryptoPrimary_loaded_ok :
    mutantCliBinLoadedCtx ⊢ KeygenCryptoPrimaryCtx mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  dsimp only [KeygenCryptoPrimaryCtx]
  extract_loaded_ctx

/-- Spatial projection of `ProtocolKeygenLoadedCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_protocolKeygen_loaded_ok :
    mutantCliBinLoadedCtx ⊢ ProtocolKeygenLoadedCtx mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  dsimp only [ProtocolKeygenLoadedCtx]
  extract_loaded_ctx

/-- Spatial projection of `CliKeygenLoadedCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_cliKeygen_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliKeygenLoadedCtx mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  dsimp only [CliKeygenLoadedCtx]
  extract_loaded_ctx

/-- Spatial projection of unchanged `SignalMessage::compute_mac` (`ProtocolAtoms`) from
`mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_computeMac_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of unchanged `SignalMessage::serialize_addresses` (`ProtocolAtoms`) from
`mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_serializeAddresses_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of Bug05's patched `SignalMessage::verify_mac_with_addresses` (`MutantAtoms`)
from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_mutVerifyMac_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      CodeAtomLoaded CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  extract_loaded_ctx

/-- Spatial projection of `CliStoresDirPutCtx` from `mutantCliBinLoadedCtx` (`0-sorry`). -/
theorem mutantCliBin_cliStoresDirPut_ok :
    mutantCliBinLoadedCtx ⊢ CliStoresDirPutCtx mutantPl := by
  rw [mutantCliBinLoadedCtx_eq]
  refine Entails.trans mutLoadedCtx_to_plus ?_
  extract_loaded_ctx

/-- Spatial projection of `LibsignalCliStaticWritable` from `mutantCliBinWritableInit`
(`0-sorry`). -/
theorem mutantCliBin_writable_ok :
    mutantCliBinWritableInit ⊢ LibsignalCliStaticWritable mutantPl := by
  rw [mutantCliBinWritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve
