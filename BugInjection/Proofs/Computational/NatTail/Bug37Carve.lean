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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.NatTail.RxToRoTrap
public import BugInjection.Proofs.Computational.NatTail.AnyBannerAbort
public import BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk
import GeneratedLean.RuntimeAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.CliAtoms
import GeneratedLean.WireAtoms
import GeneratedLean.PanicHookAtoms
import GeneratedLean.SpqrAtoms

/-!
# RO-Masked Static ELF64 Carving & Placement Projection for `Natural/Bug37` (`NatTail.Bug37Carve`)

Carves `CryptoVerification.BugInjection.mutantCliElfBytes`
(`natural-37-consume-message-key-unsigned-jump-underflow`) on the `Perm.rx → Perm.ro` masked
image `maskElfRo 0x29f000 0x2d7000 img` across the 6 unmasked static ranges (`2,438` entries,
omitting the 21 `libcrux_ml_kem`/`libcrux_sha3` entries overlapping `[0x29f000, 0x2d7000)`),
aliases the 5 `Runtime → RustStd` code atoms plus the 30 moved `libsignal_cli_ratchet` /
`libsignal_cli_handshake` / `libsignal_protocol` atoms to their canonical `MutantAtoms` IDs,
proves `bug37_rx_region_covers` and `bug37_thunk_bytes` (for the 3 `SampleNTT` thunks at
`0x2d95ac`..`0x2d95e0`), and projects every non-`Crypto` context needed by
`BugInjection/Mutants/Natural/Bug37/DisproofComputational.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37Carve

open Arm64
open Arm64.Process (
  ElfImage ProcessInputs STACK_BASE_MIN
  listGetByte listReadU16LE listReadU32LE listReadU64LE
  insertRegionSorted parseProgramHeader parseProgramHeaders
)
open AtomSep (
  SepProp SepPersistent Entails memPool pers_dup sepConj_mono ptsTo
  sepConj_elim_left sepConj_elim_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_sepConj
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
  phdrMapsFileSlice phdrMapsFileSlice_ro_strict_sound phdrMapsFileSlice_rx_sound
  phdrMapsFileSlice_rw_sound checkPhdrBssDataAtom checkPhdrBssDataAtom_sound
)
open AtomSep.Process (
  SliceTree AllSlicesMatch checkSliceTree checkSliceTree_sound
  staticRangeDom memPool_split_staticRange staticRangeDom_zero_eq
)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memcpyAtom memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinHdrBytes mutantCliBinPhdrBytes
  mutantCliBinPtTlsInitBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookPlacement PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WirePlacement WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttPlacement CryptoWritableInit)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx ProtocolAllocDropCtx
  ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPlacement2 ProtocolFmtAndErrRoCtx ProtocolPrimaryMergedRoCtx
  protocolAddressFmtAtom deviceIdFmtAtom nonZeroU8FmtAtom coreStringFmtAtom
  invalidSessionErrorFmtAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRatchetCoreCtx ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
  roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliHrmFmtHelpersCtx CliRatchetDecryptLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionSym storeSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym isTrustedIdentitySym getIdentitySym getSignedPreKeySym
  getPreKeySym removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement PanicHookExtraCtx
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement
  MuslRustWritableInit LibsignalCliRustStdWritable LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.NatTail.RxToRoTrap (
  MemRxToRo rangeMask maskElfRo
  memPool_staticRange_eq_ro memPool_staticRange_eq_rx memPool_staticRange_eq_rw
)
open BugInjection.Proofs.Computational.NatTail.AnyBannerAbort (AnyBannerCoreLoaded)
open BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk (Bug37ConsumeMkCtx)

#guard CryptoVerification.BugInjection.mutant == "natural-37-consume-message-key-unsigned-jump-underflow"

/-! ## 1. ELF64 Header Verification, RX-Region Coverage, and `SampleNTT` Thunk Bytes -/

set_option linter.style.nameCheck false in
elab_static_carve bug37Hdr from CryptoVerification.BugInjection.mutantCliElfBytes using
  CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __bug37Hdr_slice_tree_0_ok :
    checkSliceTree CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) =
      true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __bug37Hdr_slice_tree_0_match :
    AllSlicesMatch CryptoVerification.BugInjection.mutantCliElfBytes
      (__static_carve_slice_tree% 0 CryptoVerification.BugInjection.mutantCliBinCarveConfig) :=
  checkSliceTree_sound __bug37Hdr_slice_tree_0_ok

/-- Parsed ELF64 header and segment invariants for `Natural/Bug37` `mutantCliElfBytes`. -/
theorem bug37_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse mutantCliElfBytes = Except.ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x241af0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 9 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  bug37Hdr_parse_ok

private theorem listReadU16LE_drop (bs : List (BitVec 8)) (off : Nat) :
    listReadU16LE bs off = listReadU16LE (bs.drop off) 0 := by
  simp [listReadU16LE]

private theorem listReadU32LE_drop (bs : List (BitVec 8)) (off : Nat) :
    listReadU32LE bs off = listReadU32LE (bs.drop off) 0 := by
  simp [listReadU32LE, listReadU16LE, List.drop_drop]

private theorem listReadU64LE_drop (bs : List (BitVec 8)) (off : Nat) :
    listReadU64LE bs off = listReadU64LE (bs.drop off) 0 := by
  simp [listReadU64LE, listReadU32LE, listReadU16LE,
    List.drop_drop, Nat.add_comm, Nat.add_left_comm]

private theorem listReadU16LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 2 ≤ k) :
    listReadU16LE (xs.take k) 0 = listReadU16LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp [listReadU16LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [listReadU16LE]

private theorem listReadU32LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 4 ≤ k) :
    listReadU32LE (xs.take k) 0 = listReadU32LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [listReadU32LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    simp [listReadU32LE]

private theorem listReadU64LE_take_zero (xs : List (BitVec 8)) {k : Nat} (hk : 8 ≤ k) :
    listReadU64LE (xs.take k) 0 = listReadU64LE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [listReadU64LE]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
    simp [listReadU64LE]

private theorem listReadU16LE_take_eq {bs : List (BitVec 8)} {n off : Nat}
    (h : off + 2 ≤ n) :
    listReadU16LE (bs.take n) off = listReadU16LE bs off := by
  rw [listReadU16LE_drop, List.drop_take, listReadU16LE_take_zero (bs.drop off) (by omega),
    ← listReadU16LE_drop]

private theorem listReadU32LE_drop_take_eq {bs : List (BitVec 8)} {n d off : Nat}
    (h : d + off + 4 ≤ n) :
    listReadU32LE ((bs.take n).drop d) off = listReadU32LE (bs.drop d) off := by
  rw [listReadU32LE_drop, List.drop_drop, List.drop_take]
  rw [listReadU32LE_take_zero (bs.drop (d + off)) (k := n - (d + off)) (by omega)]
  rw [← List.drop_drop, ← listReadU32LE_drop]

private theorem listReadU64LE_take_eq {bs : List (BitVec 8)} {n off : Nat}
    (h : off + 8 ≤ n) :
    listReadU64LE (bs.take n) off = listReadU64LE bs off := by
  rw [listReadU64LE_drop, List.drop_take, listReadU64LE_take_zero (bs.drop off) (by omega),
    ← listReadU64LE_drop]

private theorem listReadU64LE_drop_take_eq {bs : List (BitVec 8)} {n d off : Nat}
    (h : d + off + 8 ≤ n) :
    listReadU64LE ((bs.take n).drop d) off = listReadU64LE (bs.drop d) off := by
  rw [listReadU64LE_drop, List.drop_drop, List.drop_take]
  rw [listReadU64LE_take_zero (bs.drop (d + off)) (k := n - (d + off)) (by omega)]
  rw [← List.drop_drop, ← listReadU64LE_drop]

private theorem mem_insertRegionSorted_self (r : Arm64.Snapshot.Region)
    (rs : List Arm64.Snapshot.Region) :
    r ∈ insertRegionSorted r rs := by
  induction rs with
  | nil => simp [insertRegionSorted]
  | cons x xs ih =>
    unfold insertRegionSorted
    split
    · simp
    · exact List.mem_cons_of_mem x ih

private theorem mem_insertRegionSorted_of_mem {r x : Arm64.Snapshot.Region}
    {rs : List Arm64.Snapshot.Region} (h : r ∈ rs) :
    r ∈ insertRegionSorted x rs := by
  induction rs with
  | nil => cases h
  | cons a xs ih =>
    unfold insertRegionSorted
    split
    · exact List.mem_cons_of_mem x h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

private theorem except_ite_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {x : α}
    (h : (if c then Except.error e else k) = Except.ok x) :
    k = Except.ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact h

private theorem except_do_guard_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {jp : Unit → Except String α} {x : α}
    (h : (if c then Except.error e >>= jp else jp ()) = Except.ok x) :
    jp () = Except.ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact h

private theorem except_bind_ok {α β : Type} {m : Except String α} {k : α → Except String β} {y : β}
    (h : (m >>= k) = Except.ok y) :
    ∃ x, m = Except.ok x ∧ k x = Except.ok y := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem except_ite_pure_ok {α : Type} {c : Prop} [Decidable c] {v : α}
    {k : Except String α} {x : α}
    (h : (if c then Pure.pure v else k) = Except.ok x) :
    x = v ∨ k = Except.ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; injection h with h'; exact Or.inl h'.symm
  · rw [ite_eq_right hc] at h; exact Or.inr h

private theorem parseProgramHeader_mono {bytes : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat} {ph : List (BitVec 8)}
    {regs regs' : List Arm64.Snapshot.Region} {phdr phdr' : BitVec 64} {mx mx' : Nat}
    (h : parseProgramHeader bytes fileSize ph ePhoff ePhBytes regs phdr mx =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ regs, r ∈ regs' := by
  unfold parseProgramHeader at h
  rcases except_ite_pure_ok h with h' | h
  · cases h'; exact fun _ hr => hr
  replace h := except_ite_err_ok h
  replace h := except_ite_err_ok h
  rcases except_ite_pure_ok h with h' | h
  · cases h'; exact fun _ hr => hr
  by_cases hgs : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [ite_eq_left hgs] at h
    replace h := except_ite_err_ok h
    injection h with h'; cases h'; exact fun _ hr => hr
  · rw [ite_eq_right hgs] at h
    rcases except_ite_pure_ok h with h' | h
    · cases h'; exact fun _ hr => hr
    by_cases h1 : (listReadU32LE ph 0 == 1) = true
    · rw [ite_eq_left h1] at h
      rcases except_ite_pure_ok h with h' | h
      · cases h'; exact fun _ hr => hr
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      replace h := except_do_guard_ok h
      injection h with h'; cases h'
      exact fun _ hr => mem_insertRegionSorted_of_mem hr
    · rw [ite_eq_right h1] at h; cases h

private theorem parseProgramHeaders_mono {bytes : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat} :
    ∀ {n : Nat} {phTable : List (BitVec 8)}
      {regs regs' : List Arm64.Snapshot.Region} {phdr phdr' : BitVec 64} {mx mx' : Nat},
      parseProgramHeaders bytes fileSize ePhoff ePhBytes n phTable regs phdr mx =
        .ok (regs', phdr', mx') →
      ∀ r ∈ regs, r ∈ regs'
  | 0, _, _, _, _, _, _, _, h => by
    unfold parseProgramHeaders at h; injection h with h'; cases h'; exact fun _ hr => hr
  | n + 1, phTable, regs, regs', phdr, phdr', mx, mx', h => by
    unfold parseProgramHeaders at h
    dsimp only [Bind.bind, Except.bind] at h
    cases h1 : parseProgramHeader bytes fileSize phTable ePhoff ePhBytes regs phdr mx with
    | error e => rw [h1] at h; cases h
    | ok res =>
      rcases res with ⟨regs1, phdr1, mx1⟩
      rw [h1] at h
      exact fun r hr => parseProgramHeaders_mono h r (parseProgramHeader_mono h1 r hr)

private theorem parse_extract_ph {bs : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse bs = Except.ok img)
    (hphoff : listReadU64LE bs 32 = 64)
    (hphnum : listReadU16LE bs 56 = 9) :
    ∃ (regs : List Arm64.Snapshot.Region) (phdr : BitVec 64) (mx : Nat),
      parseProgramHeaders bs bs.length 64 (9 * 56) 9 (bs.drop 64) [] 0#64 0 =
        .ok (regs, phdr, mx) ∧
      img.segments = regs := by
  unfold ElfImage.parse at hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  replace hparse := except_do_guard_ok hparse
  obtain ⟨⟨regs, phdr, mx⟩, hph, hparse⟩ := except_bind_ok hparse
  obtain ⟨syms, _, hparse⟩ := except_bind_ok hparse
  replace hparse := except_do_guard_ok hparse
  injection hparse with himg; subst himg
  rw [hphoff, hphnum] at hph
  exact ⟨regs, phdr, mx, hph, rfl⟩

private theorem rx_region_covers_of_ph {bs : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse bs = Except.ok img)
    (hphoff : listReadU64LE bs 32 = 64)
    (hphnum : listReadU16LE bs 56 = 9)
    (ht2 : listReadU32LE (bs.drop 176) 0 = 1)
    (hf2 : listReadU32LE (bs.drop 176) 4 = 5)
    (ho2 : listReadU64LE (bs.drop 176) 8 = 0x31af0)
    (hv2 : listReadU64LE (bs.drop 176) 16 = 0x241af0)
    (hfs2 : listReadU64LE (bs.drop 176) 32 = 0xf0668)
    (hms2 : listReadU64LE (bs.drop 176) 40 = 0xf0668) :
    ∃ r ∈ img.segments, r.perm = Perm.rx ∧
      r.start.toNat < 0x29f000 ∧ 0x29f000 < 0x2d7000 ∧
      0x2d7000 < r.start.toNat + r.bytes.length := by
  obtain ⟨regs, phdr, mx, hph, hseg_eq⟩ := parse_extract_ph hparse hphoff hphnum
  unfold parseProgramHeaders at hph; dsimp only [Bind.bind, Except.bind] at hph
  cases h0 : parseProgramHeader bs bs.length (bs.drop 64) 64 (9 * 56) [] 0#64 0 with
  | error e => rw [h0] at hph; cases hph
  | ok r0 =>
    rcases r0 with ⟨regs0, phdr0, mx0⟩; rw [h0] at hph
    unfold parseProgramHeaders at hph; dsimp only [Bind.bind, Except.bind] at hph
    cases h1 : parseProgramHeader bs bs.length ((bs.drop 64).drop 56) 64 (9 * 56)
        regs0 phdr0 mx0 with
    | error e => rw [h1] at hph; cases hph
    | ok r1 =>
      rcases r1 with ⟨regs1, phdr1, mx1⟩; rw [h1] at hph
      unfold parseProgramHeaders at hph; dsimp only [Bind.bind, Except.bind] at hph
      rw [List.drop_drop, List.drop_drop] at hph
      have hd2 : ((64 : Nat) + 56 + 56) = 176 := rfl
      rw [hd2] at hph
      cases h2 : parseProgramHeader bs bs.length (bs.drop 176) 64 (9 * 56)
          regs1 phdr1 mx1 with
      | error e => rw [h2] at hph; cases hph
      | ok r2 =>
        rcases r2 with ⟨regs2, phdr2, mx2⟩; rw [h2] at hph
        unfold parseProgramHeader at h2
        dsimp only [Pure.pure, Except.pure] at h2
        rw [ht2, hf2, ho2, hv2, hfs2, hms2] at h2
        have hlen_ok : ¬ (0x31af0 + 0xf0668 > bs.length) := by
          intro hgt
          have hcond : (0x31af0 + 0xf0668 > bs.length) := hgt
          simp only [show ((1 : Nat) == 0) = false from rfl,
            show ((1 : Nat) == 2) = false from rfl,
            show ((1 : Nat) == 3) = false from rfl,
            show ((1 : Nat) == 6) = false from rfl,
            show ((1 : Nat) == 0x6474e551) = false from rfl,
            show ((1 : Nat) == 4 || (1 : Nat) == 7 || (1 : Nat) == 0x6474e550 ||
              (1 : Nat) == 0x6474e552 || (1 : Nat) == 0x6474e553 || (1 : Nat) == 0x70000002) =
              false from rfl,
            show ((1 : Nat) == 1) = true from rfl,
            show ((0xf0668 : Nat) == 0) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, hcond] at h2
          cases h2
        simp only [show ((1 : Nat) == 0) = false from rfl,
          show ((1 : Nat) == 2) = false from rfl,
          show ((1 : Nat) == 3) = false from rfl,
          show ((1 : Nat) == 6) = false from rfl,
          show ((1 : Nat) == 0x6474e551) = false from rfl,
          show ((1 : Nat) == 4 || (1 : Nat) == 7 || (1 : Nat) == 0x6474e550 ||
            (1 : Nat) == 0x6474e552 || (1 : Nat) == 0x6474e553 || (1 : Nat) == 0x70000002) =
            false from rfl,
          show ((1 : Nat) == 1) = true from rfl,
          show ((0xf0668 : Nat) == 0) = false from rfl,
          hlen_ok,
          show ¬ ((0xf0668 : Nat) > 0xf0668) from by decide,
          show ¬ ((0x241af0 : Nat) < Arm64.Obj.pageSize) from by decide,
          show ((0x241af0 % Arm64.Obj.pageSize != 0x31af0 % Arm64.Obj.pageSize)) = false from by decide,
          show ((((5 : Nat) &&& 2) != 0) && (((5 : Nat) &&& 1) != 0)) = false from rfl,
          show (!((((5 : Nat) &&& 4) != 0) || (((5 : Nat) &&& 2) != 0) || (((5 : Nat) &&& 1) != 0))) =
            false from rfl,
          show Arm64.Process.pageAlignDown 0x241af0 = 0x241000 from by decide,
          show Arm64.Process.pageAlignUp (0x241af0 + 0xf0668) = 0x333000 from by decide,
          show ¬ ((0x333000 : Nat) > 2 ^ 48) from by decide,
          show (0x241af0 : Nat) - 0x241000 = 0xaf0 from rfl,
          show (0x333000 : Nat) - 0x241000 = 0xf2000 from rfl,
          show (0x31af0 : Nat) - 0xaf0 = 0x31000 from rfl,
          show ((0xf0668 : Nat) == 0xf0668) = true from rfl,
          show (0xf0668 : Nat) > 0 from by decide,
          Bool.false_eq_true, ↓reduceIte] at h2
        injection h2 with h2'
        have hregs2 : regs2 = insertRegionSorted
            { start := 0x241000#64
              perm := Perm.rx
              bytes :=
                let avail := Nat.min 0xf2000 (bs.length - 0x31000)
                let fileBytes := (bs.drop 0x31000).take avail
                let padLen := 0xf2000 - avail
                if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
              nonAnonLen := 0xf2000 } regs1 :=
          congrArg Prod.fst h2'.symm
        let rRx : Arm64.Snapshot.Region :=
          { start := 0x241000#64
            perm := Perm.rx
            bytes :=
              let avail := Nat.min 0xf2000 (bs.length - 0x31000)
              let fileBytes := (bs.drop 0x31000).take avail
              let padLen := 0xf2000 - avail
              if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
            nonAnonLen := 0xf2000 }
        have hr_in2 : rRx ∈ regs2 := hregs2 ▸ mem_insertRegionSorted_self rRx regs1
        have hr_in : rRx ∈ img.segments := hseg_eq ▸ parseProgramHeaders_mono hph rRx hr_in2
        have hr_len : rRx.bytes.length = 0xf2000 := by
          dsimp only [rRx]
          set avail := Nat.min 0xf2000 (bs.length - 0x31000)
          have hav_le : avail ≤ bs.length - 0x31000 := Nat.min_le_right _ _
          have hav_le2 : avail ≤ 0xf2000 := Nat.min_le_left _ _
          have hfb : ((bs.drop 0x31000).take avail).length = avail := by
            rw [List.length_take, List.length_drop]; omega
          split
          · rename_i hp; simp only [beq_iff_eq] at hp; omega
          · rw [List.length_append, hfb, List.length_replicate]; omega
        refine ⟨rRx, hr_in, rfl, ?_, by decide, ?_⟩
        · dsimp only [rRx]; decide
        · rw [hr_len]; dsimp only [rRx]; decide

/-- `PHDR[2]` (`PT_LOAD`, `PF_R | PF_X`, `[0x241000, 0x333000)`) strictly covers the masked
`[0x29f000, 0x2d7000)` `.text` window inside `img.segments`. -/
theorem bug37_rx_region_covers {img : ElfImage}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img) :
    ∃ r ∈ img.segments, r.perm = Perm.rx ∧
      r.start.toNat < 0x29f000 ∧ 0x29f000 < 0x2d7000 ∧
      0x2d7000 < r.start.toNat + r.bytes.length := by
  have hhdr : mutantCliBinHdrBytes = mutantCliElfBytes.take 568 := bug37Hdr_hdr_eq
  exact rx_region_covers_of_ph hparse
    (by rw [← listReadU64LE_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU16LE_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU32LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU32LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)
    (by rw [← listReadU64LE_drop_take_eq (n := 568) (by omega), ← hhdr]; decide)

/-- Exact 52-byte machine code slice of the 3 `SampleNTT` thunks at `0x2d95ac`..`0x2d95e0`
(`mlkem_decaps`, `kyber_decaps`, `kyber_encaps`) in `Natural/Bug37` `mutantCliElfBytes`. -/
@[expose] def bug37ThunkBytes : List (BitVec 8) :=
  [ 0xe3#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0xde#8, 0x16#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0x63#8, 0x6c#8, 0xff#8, 0x17#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0x2b#8, 0xa6#8, 0xff#8, 0x17#8 ]

private theorem bug37_thunk_slice_ok :
    checkSliceTree mutantCliElfBytes (SliceTree.leaf 0xc95ac 52 bug37ThunkBytes) = true := by
  exact_refl_true

/-- Every byte in `[0x2d95ac, 0x2d95e0)` is mapped `Perm.rx` with exact bytes `bug37ThunkBytes`. -/
theorem bug37_thunk_bytes {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0) :
    ∀ (i : Nat) (hi : i < 52),
      s0.mem.perm (0x2d95ac#64 + BitVec.ofNat 64 i) = some Perm.rx ∧
      s0.mem.read8 (0x2d95ac#64 + BitVec.ofNat 64 i) = bug37ThunkBytes[i]'(by
        have : bug37ThunkBytes.length = 52 := rfl; omega) := by
  have hmatch : bug37ThunkBytes = (mutantCliElfBytes.drop 0xc95ac).take 52 :=
    (checkSliceTree_sound bug37_thunk_slice_ok).2
  have hphdr : phdrMapsFileSlice mutantCliBinHdrBytes 9 0xc95ac 0x2d95ac#64 52 5 2 = true := by
    decide
  obtain ⟨_, _, _, hpt⟩ := phdrMapsFileSlice_rx_sound hparse hload bug37Hdr_hdr_eq hmatch hphdr
  intro i hi
  obtain ⟨hp, _, hb⟩ := hpt i hi
  exact ⟨hp, hb⟩

/-! ## 2. Six Unmasked Segment-Range `memPool` Equalities Across `MemRxToRo` -/

private theorem rangeMask_false_outside {lo hi : Nat} {a : BitVec 64}
    (h : a.toNat < lo ∨ hi ≤ a.toNat) :
    rangeMask lo hi a = false := by
  unfold rangeMask
  simp only [decide_eq_false_iff_not]
  omega

private theorem memPool_eq_R0 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x200000 0x231ae8) =
      memPool s0.mem (staticRangeDom 0x200000 0x231ae8) := by
  let bs := (mutantCliElfBytes.drop 0x0).take 0x31ae8
  have hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 0x0 0x200000#64 0x31ae8 4 3 = true := by
    decide
  obtain ⟨_, hlen, _, hpt⟩ :=
    phdrMapsFileSlice_ro_strict_sound hparse hload bug37Hdr_hdr_eq (slice := bs) rfl hchk
  have heq := memPool_staticRange_eq_ro hm 0x200000#64 bs (by rw [hlen]; decide)
    (fun i hi => rangeMask_false_outside (Or.inl (by
      rw [hlen] at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0x31ae8 := hlen ▸ hi
      exact hpt i hi')
  simpa [hlen] using heq

private theorem memPool_eq_R1 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x241af0 0x29f000) =
      memPool s0.mem (staticRangeDom 0x241af0 0x29f000) := by
  let bs := (mutantCliElfBytes.drop 0x31af0).take 0x5d510
  have hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 0x31af0 0x241af0#64 0x5d510 5 2 = true := by
    decide
  obtain ⟨_, hlen, _, hpt⟩ :=
    phdrMapsFileSlice_rx_sound hparse hload bug37Hdr_hdr_eq (slice := bs) rfl hchk
  have heq := memPool_staticRange_eq_rx hm 0x241af0#64 bs (by rw [hlen]; decide)
    (fun i hi => rangeMask_false_outside (Or.inl (by
      rw [hlen] at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0x5d510 := hlen ▸ hi
      exact hpt i hi')
  simpa [hlen] using heq

private theorem memPool_eq_R2 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x2d7000 0x332158) =
      memPool s0.mem (staticRangeDom 0x2d7000 0x332158) := by
  let bs := (mutantCliElfBytes.drop 0xc7000).take 0x5b158
  have hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 0xc7000 0x2d7000#64 0x5b158 5 2 = true := by
    decide
  obtain ⟨_, hlen, _, hpt⟩ :=
    phdrMapsFileSlice_rx_sound hparse hload bug37Hdr_hdr_eq (slice := bs) rfl hchk
  have heq := memPool_staticRange_eq_rx hm 0x2d7000#64 bs (by rw [hlen]; decide)
    (fun i hi => rangeMask_false_outside (Or.inr (by
      rw [hlen] at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0x5b158 := hlen ▸ hi
      exact hpt i hi')
  simpa [hlen] using heq

private theorem memPool_eq_R3 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x342158 0x343a30) =
      memPool s0.mem (staticRangeDom 0x342158 0x343a30) := by
  let bs := (mutantCliElfBytes.drop 0x122158).take 0x18d8
  have hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 0x122158 0x342158#64 0x18d8 6 1 = true := by
    decide
  obtain ⟨_, hlen, _, hpt⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload bug37Hdr_hdr_eq (slice := bs) rfl hchk
  have heq := memPool_staticRange_eq_rw hm 0x342158#64 bs (by rw [hlen]; decide)
    (fun i hi => rangeMask_false_outside (Or.inr (by
      rw [hlen] at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0x18d8 := hlen ▸ hi
      exact hpt i hi')
  simpa [hlen] using heq

private theorem memPool_eq_R4 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x353a30 0x354510) =
      memPool s0.mem (staticRangeDom 0x353a30 0x354510) := by
  let bs := (mutantCliElfBytes.drop 0x123a30).take 0xae0
  have hchk : phdrMapsFileSlice mutantCliBinHdrBytes 9 0x123a30 0x353a30#64 0xae0 6 1 = true := by
    decide
  obtain ⟨_, hlen, _, hpt⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload bug37Hdr_hdr_eq (slice := bs) rfl hchk
  have heq := memPool_staticRange_eq_rw hm 0x353a30#64 bs (by rw [hlen]; decide)
    (fun i hi => rangeMask_false_outside (Or.inr (by
      rw [hlen] at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0xae0 := hlen ▸ hi
      exact hpt i hi')
  simpa [hlen] using heq

private def bug37BssRangeAtom : ObjDataAtom :=
  { id := ⟨"__bug37_bss_range", 0⟩
    debugName := ".bss.range"
    kind := .bss
    align := 1
    size := 0x17b1
    bytes := []
    relocs := [] }

private def bug37BssRangePl : LinkPlacement where
  atomAddr _ := 0x354510#64
  symAddr _ := 0#64
  undefWeak _ := false
  gotSlot _ := 0#64
  veneerAt _ _ := none

private theorem memPool_eq_R5 {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (staticRangeDom 0x354510 0x355cc1) =
      memPool s0.mem (staticRangeDom 0x354510 0x355cc1) := by
  have hchk : checkPhdrBssDataAtom mutantCliBinHdrBytes bug37BssRangeAtom bug37BssRangePl = true := by
    decide
  obtain ⟨_, _, _, hpt⟩ :=
    checkPhdrBssDataAtom_sound hparse hload bug37Hdr_hdr_eq hchk
  have heq := memPool_staticRange_eq_rw hm 0x354510#64 (List.replicate 0x17b1 0#8)
    (by simp)
    (fun i hi => rangeMask_false_outside (Or.inr (by
      rw [List.length_replicate] at hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega)))
    (fun i hi => by
      have hi' : i < 0x17b1 := by simpa using hi
      obtain ⟨hp, hlf, hr⟩ := hpt i hi'
      dsimp only [bug37BssRangePl, bug37BssRangeAtom] at hp hlf hr
      exact ⟨hp, hlf, by rw [hr, List.getElem_replicate]⟩)
  simpa [List.length_replicate] using heq

/-! ## 3. Six-Bucket RO-Masked Static Carve Elaborator (`bug37RoLoadedCtx`, `bug37RoWritableInit`) -/

private meta def bug37BucketBounds : Array (Nat × Nat) :=
  #[ (0x200000, 0x231ae8),
     (0x241af0, 0x29f000),
     (0x2d7000, 0x332158),
     (0x342158, 0x343a30),
     (0x353a30, 0x354510),
     (0x354510, 0x355cc1) ]

private meta def decodeNatM (e : Lean.Expr) : Lean.MetaM Nat := do
  if let some n := e.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat e then return n
  let ew ← Lean.Meta.whnf e
  if let some n := ew.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat ew then return n
  throwError "bug37_ro_carve: expected concrete Nat, got {e}"

private meta def decodeBv64M (e : Lean.Expr) : Lean.MetaM Nat :=
  decodeNatM (Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) (Lean.mkNatLit 64) e)

private meta partial def decodeNameM (e : Lean.Expr) : Lean.MetaM Lean.Name := do
  let ew ← Lean.Meta.whnf e
  if ew.isConstOf ``Lean.Name.anonymous then
    return .anonymous
  else if ew.isAppOfArity ``Lean.Name.str 2 then
    let p ← decodeNameM ew.appFn!.appArg!
    let sw ← Lean.Meta.whnf ew.appArg!
    match sw with
    | .lit (.strVal s) => return .str p s
    | _ => throwError "bug37_ro_carve: bad Name.str {sw}"
  else if ew.isAppOfArity ``Lean.Name.num 2 then
    let p ← decodeNameM ew.appFn!.appArg!
    let n ← decodeNatM ew.appArg!
    return .num p n
  else
    throwError "bug37_ro_carve: bad Name {ew}"

private meta structure Bug37EntrySpec where
  vaddr : Nat
  size : Nat
  prop : Lean.Expr
  inst? : Option Lean.Expr
  deriving Inhabited

private meta def decodeBug37Buckets : Lean.MetaM (Array (Array Bug37EntrySpec)) := do
  let plE := Lean.mkConst ``CryptoVerification.BugInjection.mutantCliBinPl
  let arrW ← Lean.Meta.whnf (Lean.mkConst ``CryptoVerification.BugInjection.mutantCliBinStaticEntries)
  let mut cur :=
    if arrW.isAppOfArity ``Array.mk 2 then arrW.appArg!
    else arrW
  let mut buckets : Array (Array Bug37EntrySpec) := Array.replicate 6 #[]
  while true do
    let cw ← Lean.Meta.whnf cur
    if cw.isAppOfArity ``List.nil 1 then
      break
    else if !cw.isAppOfArity ``List.cons 3 then
      throwError "bug37_ro_carve: expected List.cons, got {cw}"
    let elem ← Lean.Meta.whnf cw.appFn!.appArg!
    cur := cw.appArg!
    let args := elem.getAppArgs
    if args.size < 3 then
      throwError "bug37_ro_carve: unexpected StaticAtomEntry {elem}"
    let vaddr ← decodeBv64M args[0]!
    let vaddrE := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit vaddr)
    let size ← decodeNatM args[1]!
    let kindE ← Lean.Meta.whnf args[2]!
    if vaddr < 0x2d7000 && vaddr + size > 0x29f000 then
      continue
    let kFn := kindE.getAppFn.constName!
    let kArgs := kindE.getAppArgs
    let kShort := kFn.getString!
    let (prop, inst?) ←
      if kShort == "rawRoSlice" || kShort == "rawRelroSlice" then
        let sn ← decodeNameM kArgs[1]!
        let sliceE := Lean.mkConst sn
        pure (Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) vaddrE
                (Lean.mkConst ``AtomSep.Dfrac.discarded) sliceE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepPersistent_ptsTo_discarded)
                vaddrE sliceE))
      else if kShort == "codeSlice" || kShort == "codePhdrAndRealizes" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE plE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded)
                atomE plE))
      else if kShort == "roDataSlice" || kShort == "relroDataAtom" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE plE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded)
                atomE plE))
      else if kShort == "gotSlot" then
        let tgtE := kArgs[2]!
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) plE tgtE,
              some (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.instSepPersistentGotSlotFrozen)
                plE tgtE))
      else if kShort == "rwDataAtom" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE plE, none)
      else if kShort == "bssDataAtom" then
        let an ← decodeNameM kArgs[0]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE plE, none)
      else if kShort == "bssInFileSlice" then
        let an ← decodeNameM kArgs[1]!
        let atomE := Lean.mkConst an
        pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE plE, none)
      else
        throwError "bug37_ro_carve: unsupported StaticAtomKind {kFn}"
    let mut placed := false
    for bi in [0:6] do
      let (blo, bhi) := bug37BucketBounds[bi]!
      if blo ≤ vaddr && vaddr + size ≤ bhi then
        buckets := buckets.set! bi (buckets[bi]!.push { vaddr, size, prop, inst? })
        placed := true
        break
    if !placed then
      throwError "bug37_ro_carve: entry at 0x{Nat.toDigits 16 vaddr |> String.ofList} outside R0..R5"
  return buckets

private meta partial def buildBucketProp (entries : Array Bug37EntrySpec) (l r : Nat) :
    Lean.Expr × Option Lean.Expr :=
  if r - l ≤ 1 then
    let e := entries[l]!
    (e.prop, e.inst?)
  else
    let mid := l + (r - l) / 2
    let (p1, i1?) := buildBucketProp entries l mid
    let (p2, i2?) := buildBucketProp entries mid r
    let prop := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) p1 p2
    let inst? := match i1?, i2? with
      | some i1, some i2 =>
        some (Lean.mkApp4 (Lean.mkConst ``AtomSep.sepPersistent_sepConj) p1 p2 i1 i2)
      | _, _ => none
    (prop, inst?)

local elab "__bug37_ro_prop% " which:num : term => do
  let buckets ← decodeBug37Buckets
  let (p0, i0?) := buildBucketProp buckets[0]! 0 buckets[0]!.size
  let (p1, i1?) := buildBucketProp buckets[1]! 0 buckets[1]!.size
  let (p2, i2?) := buildBucketProp buckets[2]! 0 buckets[2]!.size
  let (p3, i3?) := buildBucketProp buckets[3]! 0 buckets[3]!.size
  let (w4, _) := buildBucketProp buckets[4]! 0 buckets[4]!.size
  let (w5, _) := buildBucketProp buckets[5]! 0 buckets[5]!.size
  let mkSep a b := Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a b
  let mkPers a b ia ib := Lean.mkApp4 (Lean.mkConst ``AtomSep.sepPersistent_sepConj) a b ia ib
  let p01 := mkSep p0 p1
  let p23 := mkSep p2 p3
  match which.getNat with
  | 0 => return mkSep p01 p23
  | 1 =>
    let (some i0, some i1, some i2, some i3) := (i0?, i1?, i2?, i3?)
      | throwError "__bug37_ro_prop%: non-persistent entry in R0..R3"
    return mkPers p01 p23 (mkPers p0 p1 i0 i1) (mkPers p2 p3 i2 i3)
  | 2 => return mkSep w4 w5
  | 10 => return p0
  | 11 => return p1
  | 12 => return p2
  | 13 => return p3
  | 14 => return w4
  | 15 => return w5
  | _ => throwError "__bug37_ro_prop%: unknown selector"

private def bug37P0 : SepProp := __bug37_ro_prop% 10
private def bug37P1 : SepProp := __bug37_ro_prop% 11
private def bug37P2 : SepProp := __bug37_ro_prop% 12
private def bug37P3 : SepProp := __bug37_ro_prop% 13
private def bug37W4 : SepProp := __bug37_ro_prop% 14
private def bug37W5 : SepProp := __bug37_ro_prop% 15

/-- Balanced persistent `LoadedCtx` tree across the 4 unmasked persistent ranges (`R0..R3`). -/
@[expose] def bug37RoLoadedCtx : SepProp := __bug37_ro_prop% 0

instance instSepPersistentBug37RoLoadedCtx : SepPersistent bug37RoLoadedCtx :=
  __bug37_ro_prop% 1

/-- Balanced writable `WritableInit` tree across the 2 writable ranges (`R4..R5`). -/
@[expose] def bug37RoWritableInit : SepProp := __bug37_ro_prop% 2

private meta partial def collectCarveLeafMap (e : Lean.Expr)
    (acc : Std.HashMap Nat (Nat × Nat × Lean.Expr)) :
    Lean.MetaM (Std.HashMap Nat (Nat × Nat × Lean.Expr)) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let short := fn.constName!.getString!
  if short == "carve_root_both" || short == "carve_root_pers" || short == "carve_root_rw" then
    collectCarveLeafMap args.back! acc
  else if short.startsWith "carve_merge_" then
    let acc1 ← collectCarveLeafMap args[args.size - 2]! acc
    collectCarveLeafMap args[args.size - 1]! acc1
  else if short == "carve_leaf_bssDataAtom" then
    let va ← decodeBv64M args[9]!
    return acc.insert va (6, 7, e)
  else if short == "carve_leaf_gotSlot_ro" || short == "carve_leaf_gotSlot_rw" then
    let va ← decodeBv64M args[10]!
    return acc.insert va (7, 8, e)
  else if short.startsWith "carve_leaf_" then
    let va ← decodeBv64M args[11]!
    return acc.insert va (7, 8, e)
  else
    throwError "collectCarveLeafMap: unexpected node {fn.constName!}"

private meta partial def buildBucketProof (s0MemE : Lean.Expr)
    (leafMap : Std.HashMap Nat (Nat × Nat × Lean.Expr))
    (entries : Array Bug37EntrySpec) (l r lo hi : Nat) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  if r - l ≤ 1 then
    let e := entries[l]!
    let some (loIdx, hiIdx, leafE) := leafMap[e.vaddr]?
      | throwError "buildBucketProof: missing leaf for 0x{Nat.toDigits 16 e.vaddr |> String.ofList}"
    let fn := leafE.getAppFn
    let args := leafE.getAppArgs
    let args' := (args.set! loIdx (Lean.mkNatLit lo)).set! hiIdx (Lean.mkNatLit hi)
    return (e.prop, Lean.mkAppN fn args')
  else
    let mid := l + (r - l) / 2
    let cut := entries[mid]!.vaddr
    let (pL, prfL) ← buildBucketProof s0MemE leafMap entries l mid lo cut
    let (pR, prfR) ← buildBucketProof s0MemE leafMap entries mid r cut hi
    let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
      (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
    let prf := Lean.mkAppN (Lean.mkConst ``AtomSep.Process.carve_merge_adj) #[
      s0MemE, Lean.mkNatLit lo, Lean.mkNatLit cut, Lean.mkNatLit hi,
      pL, pR, eqTrue, eqTrue, prfL, prfR
    ]
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) pL pR, prf)

local elab "__bug37_ro_bucket_proof% "
    biNum:num stemId:ident imgId:ident inpId:ident s0Id:ident hpId:ident hlId:ident : term => do
  let bi := biNum.getNat
  let s0MemTerm ← `(($s0Id : Arm64.State).mem)
  let fullPrf ← Lean.Elab.Term.elabTerm
    (← `(__static_carve_proof% $stemId CryptoVerification.BugInjection.mutantCliBinCarveConfig
      CryptoVerification.BugInjection.mutantCliElfBytes bug37Hdr_hdr_eq
      $imgId $inpId $s0Id $s0MemTerm $hpId $hlId)) none
  let leafMap ← collectCarveLeafMap fullPrf {}
  let buckets ← decodeBug37Buckets
  let s0MemE ← Lean.Elab.Term.elabTerm s0MemTerm none
  let (blo, bhi) := bug37BucketBounds[bi]!
  let b := buckets[bi]!
  let (_, prf) ← buildBucketProof s0MemE leafMap b 0 b.size blo bhi
  return prf

private theorem bug37_carve_R0 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x200000 0x231ae8) ⊢ |==> bug37P0 :=
  __bug37_ro_bucket_proof% 0 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R1 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x241af0 0x29f000) ⊢ |==> bug37P1 :=
  __bug37_ro_bucket_proof% 1 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R2 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x2d7000 0x332158) ⊢ |==> bug37P2 :=
  __bug37_ro_bucket_proof% 2 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R3 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x342158 0x343a30) ⊢ |==> bug37P3 :=
  __bug37_ro_bucket_proof% 3 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R4 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x353a30 0x354510) ⊢ |==> bug37W4 :=
  __bug37_ro_bucket_proof% 4 bug37Hdr img inputs s0 hparse hload

private theorem bug37_carve_R5 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (staticRangeDom 0x354510 0x355cc1) ⊢ |==> bug37W5 :=
  __bug37_ro_bucket_proof% 5 bug37Hdr img inputs s0 hparse hload

private theorem memPool_range_drop_left (m : Memory) {lo mid hi : Nat}
    (h1 : decide (lo ≤ mid) = true := by decide)
    (h2 : decide (mid ≤ hi) = true := by decide) :
    memPool m (staticRangeDom lo hi) ⊢ memPool m (staticRangeDom mid hi) := by
  rw [memPool_split_staticRange m h1 h2]
  exact sepConj_elim_right _ _

private theorem memPool_range_drop_right (m : Memory) {lo mid hi : Nat}
    (h1 : decide (lo ≤ mid) = true := by decide)
    (h2 : decide (mid ≤ hi) = true := by decide) :
    memPool m (staticRangeDom lo hi) ⊢ memPool m (staticRangeDom lo mid) := by
  rw [memPool_split_staticRange m h1 h2]
  exact sepConj_elim_left _ _

private theorem memPool_split6 (m : Memory) :
    memPool m (staticRangeDom 0 STACK_BASE_MIN) ⊢
      ((memPool m (staticRangeDom 0x200000 0x231ae8) ∗
        memPool m (staticRangeDom 0x241af0 0x29f000)) ∗
       (memPool m (staticRangeDom 0x2d7000 0x332158) ∗
        memPool m (staticRangeDom 0x342158 0x343a30))) ∗
      (memPool m (staticRangeDom 0x353a30 0x354510) ∗
       memPool m (staticRangeDom 0x354510 0x355cc1)) := by
  have hcut1 : memPool m (staticRangeDom 0 STACK_BASE_MIN) ⊢
      memPool m (staticRangeDom 0x200000 0x353a30) ∗
      memPool m (staticRangeDom 0x353a30 0x355cc1) := by
    refine Entails.trans (memPool_range_drop_left m (mid := 0x200000)) ?_
    refine Entails.trans (memPool_range_drop_right m (mid := 0x355cc1)) ?_
    rw [memPool_split_staticRange m (cut := 0x353a30) (by decide) (by decide)]
    exact Entails.rfl
  have hleft : memPool m (staticRangeDom 0x200000 0x353a30) ⊢
      (memPool m (staticRangeDom 0x200000 0x231ae8) ∗
       memPool m (staticRangeDom 0x241af0 0x29f000)) ∗
      (memPool m (staticRangeDom 0x2d7000 0x332158) ∗
       memPool m (staticRangeDom 0x342158 0x343a30)) := by
    rw [memPool_split_staticRange m (cut := 0x2d7000) (by decide) (by decide)]
    refine sepConj_mono ?_ ?_
    · rw [memPool_split_staticRange m (cut := 0x231ae8) (by decide) (by decide)]
      exact sepConj_mono Entails.rfl
        (Entails.trans (memPool_range_drop_left m (lo := 0x231ae8) (mid := 0x241af0) (hi := 0x2d7000))
          (memPool_range_drop_right m (lo := 0x241af0) (mid := 0x29f000) (hi := 0x2d7000)))
    · refine Entails.trans (memPool_range_drop_right m (lo := 0x2d7000) (mid := 0x343a30) (hi := 0x353a30)) ?_
      rw [memPool_split_staticRange m (cut := 0x332158) (by decide) (by decide)]
      exact sepConj_mono Entails.rfl
        (memPool_range_drop_left m (lo := 0x332158) (mid := 0x342158) (hi := 0x343a30))
  have hright : memPool m (staticRangeDom 0x353a30 0x355cc1) ⊢
      memPool m (staticRangeDom 0x353a30 0x354510) ∗
      memPool m (staticRangeDom 0x354510 0x355cc1) := by
    rw [memPool_split_staticRange m (cut := 0x354510) (by decide) (by decide)]
    exact Entails.rfl
  exact Entails.trans hcut1 (sepConj_mono hleft hright)

private theorem bupd_pair {A B P Q : SepProp}
    (h1 : A ⊢ |==> P) (h2 : B ⊢ |==> Q) : (A ∗ B) ⊢ |==> (P ∗ Q) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj P Q)

/-- RO-masked static carving theorem on `s0_ro` (loaded from `maskElfRo 0x29f000 0x2d7000 img`)
for `Natural/Bug37` `mutantCliElfBytes`. -/
theorem bug37_carve_static_ro {img : ElfImage} {inputs : ProcessInputs} {s0 s0_ro : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0)
    (hm : MemRxToRo (rangeMask 0x29f000 0x2d7000) s0_ro.mem s0.mem) :
    memPool s0_ro.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (bug37RoLoadedCtx ∗ bug37RoWritableInit) := by
  rw [staticRangeDom_zero_eq STACK_BASE_MIN]
  have h0 := bug37_carve_R0 hparse hload
  have h1 := bug37_carve_R1 hparse hload
  have h2 := bug37_carve_R2 hparse hload
  have h3 := bug37_carve_R3 hparse hload
  have h4 := bug37_carve_R4 hparse hload
  have h5 := bug37_carve_R5 hparse hload
  rw [← memPool_eq_R0 hparse hload hm] at h0
  rw [← memPool_eq_R1 hparse hload hm] at h1
  rw [← memPool_eq_R2 hparse hload hm] at h2
  rw [← memPool_eq_R3 hparse hload hm] at h3
  rw [← memPool_eq_R4 hparse hload hm] at h4
  rw [← memPool_eq_R5 hparse hload hm] at h5
  exact Entails.trans (memPool_split6 s0_ro.mem)
    (bupd_pair (bupd_pair (bupd_pair h0 h1) (bupd_pair h2 h3)) (bupd_pair h4 h5))

/-! ## 4. Placement Aliasing (`bug37Pl`) and Rebinding -/

/-- Alias map redirecting the 5 `Runtime → RustStd` code atoms and 30 moved
`libsignal_cli_ratchet` / `libsignal_cli_handshake` / `libsignal_protocol` atoms to their
canonical `MutantAtoms` IDs. -/
@[expose] def bug37AliasCanonId (id : AtomId) : Option AtomId :=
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
  else if id.unit == "libsignal_cli_ratchet" then
    if id.idx == LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_45Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_46Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_96Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_98Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom.id
    else if id.idx == LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_127Atom.id
    else none
  else if id.unit == "libsignal_cli_handshake" then
    if id.idx == LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom.id
    else if id.idx == LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id
    else none
  else if id.unit == "libsignal_protocol" then
    if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off150Atom.id.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off170Atom.id.idx then
      some LibsignalBinary.Generated.Protocol.cst16_off1c0Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off180Atom.id.idx then
      some LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off50Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off1a0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst16_off1b0Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.cst8_off38Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_178Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_178Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_179Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_179Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_296Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_298Atom.id
    else if id.idx == LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.id.idx then
      some CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtom.id
    else none
  else none

/-- Rebind the aliased atom IDs in `pl`. -/
@[expose] def rebindBug37Pl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match bug37AliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- Concrete `LinkPlacement` for `Natural/Bug37` `mutantCliElfBytes`. -/
@[expose] def bug37Pl : LinkPlacement :=
  rebindBug37Pl mutantCliBinPl

private def noAliasedTarget : TargetRef → Bool
  | .atom id _ => (bug37AliasCanonId id).isNone
  | .sym _ _ => true

private def noAliasedRelocs (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget r.target

private theorem rebindBug37Pl_atomAddr_of_isNone (pl : LinkPlacement) (id : AtomId)
    (h : (bug37AliasCanonId id).isNone = true) :
    (rebindBug37Pl pl).atomAddr id = pl.atomAddr id := by
  unfold rebindBug37Pl
  cases hc : bug37AliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindBug37Pl_targetBase_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget t = true) :
    (rebindBug37Pl pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindBug37Pl_atomAddr_of_isNone pl id h]

private theorem rebindBug37Pl_resolveTarget_of_noAlias (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget t = true) :
    (rebindBug37Pl pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindBug37Pl_targetBase_of_noAlias pl t h]

private theorem rebindBug37Pl_isUndefWeakTarget (pl : LinkPlacement) (t : TargetRef) :
    (rebindBug37Pl pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindBug37Pl {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget r.target = true) :
    singleRelocRealizesWord atomId (rebindBug37Pl pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindBug37Pl_resolveTarget_of_noAlias pl r.target r.addend hno,
      rebindBug37Pl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindBug37Pl (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindBug37Pl pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindBug37Pl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindBug37Pl_resolveTarget_of_noAlias pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindBug37Pl atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindBug37Pl_targetBase_of_noAlias pl r1.target hno1,
          codeAtomRealizesWords_rebindBug37Pl atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindBug37Pl_targetBase_of_noAlias pl r1.target hno1,
            codeAtomRealizesWords_rebindBug37Pl atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindBug37Pl pl)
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
              exact singleRelocRealizesWord_rebindBug37Pl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindBug37Pl atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindBug37Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindBug37Pl pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindBug37Pl atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindBug37Pl_resolveTarget_of_noAlias pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindBug37Pl atom pl base hno fuel]

private theorem codeAtomLoaded_rebindBug37Pl (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (bug37AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindBug37Pl pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindBug37Pl pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself,
      codeAtomRealizesWords_rebindBug37Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem roDataAtomLoaded_rebindBug37Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug37AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindBug37Pl pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug37Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug37Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem rwDataAtomInit_rebindBug37Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug37AliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindBug37Pl pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindBug37Pl pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself,
      dataAtomRealizesBytes_rebindBug37Pl atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself, hreal]

private theorem bssDataAtomInit_rebindBug37Pl (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (bug37AliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindBug37Pl pl) := by
  unfold BssDataAtomInit
  simp only [rebindBug37Pl_atomAddr_of_isNone pl atom.id hself]

private theorem gotSlotFrozen_rebindBug37Pl (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindBug37Pl pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindBug37Pl_targetBase_of_noAlias pl tgt hno]
  rfl

private theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

private meta partial def rebindSepTree (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let pl' := Lean.mkConst ``bug37Pl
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
      Lean.mkApp4 (Lean.mkConst ``codeAtomLoaded_rebindBug37Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``roDataAtomLoaded_rebindBug37Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkApp3 (Lean.mkConst ``gotSlotFrozen_rebindBug37Pl) plE tgtE eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkApp4 (Lean.mkConst ``rwDataAtomInit_rebindBug37Pl) atomE plE eqTrue eqTrue)
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkApp3 (Lean.mkConst ``bssDataAtomInit_rebindBug37Pl) atomE plE eqTrue)
  else
    return (e, ← Lean.Meta.mkEqRefl e)

local elab "__rebind_bug37_prop% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTree body
  return prop

local elab "__rebind_bug37_eq% " id:ident : term => do
  let e ← Lean.Elab.Term.elabIdent id none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTree body
  return eqPrf

private def bug37RoReboundLoadedCtx : SepProp :=
  __rebind_bug37_prop% bug37RoLoadedCtx

private theorem bug37RoLoadedCtx_eq :
    bug37RoLoadedCtx = bug37RoReboundLoadedCtx :=
  __rebind_bug37_eq% bug37RoLoadedCtx

private instance instSepPersistentBug37RoReboundLoadedCtx :
    SepPersistent bug37RoReboundLoadedCtx :=
  bug37RoLoadedCtx_eq ▸ instSepPersistentBug37RoLoadedCtx

private def bug37RoReboundWritableInit : SepProp :=
  __rebind_bug37_prop% bug37RoWritableInit

private theorem bug37RoWritableInit_eq :
    bug37RoWritableInit = bug37RoReboundWritableInit :=
  __rebind_bug37_eq% bug37RoWritableInit

/-! ## 5. Concrete Placement Bundles & Loaded Context Projections -/

set_option maxHeartbeats 2000000 in
/-- Concrete `MutantCliStartupPlacement` proof for `bug37Pl`. -/
theorem bug37StartupPlacement :
    MutantCliStartupPlacement bug37Pl 0x241af0#64 :=
  { mallocng := by constructor <;> decide }

/-- Concrete `MuslRustTlsPhdrLayout` proof for `Natural/Bug37` `mutantCliElfBytes`. -/
theorem bug37TlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  {}

/-- Concrete `CliStoresTraitSymPlacement` proof for `bug37Pl`. -/
theorem bug37StoresSyms : CliStoresTraitSymPlacement bug37Pl := {}

/-- Concrete `PanicHookPlacement` proof for `bug37Pl`. -/
theorem bug37PanicHookPlacement : PanicHookPlacement bug37Pl := {}

/-- Concrete `PanicHookExtraPlacement` proof for `bug37Pl`. -/
theorem bug37PanicHookExtraPlacement : PanicHookExtraPlacement bug37Pl := {}

/-- Concrete `WirePlacement` proof for `bug37Pl`. -/
theorem bug37WirePlacement : WirePlacement bug37Pl := {}

/-- Concrete `ProtocolPlacementCore` proof for `bug37Pl`. -/
theorem bug37ProtocolCorePlacement : ProtocolPlacementCore bug37Pl := {}

/-- Concrete `ProtocolPlacement2` proof for `bug37Pl`. -/
theorem bug37ProtocolPlacement2 : ProtocolPlacement2 bug37Pl := {}

/-- Concrete `CryptoSampleNttPlacement` proof for `bug37Pl`. -/
theorem bug37SampleNttPlacement : CryptoSampleNttPlacement bug37Pl := {}

/-- Concrete `CliRuntimeFmtPlacement` proof for `bug37Pl`. -/
theorem bug37RuntimeFmtPlacement :
    LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtPlacement bug37Pl := {}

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
    (hprim : ctx ⊢ RODataAtomLoaded primary bug37Pl := by extract_loaded_ctx)
    (haddr : bug37Pl.atomAddr secondary.id = bug37Pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (bug37Pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary bug37Pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary bug37Pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr bug37Pl (bug37Pl.atomAddr primary.id)
      hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary bug37Pl s = true⌝ ∗
      ptsTo (bug37Pl.atomAddr secondary.id) .discarded s) slice)

private def bug37RoLoadedCtxPlus : SepProp :=
  bug37RoReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom bug37Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug37Pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug37Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug37Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom bug37Pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom bug37Pl ∗
  RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtom bug37Pl

private instance instSepPersistentBug37RoLoadedCtxPlus :
    SepPersistent bug37RoLoadedCtxPlus := by
  unfold bug37RoLoadedCtxPlus; infer_instance

set_option maxHeartbeats 8000000 in
private theorem bug37RoLoadedCtx_to_plus :
    bug37RoReboundLoadedCtx ⊢ bug37RoLoadedCtxPlus := by
  have hxfer : ∀ (primary secondary : CodeAtom),
      (bug37RoReboundLoadedCtx ⊢ CodeAtomLoaded primary bug37Pl) →
      (BugInjection.Proofs.Computational.Tier1b.MutantStartup.codeAtomRelocsMatch
        secondary primary bug37Pl bug37Pl = true) →
      bug37RoReboundLoadedCtx ⊢ CodeAtomLoaded secondary bug37Pl :=
    fun _ _ hp hm => Entails.trans hp (codeAtomLoaded_transfer hm)
  unfold bug37RoLoadedCtxPlus
  exact dup_entails Entails.rfl
    (dup_entails
      (hxfer VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged
        VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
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
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (hxfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom _
        (by extract_loaded_ctx) (by decide))
    (dup_entails
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0Atom)
    (dup_entails
      (roData_of_merged LibsignalBinary.Generated.Protocol.cst16_off1c0Atom)
    (dup_entails
      (roData_of_merged
        CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_298Atom)
      (roData_of_merged CryptoVerification.BugInjection.MutantAtoms.str1_1_off0Atom))))))))))))))))))

private theorem bug37_core_plus_ok :
    bug37RoLoadedCtxPlus ⊢
      AnyBannerCoreLoaded bug37Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  dsimp only [AnyBannerCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx, CliLoadedCtx]
  extract_loaded_ctx

/-- Spatial projection of `AnyBannerCoreLoaded` (zero `CryptoLoadedCtx`). -/
theorem bug37_core_loaded_ok :
    bug37RoLoadedCtx ⊢
      AnyBannerCoreLoaded bug37Pl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus bug37_core_plus_ok

/-- Spatial projection of `PanicHookLoadedCtx`. -/
theorem bug37_panicHook_loaded_ok :
    bug37RoLoadedCtx ⊢ PanicHookLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `PanicHookExtraCtx`. -/
theorem bug37_panicHookExtra_loaded_ok :
    bug37RoLoadedCtx ⊢ PanicHookExtraCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `WireLoadedCtx`. -/
theorem bug37_wire_loaded_ok :
    bug37RoLoadedCtx ⊢ WireLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CodeAtomLoaded decodeVarintSlowAtom bug37Pl`. -/
theorem bug37_decodeVarintSlow_ok :
    bug37RoLoadedCtx ⊢ CodeAtomLoaded decodeVarintSlowAtom bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

private def Bug37CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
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

private theorem bug37_cliParse_plus_ok :
    bug37RoLoadedCtxPlus ⊢ CliParseLoadedCtx bug37Pl := by
  have hp : bug37RoLoadedCtxPlus ⊢ Bug37CliParsePrimaryCtx bug37Pl := by extract_loaded_ctx
  refine Entails.trans (dup_entails hp
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom))) ?_
  unfold Bug37CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

private theorem bug37_cliAll_plus_ok :
    bug37RoLoadedCtxPlus ⊢ CliAllLoadedCtx bug37Pl := by
  have hmc : bug37RoLoadedCtxPlus ⊢ CliMainCoreLoadedCtx bug37Pl := by extract_loaded_ctx
  have hfh : bug37RoLoadedCtxPlus ⊢ CliHrmFmtHelpersCtx bug37Pl := by extract_loaded_ctx
  have hsd : bug37RoLoadedCtxPlus ⊢ CliStoresDropLoadedCtx bug37Pl := by extract_loaded_ctx
  have hst : bug37RoLoadedCtxPlus ⊢ CliStoresLoadedCtx bug37Pl := by extract_loaded_ctx
  have hsp : bug37RoLoadedCtxPlus ⊢ CliSpqrSendLoadedCtx bug37Pl := by extract_loaded_ctx
  have hms : bug37RoLoadedCtxPlus ⊢
      MuslAllocDepsCtx bug37Pl ∗ CodeAtomLoaded memsetAtom bug37Pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom bug37Pl ∗
      MallocngExtCodeCtx bug37Pl ∗ CodeAtomLoaded init_have_lse_atomicsAtom bug37Pl ∗
      CodeAtomLoaded init_cpu_featuresAtom bug37Pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom bug37Pl := by extract_loaded_ctx
  unfold CliAllLoadedCtx
  exact dup_entails hmc (dup_entails hfh (dup_entails bug37_cliParse_plus_ok
    (dup_entails hsd (dup_entails hst (dup_entails hsp hms)))))

/-- Spatial projection of `CliAllLoadedCtx`. -/
theorem bug37_cliAll_loaded_ok :
    bug37RoLoadedCtx ⊢ CliAllLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus bug37_cliAll_plus_ok

/-- Spatial projection of `CliStoresDirPutCtx`. -/
theorem bug37_cliStoresDirPut_ok :
    bug37RoLoadedCtx ⊢ CliStoresDirPutCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliRatchetDecryptLoadedCtx`. -/
theorem bug37_cliRatchetDecrypt_loaded_ok :
    bug37RoLoadedCtx ⊢ CliRatchetDecryptLoadedCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `CliRuntimeFmtCtx`. -/
theorem bug37_cliRuntimeFmt_loaded_ok :
    bug37RoLoadedCtx ⊢ CliRuntimeFmtCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `tryDecryptWithStateAtom` (ratchet crate). -/
theorem bug37_tryDecryptAtom_ok :
    bug37RoLoadedCtx ⊢
      CodeAtomLoaded LibsignalBinary.Proofs.Cli.RatchetDefs.tryDecryptWithStateAtom bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCoreCtx`. -/
theorem bug37_protocolCore_ok :
    bug37RoLoadedCtx ⊢ ProtocolCoreCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolCodecsCoreCtx`. -/
theorem bug37_protocolCodecsCore_ok :
    bug37RoLoadedCtx ⊢ ProtocolCodecsCoreCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolSessionCtx`. -/
theorem bug37_protocolSession_ok :
    bug37RoLoadedCtx ⊢ ProtocolSessionCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolAllocDropCtx`. -/
theorem bug37_protocolAllocDrop_ok :
    bug37RoLoadedCtx ⊢ ProtocolAllocDropCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `ProtocolRatchetCoreCtx`. -/
theorem bug37_protocolRatchetCore_ok :
    bug37RoLoadedCtx ⊢ ProtocolRatchetCoreCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug37_protocolExtRo_plus_ok :
    bug37RoLoadedCtxPlus ⊢ ProtocolExtRoCtx bug37Pl :=
  protocolExtRoCtx_of_siblings bug37ProtocolPlacement2
    (by extract_loaded_ctx)
    (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)

/-- Spatial projection of `ProtocolMergedRoCtx`. -/
theorem bug37_protocolMergedRo_ok :
    bug37RoLoadedCtx ⊢ ProtocolMergedRoCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus
    (Entails.trans bug37_protocolExtRo_plus_ok (by unfold ProtocolExtRoCtx; sep_cancel))

private theorem bug37_protocolFindRecvChain_plus_ok :
    bug37RoLoadedCtxPlus ⊢ ProtocolFindRecvChainCtx bug37Pl := by
  have hmain : bug37RoLoadedCtxPlus ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom bug37Pl ∗
      CodeAtomLoaded LibsignalBinary.Generated.Protocol.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom bug37Pl := by
    extract_loaded_ctx
  have h38_raw : bug37RoLoadedCtxPlus ⊢
      RODataAtomLoaded
        CryptoVerification.BugInjection.MutantAtoms.libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off38Atom
        bug37Pl := by extract_loaded_ctx
  have h38 : bug37RoLoadedCtxPlus ⊢ ProtocolFindRecvChainCst8Ctx bug37Pl :=
    Entails.trans h38_raw
      (roDataAtomLoaded_to_findRecvChainCst8 (by decide) (by decide) (by decide) (by decide))
  refine Entails.trans (dup_entails hmain h38) ?_
  unfold ProtocolFindRecvChainCtx; sep_perm

/-- Spatial projection of `ProtocolFindRecvChainCtx`. -/
theorem bug37_protocolFindRecvChain_ok :
    bug37RoLoadedCtx ⊢ ProtocolFindRecvChainCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus bug37_protocolFindRecvChain_plus_ok

private theorem bug37_protocolFmtAndErrRo_plus_ok :
    bug37RoLoadedCtxPlus ⊢ ProtocolFmtAndErrRoCtx bug37Pl := by
  have hmain : bug37RoLoadedCtxPlus ⊢
      CodeAtomLoaded protocolAddressFmtAtom bug37Pl ∗
      CodeAtomLoaded deviceIdFmtAtom bug37Pl ∗
      CodeAtomLoaded nonZeroU8FmtAtom bug37Pl ∗
      CodeAtomLoaded coreStringFmtAtom bug37Pl ∗
      CodeAtomLoaded invalidSessionErrorFmtAtom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom bug37Pl ∗
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off10eAtom bug37Pl := by
    extract_loaded_ctx
  have h62 : bug37RoLoadedCtxPlus ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62Atom bug37Pl :=
    Entails.trans bug37_protocolExtRo_plus_ok (by unfold ProtocolExtRoCtx; sep_cancel)
  refine Entails.trans (dup_entails hmain h62) ?_
  unfold ProtocolFmtAndErrRoCtx; sep_perm

/-- Spatial projection of `ProtocolFmtAndErrRoCtx`. -/
theorem bug37_protocolFmtAndErrRo_ok :
    bug37RoLoadedCtx ⊢ ProtocolFmtAndErrRoCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus bug37_protocolFmtAndErrRo_plus_ok

/-- Spatial projection of `Bug37ConsumeMkCtx`. -/
theorem bug37_consumeMkCtx_ok :
    bug37RoLoadedCtx ⊢ Bug37ConsumeMkCtx bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

/-- Spatial projection of `subtle::black_box::<u8>` (`curve25519_dalek`). -/
theorem bug37_subtleBlackBoxDalek_ok :
    bug37RoLoadedCtx ⊢
      CodeAtomLoaded
        LibsignalBinary.Generated.Crypto.rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
        bug37Pl :=
  bug37RoLoadedCtx_eq ▸ Entails.trans bug37RoLoadedCtx_to_plus (by extract_loaded_ctx)

private theorem bug37_rodata_reloc_sym64 (vtAtom : ObjDataAtom) (off : Nat) (sym : String)
    (hok : AtomSep.ObjLink.checkRODataRelocs vtAtom = true := by decide)
    (hrel : relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom bug37Pl ⊢
      AtomSep.ptsToU64 (bug37Pl.atomAddr vtAtom.id + BitVec.ofNat 64 off) .discarded
        (bug37Pl.symAddr sym) := by
  have h := AtomSep.ObjLink.roDataAtomLoaded_extract_abs64 vtAtom bug37Pl off (.sym sym false) 0 hok hrel
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

private theorem bug37_storesVt_rebound_ok :
    bug37RoReboundLoadedCtx ⊢ StoresTraitVtablesLoaded bug37Pl := by
  have h34 : bug37RoReboundLoadedCtx ⊢ RODataAtomLoaded sessionStoreVtAtom bug37Pl := by extract_loaded_ctx
  have h35 : bug37RoReboundLoadedCtx ⊢ RODataAtomLoaded identityStoreVtAtom bug37Pl := by extract_loaded_ctx
  have h36 : bug37RoReboundLoadedCtx ⊢ RODataAtomLoaded preKeyStoreVtAtom bug37Pl := by extract_loaded_ctx
  have h37 : bug37RoReboundLoadedCtx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom bug37Pl := by extract_loaded_ctx
  have h38 : bug37RoReboundLoadedCtx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom bug37Pl := by extract_loaded_ctx
  have hbPure : bug37RoReboundLoadedCtx ⊢
      ⌜(bug37Pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
       (bug37Pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
       (bug37Pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
       (bug37Pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
       (bug37Pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
       (bug37Pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
       (bug37Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
       (bug37Pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
       (bug37Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
       (bug37Pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ :=
    AtomSep.pure_intro (by decide)
  unfold StoresTraitVtablesLoaded; dsimp only
  refine dup_entails hbPure ?_
  refine dup_entails (Entails.trans h34 (bug37_rodata_reloc_sym64 sessionStoreVtAtom 0x18 loadSessionSym)) ?_
  refine dup_entails (Entails.trans h34 (bug37_rodata_reloc_sym64 sessionStoreVtAtom 0x20 storeSessionSym)) ?_
  refine dup_entails (Entails.trans h35 (bug37_rodata_reloc_sym64 identityStoreVtAtom 0x18 getIdentityKeyPairSym)) ?_
  refine dup_entails (Entails.trans h35 (bug37_rodata_reloc_sym64 identityStoreVtAtom 0x20 getLocalRegistrationIdSym)) ?_
  refine dup_entails (Entails.trans h35 (bug37_rodata_reloc_sym64 identityStoreVtAtom 0x28 saveIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (bug37_rodata_reloc_sym64 identityStoreVtAtom 0x30 isTrustedIdentitySym)) ?_
  refine dup_entails (Entails.trans h35 (bug37_rodata_reloc_sym64 identityStoreVtAtom 0x38 getIdentitySym)) ?_
  refine dup_entails (Entails.trans h36 (bug37_rodata_reloc_sym64 preKeyStoreVtAtom 0x18 getPreKeySym)) ?_
  refine dup_entails (Entails.trans h36 (bug37_rodata_reloc_sym64 preKeyStoreVtAtom 0x28 removePreKeySym)) ?_
  refine dup_entails (Entails.trans h37 (bug37_rodata_reloc_sym64 signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym)) ?_
  refine dup_entails (Entails.trans h38 (bug37_rodata_reloc_sym64 kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym)) ?_
  exact Entails.trans h38 (bug37_rodata_reloc_sym64 kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)

/-- Spatial projection of `StoresTraitVtablesLoaded`. -/
theorem bug37_storesVt_ok :
    bug37RoLoadedCtx ⊢ StoresTraitVtablesLoaded bug37Pl :=
  bug37RoLoadedCtx_eq ▸ bug37_storesVt_rebound_ok

/-- Spatial projection of `LibsignalCliStaticWritable` from `bug37RoWritableInit`. -/
theorem bug37_writable_ok :
    bug37RoWritableInit ⊢ LibsignalCliStaticWritable bug37Pl := by
  rw [bug37RoWritableInit_eq]
  dsimp only [LibsignalCliStaticWritable,
    MuslRustWritableInit,
    LibsignalCliRustStdWritable,
    PanicHookWritableInit,
    CryptoWritableInit,
    SpqrWritableInit,
    CliWritableInit]
  extract_writable_init

end BugInjection.Proofs.Computational.NatTail.Bug37Carve
