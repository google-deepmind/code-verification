/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDirPath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDir1
import LibsignalBinary.Proofs.Cli.StoresDir2
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import ProofLib.ABI.FrameAuto

/-!
# `Synthetic/Bug16` Eager `Dir::put<String>` & `store_session::{closure#0}` Contracts

Proves the mutant `Dir::put<String>` contract (`bug16_dir_put_string_empty_ok`, `476` B,
performing eager `stores::path` + `libsignal_cli_io::write_file` before inserting into
`self.changed`) and lifts it through `SessionFiles::store_session::{closure#0}`
(`bug16_store_session_poll_ok`, `216` B) for `Synthetic/Bug16`
(`synthetic-exit1-eager-session-commit`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.StoreSession

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_add fdCredit fsEntries ValidRelFilePath cStringOfBytes updateFsEntries
  emp_sepConj sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ProtoSessionData SessionRecordRawOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.IoBase (writeFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  writeFileOkSpec writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes addressTextBytes CliAddressRef growOneDirEntrySym
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  rawVecGrowOneFreshSpec rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  ptsToU64_pair_eq reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  PATH_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS BoxedFuture32Ptr3Own PollReadyUnitResultOwn
  addressTextSpec addressTextSpec_frameX16 addressTextSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  sessionRecordSerializeSym sessionRecordSerializeSpec
  sessionRecordSerializeSpec_frameX16 sessionRecordSerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDirPath (
  DIR_PATH_PHYS dirPath4096Spec dirPath4096Spec_frameX16 dirPath4096Spec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirEntrySliceOwn DirOwn freeBlockNoRefundSpec
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_bind_framed reaches_forget_vecHdr24 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDir1 (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice reaches_forget_vec_tail
  ptsToUninit_48_split fold_dirOwn_nonempty dirEntrySliceOwn_append
  CsAboveX27 ofNat64_inj add1_ofNat64
)
open LibsignalBinary.Proofs.Cli.StoresDir2 (
  readSlice_leBytes64_pair leBytes128_word128_pair leBytes128_append64
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  ptsToU128_pair64 reaches_materialize_uninit
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (ptsTo_split40_qqw)
open CryptoVerification.BugInjection.MutantAtoms (
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtomId
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtomId
)

attribute [local simp]
  readSlice_leBytes64_pair leBytes128_word128_pair
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  dirPath4096Spec_frameX16 dirPath4096Spec_frameX30
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  addressTextSpec_frameX16 addressTextSpec_frameX30
  sessionRecordSerializeSpec_frameX16 sessionRecordSerializeSpec_frameX30

abbrev bug16DirPutStringAtom :=
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom

abbrev bug16StoreSessionPollAtom :=
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom

/-! ## 1. Mutant `Dir::put<String>` Contract (`changed = []`, Eager `write_file`) -/

/-- Physical memory budget for `Bug16`'s eager `Dir::put<String>` on an empty `Dir.changed`. -/
@[expose] def BUG16_DIR_PUT_PHYS : Nat := DIR_PATH_PHYS + mallocPhysCost 192

/-- Slot budget for `Bug16`'s eager `Dir::put<String>` on an empty `Dir.changed`. -/
@[expose] def BUG16_DIR_PUT_SLOTS : Nat := PATH_SLOTS + mallocSlotsCost 192

/-- Stack budget for `Bug16`'s eager `Dir::put<String>` (`128` B frame + `write_file` / `path`). -/
@[expose] def bug16DirPutStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  4432 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

/-- Pure path-validity predicate required by `Bug16`'s eager `write_file(path(dir, name), val)`. -/
@[expose] def Bug16WritePre (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (dirBytes nameBytes valBytes : List (BitVec 8)) : Prop :=
  let fullPath := pathBytes dirBytes nameBytes
  dirBytes.length ≠ 0 ∧
  dirBytes.length + 1 + nameBytes.length < 4096 ∧
  0#8 ∉ fullPath ∧
  valBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
  ValidRelFilePath (cStringOfBytes fullPath) ∧
  entries (normalizePath (cStringOfBytes fullPath)) ≠ some .dir ∧
  ancestorWalkErrno? { entries := entries } (cStringOfBytes fullPath) = none

/-- Updated filesystem entries after `Bug16`'s eager `write_file`. -/
@[expose] def bug16WriteEntries (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (dirBytes nameBytes valBytes : List (BitVec 8)) :
    Arm64.FsPath → Option Arm64.FsEntry :=
  updateFsEntries entries (normalizePath (cStringOfBytes (pathBytes dirBytes nameBytes)))
    (some (.file valBytes))

/-- `AbiSpec` for `Bug16`'s mutated `Dir::put<String>` when `changed = []` and `dirBytes ≠ []`:
writes `valBytes` to `pathBytes dirBytes nameBytes` immediately via `write_file` and appends
`(nameBytes, valBytes)` to `self.changed`. -/
@[expose] def bug16DirPutStringEmptySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (dqDir : Dfrac)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (dirBytes nameBytes valBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug16DirPutStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyStringPtr ∧ rb.x2 = valVecPtr ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      Bug16WritePre entries dirBytes nameBytes valBytes ∧
      BUG16_DIR_PUT_PHYS ≤ physAvail ∧ BUG16_DIR_PUT_SLOTS ≤ slotsAvail⌝ ∗
    ptsTo pathPtr dqDir dirBytes ∗
    DirOwn m.Block dirPtr pathPtr dirBytes.length .full [] ∗
    RustVecU8Own m.Block keyStringPtr .full nameBytes ∗
    RustVecU8Own m.Block valVecPtr .full valBytes ∗
    fdCredit 1 ∗
    fsEntries .full entries ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsTo pathPtr dqDir dirBytes ∗
    DirOwn m.Block dirPtr pathPtr dirBytes.length .full [(nameBytes, valBytes)] ∗
    ptsToUninit keyStringPtr 24 ∗
    ptsToUninit valVecPtr 24 ∗
    fdCredit 1 ∗
    fsEntries .full (bug16WriteEntries entries dirBytes nameBytes valBytes) ∗
    m.Heap (physAvail - BUG16_DIR_PUT_PHYS) (slotsAvail - BUG16_DIR_PUT_SLOTS)

#derive_abi_frames bug16DirPutStringEmptySpec

private theorem pathBytes_length (dirBytes nameBytes : List (BitVec 8)) :
    (pathBytes dirBytes nameBytes).length = dirBytes.length + 1 + nameBytes.length := by
  simp [pathBytes]; omega

private theorem csAboveX27_step {rb0 rb1 rb2 : MachineRegs}
    (h12 : CalleeSavedPreserved rb1 rb2) (h01 : CsAboveX27 rb0 rb1) : CsAboveX27 rb0 rb2 :=
  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
    x28_eq := h12.x28_eq.trans h01.x28_eq, x29_eq := rfl, sp_eq := rfl,
    d8_eq := h12.d8_eq.trans h01.d8_eq, d9_eq := h12.d9_eq.trans h01.d9_eq,
    d10_eq := h12.d10_eq.trans h01.d10_eq, d11_eq := h12.d11_eq.trans h01.d11_eq,
    d12_eq := h12.d12_eq.trans h01.d12_eq, d13_eq := h12.d13_eq.trans h01.d13_eq,
    d14_eq := h12.d14_eq.trans h01.d14_eq, d15_eq := h12.d15_eq.trans h01.d15_eq }

private theorem bug16_put_append_at_120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug16DirPutStringAtom pl)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 rb : MachineRegs)
    (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64)
    (pathLen keyCap newCap : Nat) (nameBytes valBytes : List (BitVec 8))
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64)
    (hkLe : nameBytes.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (hcap_ge : 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0)
    (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = keyBuf) (hx20 : rb.x20 = BitVec.ofNat 64 keyCap)
    (hx21 : rb.x21 = valVecPtr) (hx22 : rb.x22 = dirPtr)
    (hx23 : rb.x23 = BitVec.ofNat 64 nameBytes.length)
    (hx24 : rb.x24 = 0#64) (hx25 : rb.x25 = newBuf) (_hcs : CsAboveX27 rb0 rb) :
    ReachesAt onExit (pl.atomAddr bug16DirPutStringAtom.id + 0x120#64)
      (pl.atomAddr bug16DirPutStringAtom.id + 0x148#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
        ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dirPtr + 8#64) .full newBuf ∗
        ptsToU64 (dirPtr + 16#64) .full 0#64 ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
        ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        ptsToUninit newBuf (48 * newCap) ∗
        m.Block newBuf (48 * newCap) ∗
        ptsTo keyBuf .full nameBytes ∗ VecU8Tail m.Block keyCap keyBuf .full nameBytes ∗
        RustVecU8Own m.Block valVecPtr .full valBytes)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ CsAboveX27 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗
        DirOwn m.Block dirPtr pathPtr pathLen .full [(nameBytes, valBytes)] ∗
        ptsToUninit valVecPtr 24) := by
  unfold ReachesAt
  have hr : rb =
      { rb with
        sp := spFrame, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap, x21 := valVecPtr,
        x22 := dirPtr, x23 := BitVec.ofNat 64 nameBytes.length, x24 := 0#64, x25 := newBuf } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  rw [hr, show 48 * newCap = 48 + 48 * (newCap - 1) by omega,
    ptsToUninit_add (addr := newBuf) (m := 48) (by omega),
    show newBuf + BitVec.ofNat 64 48 = newBuf + 48#64 from rfl,
    ptsToUninit_48_split newBuf]
  sep_rw [rustVecU8Own_open_slice m.Block valVecPtr .full valBytes]
  sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
  sym_steps to 0x148
  rw [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq newBuf (BitVec.ofNat 64 keyCap) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (newBuf + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
  rw [show newBuf + 40#64 = (newBuf + 24#64) + 16#64 by bv_omega]
  have hnew24_bnd : (newBuf + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  sep_rw [rustVecU8Own_close_slice m.Block (by omega : newBuf.toNat + 24 ≤ 2 ^ 64)
    hkLe hk63 hkNe0 hkCapBnd]
  sep_rw [rustVecU8Own_close_slice m.Block hnew24_bnd hvalLe hval63 hvalNe0 hvalCapBnd]
  refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (show (RustVecU8Own m.Block newBuf .full nameBytes ∗
      RustVecU8Own m.Block (newBuf + 24#64) .full valBytes) =
      DirEntrySliceOwn m.Block newBuf .full [(nameBytes, valBytes)] by simp [DirEntrySliceOwn])]
  have hfold := fold_dirOwn_nonempty m.Block (dirPtr := dirPtr) (pathPtr := pathPtr)
    (bufPtr := newBuf) (pathLen := pathLen) (cap := newCap)
    (changed := [(nameBytes, valBytes)])
    hdir40 (by simpa using hcap_ge) (by omega) h48_new63 (by omega) hnewNe hnewAl8 hnewBnd
  simp only [List.length_singleton, Nat.mul_one] at hfold
  rw [show 48 * newCap = 48 + 48 * (newCap - 1) by omega] at hfold
  sep_rw [hfold]
  sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

set_option maxHeartbeats 400000 in
/-- Verifies `Bug16`'s mutated `Dir::put<String>` on `changed = []` and non-empty `dirBytes`. -/
theorem bug16_dir_put_string_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (dqDir : Dfrac)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (dirBytes nameBytes valBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug16DirPutStringAtom pl)
    (hven4c : pl.veneerAt bug16DirPutStringAtom.id 0x4c = none)
    (hven60 : pl.veneerAt bug16DirPutStringAtom.id 0x60 = none)
    (hven74 : pl.veneerAt bug16DirPutStringAtom.id 0x74 = none)
    (hven1d0 : pl.veneerAt bug16DirPutStringAtom.id 0x1d0 = none)
    (hpath : ∀ sretPtr namePtr pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtomId) ctx
        (dirPath4096Spec m sretPtr pathPtr namePtr dqDir .full dirBytes nameBytes pa sa))
    (hwrite : ∀ pPtr bPtr,
      AbiCallOk onExit (pl.symAddr writeFileSym) ctx
        (writeFileOkSpec pPtr bPtr .full .full entries (pathBytes dirBytes nameBytes) valBytes))
    (hfree : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 pa sa m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug16DirPutStringAtom.id) ctx
      (bug16DirPutStringEmptySpec m dirPtr pathPtr keyStringPtr valVecPtr dqDir
        entries dirBytes nameBytes valBytes physAvail slotsAvail) := by
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let remStack := 4304 + maxSt
  have hst_eq : bug16DirPutStackNeed m = 128 + remStack := by
    dsimp +zetaDelta only [bug16DirPutStackNeed, remStack, maxSt]; omega
  have hst_eq2 : remStack + 128 = bug16DirPutStackNeed m := by
    dsimp +zetaDelta only [bug16DirPutStackNeed, remStack, maxSt]; omega
  have hpath_st : 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ remStack := by
    have h1 : m.mallocStackNeed ≤ maxSt :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)
    have h2 : m.reallocStackNeed ≤ maxSt :=
      Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
    have h3 : 64 ≤ maxSt := Nat.le_max_left 64 _
    have hm : Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ maxSt :=
      Nat.max_le.mpr ⟨h3, Nat.max_le.mpr ⟨h1, h2⟩⟩
    dsimp +zetaDelta only [remStack]; omega
  have hwrite_st : 4304 ≤ remStack := by dsimp +zetaDelta only [remStack]; omega
  have hfree_st : m.freeStackNeed ≤ remStack := by
    dsimp +zetaDelta only [remStack, maxSt]
    have hf : m.freeStackNeed ≤ maxSt :=
      Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
    omega
  have hgrow_st : 112 + m.mallocStackNeed ≤ remStack := by
    dsimp +zetaDelta only [remStack, maxSt]
    have hm : m.mallocStackNeed ≤ maxSt :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)
    omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug16DirPutStringEmptySpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hpathBnd, hwp, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2
  rcases hwp with ⟨hdirNe, hlt4096, hnoNul, hvalMax, hvalidPath, hnotDir, hanc⟩
  rw [hst_eq]
  sep_rw [Entails.of_eq (by unfold DirOwn; rfl :
    DirOwn m.Block rb0.x0 pathPtr dirBytes.length .full [] = _)]
  simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, ↓reduceIte]
  sym_open_inv as ⟨cap, bufPtr, hdir40, _, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  sep_rw [rustVecU8Own_open_slice m.Block rb0.x1 .full nameBytes]
  sym_open_inv as ⟨keyCap, keyBuf, _, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x1 (BitVec.ofNat 64 keyCap) keyBuf)]
  sym_stack_alloc 128; let spFrame := rb0.sp - 128#64
  have hsp_al : spFrame.toNat % 16 = 0 := by
    dsimp +zetaDelta only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 128) % 16 = 0; omega
  have hspF_bnd : spFrame.toNat + 128 ≤ 2 ^ 64 := by
    dsimp +zetaDelta only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb0.sp.toNat; omega)]
    have := rb0.sp.isLt; change _ - 128 + 128 ≤ _; omega
  have hdir_ne0 : (BitVec.ofNat 64 dirBytes.length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz
    exact hdirNe ((ofNat64_eq_zero_iff (by omega)).mp hz)
  sym_steps to 0x4c
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x1 (BitVec.ofNat 64 keyCap) keyBuf).symm]
  refine reaches_forget_vecHdr24 rb0.x1 _ _ _ (by sep_frame; exact Entails.rfl) ?_
  have hsp8_bnd : (spFrame + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spFrame.toNat + 8 < _; omega)]
    change spFrame.toNat + 8 + 24 ≤ _; omega
  have hpath_phys : DIR_PATH_PHYS ≤ physAvail := by
    dsimp only [BUG16_DIR_PUT_PHYS] at hphys; omega
  have hpath_slots : PATH_SLOTS ≤ slotsAvail := by
    dsimp only [BUG16_DIR_PUT_SLOTS] at hslots; omega
  sym_call (hpath (spFrame + 8#64) keyBuf physAvail slotsAvail)
  have hcs1 : CsAboveX27 rb0 _ :=
    csAboveX27_step ‹CalleeSavedPreserved _ _› (by prove_dir_cs)
  revert hcs1; clear ‹CalleeSavedPreserved _ _›; intro hcs1
  sep_rw [rustVecU8Own_open_slice m.Block (spFrame + 8#64) .full (pathBytes dirBytes nameBytes)]
  sym_open_inv as ⟨pCap, pBuf, _, hpLe, hp63, hpNe0, hpCapBnd, hpSliceBnd⟩
  sep_rw [rustVecU8Own_open_slice m.Block rb0.x2 .full valBytes]
  sym_open_inv as ⟨valCap, valBuf, hval24, hvalLe, hval63, hvalNe0, hvalCapBnd, hvalSliceBnd⟩
  rw [show (spFrame + 8#64) + 8#64 = spFrame + 16#64 by bv_omega,
    show (spFrame + 8#64) + 16#64 = spFrame + 24#64 by bv_omega]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64) pBuf
    (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length))]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x2 + 8#64) valBuf
    (BitVec.ofNat 64 valBytes.length))]
  sym_steps to 0x60
  have hfp_len : (pathBytes dirBytes nameBytes).length < 4096 := by
    rw [pathBytes_length]; exact hlt4096
  sym_call (hwrite pBuf valBuf)
  have hcs2 : CsAboveX27 rb0 _ :=
    csAboveX27_step ‹CalleeSavedPreserved _ _› (by dsimp only [CsAboveX27] at hcs1 ⊢; prove_dir_cs)
  revert hcs2; clear hcs1 ‹CalleeSavedPreserved _ _›; intro hcs2
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x2 + 8#64) valBuf
    (BitVec.ofNat 64 valBytes.length)).symm]
  rw [show (rb0.x2 + 8#64) + 8#64 = rb0.x2 + 16#64 by bv_omega]
  sep_rw [rustVecU8Own_close_slice m.Block hval24 hvalLe hval63 hvalNe0 hvalCapBnd]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64) pBuf
    (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)).symm]
  rw [show (spFrame + 16#64) + 8#64 = spFrame + 24#64 by bv_omega]
  refine reaches_forget_vecHdr24 (spFrame + 8#64) _ _ _ (by
    rw [show (spFrame + 8#64) + 8#64 = spFrame + 16#64 by bv_omega,
      show (spFrame + 8#64) + 16#64 = spFrame + 24#64 by bv_omega]
    sep_frame; exact Entails.rfl) ?_
  have hpCap_ne : pCap ≠ 0 := by
    have hpos : 0 < (pathBytes dirBytes nameBytes).length := by rw [pathBytes_length]; omega
    omega
  have hpCap_ne0 : (BitVec.ofNat 64 pCap == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz
    exact hpCap_ne ((ofNat64_eq_zero_iff (by omega)).mp hz)
  refine reaches_forget_vec_tail hpCap_ne hpLe (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x74
  sym_call (hfree pBuf pCap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS))
  have hcs123 : CsAboveX27 rb0 _ :=
    csAboveX27_step ‹CalleeSavedPreserved _ _› (by dsimp only [CsAboveX27] at hcs2 ⊢; prove_dir_cs)
  revert hcs123; clear hcs2 ‹CalleeSavedPreserved _ _›; intro hcs123
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr 0#64)]
  sym_steps to 0x114
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr 0#64).symm]
  rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
  by_cases hcap0 : cap = 0
  · subst hcap0; simp only [↓reduceIte]
    sym_steps to 0x1d0
    have hp192 : mallocPhysCost 192 ≤ physAvail - DIR_PATH_PHYS := by
      dsimp only [BUG16_DIR_PUT_PHYS] at hphys; omega
    have hs192 : mallocSlotsCost 192 ≤ slotsAvail - PATH_SLOTS := by
      dsimp only [BUG16_DIR_PUT_SLOTS] at hslots; omega
    sym_call (hgrowFresh rb0.x0 bufPtr (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS))
    have hcs1234 : CsAboveX27 rb0 _ :=
      csAboveX27_step ‹CalleeSavedPreserved _ _› (by dsimp only [CsAboveX27] at hcs123 ⊢; prove_dir_cs)
    revert hcs1234; clear hcs123 ‹CalleeSavedPreserved _ _›; intro hcs1234
    sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩
    sym_steps to 0x120; sym_bind_regs rb120
    have hp_eq : physAvail - DIR_PATH_PHYS - mallocPhysCost (48 * 4) =
        physAvail - BUG16_DIR_PUT_PHYS := by
      change physAvail - DIR_PATH_PHYS - mallocPhysCost 192 = _
      dsimp only [BUG16_DIR_PUT_PHYS]; omega
    have hs_eq : slotsAvail - PATH_SLOTS - mallocSlotsCost (48 * 4) =
        slotsAvail - BUG16_DIR_PUT_SLOTS := by
      change slotsAvail - PATH_SLOTS - mallocSlotsCost 192 = _
      dsimp only [BUG16_DIR_PUT_SLOTS]; omega
    rw [hp_eq, hs_eq]
    have happ := bug16_put_append_at_120 m hcode spFrame remStack hsp_al rb0 rb120
      rb0.x0 pathPtr rb0.x2 keyBuf newBuf dirBytes.length keyCap 4 nameBytes valBytes
      hdir40 hkLe hk63 hkNe0 hkCapBnd (by decide) (by decide) hnewNe (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rb120]; prove_dir_cs)
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_
    sym_open_inv as ⟨rb148, hsp148, hcs148⟩
    have hr148 : rb148 = { rb148 with sp := rb0.sp - 128#64 } := by
      (try dsimp +zetaDelta only [spFrame] at hsp148); cases rb148; subst hsp148; rfl
    (try dsimp +zetaDelta only [spFrame]); rw [hr148]
    sym_steps to 0x164; sym_stack_free
    (try rw [hst_eq]); (try rw [hst_eq2])
    unpack_dir_cs hcs148; sym_ret
    change 128 + (4304 + Nat.max 64 (Nat.max m.mallocStackNeed
      (Nat.max m.reallocStackNeed m.freeStackNeed))) ≤ bug16DirPutStackNeed m
    dsimp only [bug16DirPutStackNeed]; omega
  · simp only [hcap0, ↓reduceIte,
      show DirEntrySliceOwn m.Block bufPtr .full [] = emp from rfl, emp_sepConj]
    have hcap_ne0 : (0#64 == BitVec.ofNat 64 cap) = false := by
      rw [Bool.eq_false_iff]; intro hz
      exact hcap0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr (beq_iff_eq.mp hz).symm))
    sym_steps to 0x120; sym_bind_regs rb120
    have hp_m : physAvail - BUG16_DIR_PUT_PHYS ≤ physAvail - DIR_PATH_PHYS := by
      dsimp only [BUG16_DIR_PUT_PHYS]; omega
    have hs_m : slotsAvail - BUG16_DIR_PUT_SLOTS ≤ slotsAvail - PATH_SLOTS := by
      dsimp only [BUG16_DIR_PUT_SLOTS]; omega
    sep_rw [m.Heap_mono hp_m hs_m]
    have happ := bug16_put_append_at_120 m hcode spFrame remStack hsp_al rb0 rb120
      rb0.x0 pathPtr rb0.x2 keyBuf bufPtr dirBytes.length keyCap cap nameBytes valBytes
      hdir40 hkLe hk63 hkNe0 hkCapBnd (by omega) h48cap63 hbufNe hbufAl8 hbufBnd
      rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rb120]; prove_dir_cs)
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_
    sym_open_inv as ⟨rb148, hsp148, hcs148⟩
    have hr148 : rb148 = { rb148 with sp := rb0.sp - 128#64 } := by
      (try dsimp +zetaDelta only [spFrame] at hsp148); cases rb148; subst hsp148; rfl
    (try dsimp +zetaDelta only [spFrame]); rw [hr148]
    sym_steps to 0x164; sym_stack_free
    (try rw [hst_eq]); (try rw [hst_eq2])
    unpack_dir_cs hcs148; sym_ret
    change 128 + (4304 + Nat.max 64 (Nat.max m.mallocStackNeed
      (Nat.max m.reallocStackNeed m.freeStackNeed))) ≤ bug16DirPutStackNeed m
    dsimp only [bug16DirPutStackNeed]; omega

/-! ## 2. `SessionFiles::store_session::{closure#0}` Poll Contract (`Bug16`, `changed = []`) -/

/-- Physical memory budget for `Bug16`'s eager `store_session::{closure#0}` on `changed = []`. -/
@[expose] def bug16StoreSessionPhys (codecPhys : Nat) : Nat :=
  ADDR_TEXT_PHYS + codecPhys + BUG16_DIR_PUT_PHYS

/-- Slot budget for `Bug16`'s eager `store_session::{closure#0}` on `changed = []`. -/
@[expose] def bug16StoreSessionSlots (codecSlots : Nat) : Nat :=
  ADDR_TEXT_SLOTS + codecSlots + BUG16_DIR_PUT_SLOTS

/-- Stack budget for `Bug16`'s `store_session::{closure#0}` (`208` B frame + serialize/put). -/
@[expose] def bug16StoreSessionStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32976 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

/-- `AbiSpec` for `Bug16`'s `SessionFiles::store_session::{closure#0}` on `changed = []` when
`sessEnc prev curr = some serBytes`: writes `"<dir>/<name>.<devId>"` immediately to disk and
returns `Poll::Ready(Ok(()))`. -/
@[expose] def bug16StoreSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr : BitVec 64)
    (dqDir dqAddr dqRec : Dfrac)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (dirBytes nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (serBytes : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := bug16StoreSessionStackNeed m
  pre := fun rb =>
    let addrTxt := addressTextBytes nameBytes devId
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      nameBytes.length ≤ 8180 ∧ sessSerBounded prev curr ∧
      sessEnc prev curr = some serBytes ∧
      Bug16WritePre entries dirBytes addrTxt serBytes ∧
      bug16StoreSessionPhys codecPhys ≤ physAvail ∧
      bug16StoreSessionSlots codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    ptsTo pathPtr dqDir dirBytes ∗
    BoxedFuture32Ptr3Own m.Block pinBoxPtr selfPtr addrPtr recPtr 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length .full [] ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    fdCredit 1 ∗
    fsEntries .full entries ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let addrTxt := addressTextBytes nameBytes devId
    ptsTo pathPtr dqDir dirBytes ∗
    PollReadyUnitResultOwn m.Block sretPtr true ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length .full [(addrTxt, serBytes)] ∗
    BoxedFuture32Ptr3Own m.Block pinBoxPtr selfPtr addrPtr recPtr 1#8 ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    fdCredit 1 ∗
    fsEntries .full (bug16WriteEntries entries dirBytes addrTxt serBytes) ∗
    m.Heap (physAvail - bug16StoreSessionPhys codecPhys)
      (slotsAvail - bug16StoreSessionSlots codecSlots)

#derive_abi_frames bug16StoreSessionPollSpec

set_option maxHeartbeats 400000 in
/-- Verifies `Bug16`'s `SessionFiles::store_session::{closure#0}` (`216` B) on `changed = []`
with `sessEnc prev curr = some serBytes`, threading the eager `write_file` update into
`fsEntries .full (bug16WriteEntries ...)`. -/
theorem bug16_store_session_poll_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {codecPhys codecSlots : Nat}
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr : BitVec 64)
    (dqDir dqAddr dqRec : Dfrac)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (dirBytes nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug16StoreSessionPollAtom pl)
    (hven2c : pl.veneerAt bug16StoreSessionPollAtom.id 0x2c = none)
    (hven38 : pl.veneerAt bug16StoreSessionPollAtom.id 0x38 = none)
    (hven64 : pl.veneerAt bug16StoreSessionPollAtom.id 0x64 = none)
    (haddr : ∀ srPtr pa sa,
      AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtomId) ctx
        (addressTextSpec m srPtr addrPtr dqAddr nameBytes devId pa sa))
    (hser : ∀ srPtr pa sa,
      AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
        (sessionRecordSerializeSpec m sessEnc sessSerBounded srPtr recPtr dqRec prev curr
          pa sa codecPhys codecSlots))
    (hput : ∀ kPtr vPtr pa sa,
      AbiCallOk onExit (pl.atomAddr bug16DirPutStringAtom.id) ctx
        (bug16DirPutStringEmptySpec m selfPtr pathPtr kPtr vPtr dqDir
          entries dirBytes (addressTextBytes nameBytes devId) serBytes pa sa)) :
    AbiCallOk onExit (pl.atomAddr bug16StoreSessionPollAtom.id) ctx
      (bug16StoreSessionPollSpec m sessEnc sessSerBounded sretPtr pinBoxPtr selfPtr pathPtr
        addrPtr recPtr dqDir dqAddr dqRec entries dirBytes nameBytes devId prev curr serBytes
        physAvail slotsAvail codecPhys codecSlots) := by
  have hst_put : bug16DirPutStackNeed m ≤
      32976 + Nat.max 64 (m.mallocStackNeed.max (m.reallocStackNeed.max m.freeStackNeed)) - 208 := by
    dsimp only [bug16DirPutStackNeed]; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [bug16StoreSessionPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpathBnd, hnm, hssb, henc, hwp, hphys, hslots⟩
  subst hx8 hx0
  unfold BoxedFuture32Ptr3Own; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  dsimp only [bug16StoreSessionStackNeed]
  sym_stack_alloc 208; sym_steps
  have hspF_bnd : (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    have := rb.sp.isLt; change _ - 208 + 208 ≤ _; omega
  have hat_pre : (rb.sp - 208#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      ADDR_TEXT_PHYS ≤ physAvail ∧ ADDR_TEXT_SLOTS ≤ slotsAvail := by
    refine ⟨?_, hnm, ?_, ?_⟩
    · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 208#64).toNat + 8 < _; omega)]
      change (rb.sp - 208#64).toNat + 8 + 24 ≤ _; omega
    · dsimp only [bug16StoreSessionPhys] at hphys; omega
    · dsimp only [bug16StoreSessionSlots] at hslots; omega
  sym_call (haddr (rb.sp - 208#64 + 8#64) physAvail slotsAvail)
  sym_steps
  let p1 := physAvail - ADDR_TEXT_PHYS; let s1 := slotsAvail - ADDR_TEXT_SLOTS
  have hser_pre : (rb.sp - 208#64 + 64#64).toNat + 48 ≤ 2 ^ 64 ∧ sessSerBounded prev curr ∧
      codecPhys ≤ p1 ∧ codecSlots ≤ s1 := by
    refine ⟨?_, hssb, ?_, ?_⟩
    · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 208#64).toNat + 64 < _; omega)]
      change (rb.sp - 208#64).toNat + 64 + 48 ≤ _; omega
    · dsimp only [p1, bug16StoreSessionPhys] at hphys ⊢; omega
    · dsimp only [s1, bug16StoreSessionSlots] at hslots ⊢; omega
  sym_call (hser (rb.sp - 208#64 + 64#64) p1 s1)
  sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  let p2 := p1 - codecPhys; let s2 := s1 - codecSlots
  refine Reaches.mono_pre (by
    sep_rw [m.Heap_mono (phys' := p2) (slots' := s2) hpaS hsaS]; exact Entails.rfl) ?_
  rw [henc]; dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, hpad16⟩
  rw [show rb.sp - 208#64 + 64#64 + 8#64 = rb.sp - 208#64 + 72#64 by bv_omega]
  refine Reaches.mono_pre (by
    have hv : RustVecU8Own m.Block (rb.sp - 208#64 + 72#64) .full serBytes ⊢
        ∃ₛ capS bufS, ⌜(rb.sp - 208#64 + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ serBytes.length ≤ capS ∧
          capS < 2 ^ 63 ∧ bufS ≠ 0#64 ∧ bufS.toNat + capS ≤ 2 ^ 64⌝ ∗
        ptsToU128 (rb.sp - 208#64 + 72#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
        ptsToU64 (rb.sp - 208#64 + 88#64) .full (BitVec.ofNat 64 serBytes.length) ∗
        (if capS = 0 then emp else ptsTo bufS .full serBytes ∗
          (ptsToUninit (bufS + BitVec.ofNat 64 serBytes.length) (capS - serBytes.length) ∗
            m.Block bufS capS)) := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      apply sepExists_elim; intro c; apply sepExists_elim; intro b
      apply pure_sepConj_elim_left; intro hp
      apply Entails.trans _ (sepExists_intro _ c); apply Entails.trans _ (sepExists_intro _ b)
      rw [ptsToU128_pair64, show (rb.sp - 208#64 + 72#64) + 8#64 = rb.sp - 208#64 + 80#64 by bv_omega,
        show (rb.sp - 208#64 + 72#64) + 16#64 = rb.sp - 208#64 + 88#64 by bv_omega]
      exact pure_sepConj_intro_left hp (by sep_perm)
    sep_rw [hv]; exact Entails.rfl) ?_
  sym_open_inv as ⟨capS, bufS, _, hleS, h63S, hneS, hbufS⟩; sym_steps
  refine Reaches.mono_pre (by
    have hv2 : (ptsToU128 (rb.sp - 208#64 + 32#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
        ptsToU64 (rb.sp - 208#64 + 48#64) .full (BitVec.ofNat 64 serBytes.length) ∗
        (if capS = 0 then emp else ptsTo bufS .full serBytes ∗
          (ptsToUninit (bufS + BitVec.ofNat 64 serBytes.length) (capS - serBytes.length) ∗
            m.Block bufS capS))) ⊢
        RustVecU8Own m.Block (rb.sp - 208#64 + 32#64) .full serBytes := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      apply Entails.trans _ (sepExists_intro _ capS); apply Entails.trans _ (sepExists_intro _ bufS)
      have hb32 : (rb.sp - 208#64 + 32#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 208#64).toNat + 32 < _; omega)]
        change (rb.sp - 208#64).toNat + 32 + 24 ≤ _; omega
      rw [ptsToU128_pair64, show (rb.sp - 208#64 + 32#64) + 8#64 = rb.sp - 208#64 + 40#64 by bv_omega,
        show (rb.sp - 208#64 + 32#64) + 16#64 = rb.sp - 208#64 + 48#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨hb32, hleS, h63S, hneS, hbufS⟩ (by sep_perm)
    sep_rw [hv2]; exact Entails.rfl) ?_
  have hput_pre : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      Bug16WritePre entries dirBytes (addressTextBytes nameBytes devId) serBytes ∧
      BUG16_DIR_PUT_PHYS ≤ p2 ∧ BUG16_DIR_PUT_SLOTS ≤ s2 := by
    refine ⟨hpathBnd, hwp, ?_, ?_⟩
    · dsimp only [p2, p1, bug16StoreSessionPhys] at hphys ⊢; omega
    · dsimp only [s2, s1, bug16StoreSessionSlots] at hslots ⊢; omega
  sym_call (hput (rb.sp - 208#64 + 8#64) (rb.sp - 208#64 + 32#64) p2 s2)
  sym_steps
  refine reaches_materialize_uninit (rb.sp - 208#64 + 112#64) 40
    (by sep_frame; exact Entails.rfl) fun t40 ht40 => ?_
  rw [ptsTo_split40_qqw (rb.sp - 208#64 + 112#64) ht40,
    show (rb.sp - 208#64 + 112#64) + 16#64 = rb.sp - 208#64 + 128#64 by bv_omega,
    show (rb.sp - 208#64 + 112#64) + 32#64 = rb.sp - 208#64 + 144#64 by bv_omega]
  sym_steps; sym_stack_free
  refine Reaches.mono_pre (by
    have hunit : (ptsTo rb.x8 .full (leBytes64 resultOkNeg2Word) ∗
        ptsTo (rb.x8 + 8#64) .full (leBytes128 (word128OfBytesLE t40 0)) ∗
        ptsTo (rb.x8 + 8#64 + 16#64) .full (leBytes128 (word128OfBytesLE (t40.drop 16) 0)) ∗
        ptsTo (rb.x8 + 40#64) .full (leBytes64 (word64OfBytesLE (t40.drop 32) 0))) ⊢
        PollReadyUnitResultOwn m.Block rb.x8 true := by
      rw [show rb.x8 + 40#64 = (rb.x8 + 8#64) + 32#64 by bv_omega]
      have hqqw := (ptsTo_split40_qqw (rb.x8 + 8#64) ht40).symm
      unfold ptsToU128 ptsToU64 at hqqw; sep_rw [hqqw]
      unfold PollReadyUnitResultOwn; simp only [↓reduceIte]; unfold ptsToU64
      apply Entails.trans _ (sepExists_intro _ t40)
      exact pure_sepConj_intro_left ⟨hsret, ht40⟩ (by sep_perm)
    have hp_eq : p2 - BUG16_DIR_PUT_PHYS = physAvail - bug16StoreSessionPhys codecPhys := by
      dsimp only [p2, p1, bug16StoreSessionPhys]; omega
    have hs_eq : s2 - BUG16_DIR_PUT_SLOTS = slotsAvail - bug16StoreSessionSlots codecSlots := by
      dsimp only [s2, s1, bug16StoreSessionSlots]; omega
    rw [hp_eq, hs_eq]; sep_rw [hunit]; exact Entails.rfl) ?_
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

end BugInjection.Proofs.Computational.Bug16.StoreSession
