/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.Atoms
public import ProofLib.X86.Logic.SepProp
public import ProofLib.Core.ObjUnitCore
public import ProofLib.Core.Process.ElfInitWorldCore
import ProofLib.Core.Object.ElfSliceRelocCore

/-!
# x86-64 Per-Atom Separation-Logic Predicates & `memPool` Realization (`ProofLib.X86.Object.ObjUnit`)

- **Layer / Role**: Untrusted x86-64 object-linking separation-logic foundation
  (`ProofLib.X86.Object`, instantiating `ProofLib.Core.ObjUnitCore`,
  `ProofLib.Object.PlacementTransportCore`, and `ProofLib.Process.ElfInitWorldCore` on
  `X86.SepProp` and `X86.ObjLink.x86RelocArch` with zero `Iris` or `Arm64` imports).
- **Purpose & Key Exports**:
  1. `IpmLogic X86.SepProp` (`instIpmLogicX86`) and `ElfInitWorldCore.ElfInitWorldOps X86.SepProp`
     (`x86WorldOps`).
  2. Per-atom predicates (`CodeAtomLoaded`, `RODataAtomLoaded`, `RWDataAtomInit`,
     `BssDataAtomInit`, `GotSlotFrozen`) with `X86.SepPersistent` / `IsPersistent` instances and
     transport / dead-symbol-masking lemmas.
  3. `memPool` realization theorems (`CodeAtomLoaded.of_phdrAndRealizes`,
     `CodeAtomLoaded.of_checkPhdrSlice`, `RODataAtomLoaded.of_checkPhdrSlice_pure`,
     `RODataAtomLoaded.of_checkPhdrSlice`, `RODataAtomLoaded.of_phdrRw_freeze`,
     `RWDataAtomInit.of_phdrAndRealizes`, `BssDataAtomInit.of_checkPhdrBss`,
     `BssDataAtomInit.of_rwDataAtomInit`, `GotSlotFrozen.of_phdr_ro`, `GotSlotFrozen.of_phdr_rw`).
  4. Subslice & byte-extraction lemmas for x86-64 code and read-only data atoms
     (`codeAtomLoaded_subslice`, `codeAtomLoaded_bytes_noReloc`, `codeAtomLoaded_pc32_bytes`,
     `codeAtomLoaded_plt32_bytes`, `roDataAtomLoaded_extract_slice`, `roDataAtomLoaded_read_byte`).
-/

set_option autoImplicit false

public section

namespace X86.ObjLink

open AsmCore AsmCore.Process AtomSep AtomSep.IPM ElfInitWorldCore
open X86
open scoped X86.SepNotation

/-! ## 1. `IpmLogic X86.SepProp` & `ElfInitWorldOps X86.SepProp` -/

/-- `IpmLogic` instance for sealed x86-64 `X86.SepProp`. -/
@[reducible, default_instance low] instance instIpmLogicX86 : IpmLogic X86.SepProp where
  Entails := X86.Entails
  emp := X86.emp
  pure := X86.pure
  sepConj := X86.sepConj
  sepImp := X86.sepImp
  sepAnd := X86.sepAnd
  sepOr := X86.sepOr
  pers := X86.pers
  bupd := X86.bupd
  sepExistsT := fun Φ => X86.sepExists Φ
  sepForallT := fun Φ => X86.sepForall Φ
  Persistent := X86.SepPersistent
  ptsTo := X86.ptsTo
  ptsToUninit := X86.ptsToUninit
  entails_refl := X86.Entails.refl
  entails_trans := X86.Entails.trans
  entails_antisymm := X86.Entails.antisymm
  sepConj_assoc := X86.sepConj_assoc
  sepConj_comm := X86.sepConj_comm
  emp_sepConj := X86.emp_sepConj
  sepConj_mono := X86.sepConj_mono
  sepConj_elim_left := X86.sepConj_elim_left
  pure_true := X86.pure_true
  pure_intro := X86.pure_intro
  pure_elim := X86.pure_elim
  pure_sepConj_elim_left := X86.pure_sepConj_elim_left
  pure_sepConj_intro_left := X86.pure_sepConj_intro_left
  assert_pure_left := X86.assert_pure_left
  sepImp_intro := X86.sepImp_intro
  sepImp_elim := X86.sepImp_elim
  sepAnd_intro := X86.sepAnd_intro
  sepAnd_elim_left := X86.sepAnd_elim_left
  sepAnd_elim_right := X86.sepAnd_elim_right
  sepOr_intro_left := X86.sepOr_intro_left
  sepOr_intro_right := X86.sepOr_intro_right
  sepOr_elim := X86.sepOr_elim
  sepOr_sepConj_left := X86.sepOr_sepConj_left
  sepOr_sepConj_right := X86.sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => X86.sepExists_intro Φ x
  sepExistsT_elim := fun h => X86.sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => X86.sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => X86.sepForall_intro h
  sepForallT_elim := fun Φ x => X86.sepForall_elim Φ x
  pers_elim := X86.pers_elim
  pers_mono := X86.pers_mono
  pers_idem := X86.pers_idem
  pers_emp := X86.pers_emp
  pers_pure := X86.pers_pure
  pers_sepConj := X86.pers_sepConj
  pers_dup_box := X86.pers_dup_box
  pers_eq_self := fun P h => @X86.pers_eq_self P h
  persistent_of_pers_eq := fun _ h => ⟨X86.Entails.of_eq h.symm⟩
  bupd_intro := X86.bupd_intro
  bupd_mono := X86.bupd_mono
  bupd_idemp := X86.bupd_idemp
  bupd_frame_r := X86.bupd_frame_r
  bupd_sepConj := X86.bupd_sepConj
  ptsTo_nil := X86.ptsTo_nil
  ptsTo_append := X86.ptsTo_append
  ptsTo_length_le := X86.ptsTo_length_le
  ptsToUninit_zero := X86.ptsToUninit_zero
  ptsToUninit_add := X86.ptsToUninit_add
  ptsToUninit_length_le := X86.ptsToUninit_length_le
  vaLimit := X86.X86_USER_VA_LIMIT.toNat
  vaLimit_lt := by decide
  ptsTo_va_bound := X86.ptsTo_va_bound
  ptsToUninit_va_bound := X86.ptsToUninit_va_bound
  ptsTo_uninit_of_full := X86.ptsTo_to_uninit
  ptsTo_persist := fun addr dq bs =>
    match dq with
    | .own q => X86.ptsTo_persist addr q bs
    | .discarded => X86.bupd_intro (X86.ptsTo addr .discarded bs)
  ptsTo_discarded_pers := fun addr bs => X86.sepPersistent_ptsTo_discarded addr bs

instance instIsPersistentX86CodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    IsPersistent (L := instIpmLogicX86) (X86.codeAt addr bs) where
  persistent := X86.sepPersistent_codeAt addr bs

/-- x86-64 `ElfInitWorldOps` instance connecting `X86.memPool` and `X86.codeAt` to
    `ElfInitWorldCore` and `ObjUnitCore`. -/
@[expose] def x86WorldOps : ElfInitWorldOps X86.SepProp where
  memPool := X86.memPool
  codeAt := X86.codeAt
  memPool_false := X86.memPool_false
  memPool_disjoint := X86.memPool_disjoint
  memPool_carve := X86.memPool_carve
  memPool_range_rx := X86.memPool_range_rx
  memPool_range_ro := X86.memPool_range_ro
  memPool_range_rw := X86.memPool_range_rw

/-- Contiguous byte-address range predicate `[addr, addr + len)` modulo `2 ^ 64`. -/
abbrev addrRangeDom (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  addrRangeDomCore addr len

private theorem except_ite_err {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {v : α}
    (h : (if c = true then Except.error e else k) = Except.ok v) :
    c = false ∧ k = Except.ok v := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

/-- Extract `AtomSep.ObjLink.ElfMemLoadedFor x86ElfCfg` from a successful `X86.Process.loadState`. -/
theorem elfMemLoaded_of_loadState {img : ElfImage} {inputs : ProcessInputs} {cpu : X86.CpuProfile}
    {s0 : X86.State}
    (hload : X86.Process.loadState img inputs cpu = .ok s0) :
    AtomSep.ObjLink.ElfMemLoadedFor X86.Process.x86ElfCfg img inputs s0.mem := by
  unfold X86.Process.loadState at hload
  cases hwf : X86.Process.imageWellFormed img with
  | false =>
    simp only [hwf, Bool.not_false, ↓reduceIte, bind, Except.bind] at hload
    cases hload
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
    cases hdirs : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) with
    | true => simp only [hdirs, ↓reduceIte, bind, Except.bind] at hload; cases hload
    | false =>
      simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      cases hfiles : inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) with
      | true => simp only [hfiles, ↓reduceIte, bind, Except.bind] at hload; cases hload
      | false =>
        simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hst : X86.Process.buildInitialStack img inputs with
        | error e => simp only [hst, bind, Except.bind] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp0, stackRegion⟩
          simp only [hst, bind, Except.bind] at hload
          obtain ⟨_, hload⟩ := except_ite_err hload
          obtain ⟨_, hload⟩ := except_ite_err hload
          change Except.ok _ = Except.ok s0 at hload
          injection hload with hs0
          subst hs0
          exact ⟨hwf, stackRegion, _, _, rfl⟩

/-! ## 2. Per-Atom Separation-Logic Predicates & Persistence Instances -/

/-- Persistent executable code-atom ownership at `pl.atomAddr atom.id` realizing all x86-64
    relocations and linker relaxations under `pl`. -/
@[expose] def CodeAtomLoaded (atom : CodeAtom) (pl : LinkPlacement) : X86.SepProp :=
  AtomSep.ObjLink.CodeAtomLoadedG x86RelocArch codeAtomRealizesSlice X86.codeAt atom pl

/-- Persistent read-only data-atom ownership (`.rodata` / `.data.rel.ro`) at `pl.atomAddr atom.id`. -/
@[expose] def RODataAtomLoaded (atom : ObjDataAtom) (pl : LinkPlacement) : X86.SepProp :=
  AtomSep.ObjLink.RODataAtomLoadedG x86RelocArch atom pl

/-- Initial writable data-atom ownership (`.data`) at `pl.atomAddr atom.id`. -/
@[expose] def RWDataAtomInit (atom : ObjDataAtom) (pl : LinkPlacement) : X86.SepProp :=
  AtomSep.ObjLink.RWDataAtomInitG x86RelocArch atom pl

/-- Initial zero-filled `.bss` data-atom ownership at `pl.atomAddr atom.id`. -/
@[expose] def BssDataAtomInit (atom : ObjDataAtom) (pl : LinkPlacement) : X86.SepProp :=
  AtomSep.ObjLink.BssDataAtomInitG x86RelocArch atom pl

/-- Persistent frozen 8-byte GOT slot at `pl.gotSlot tgt` holding `pl.targetBase tgt`. -/
@[expose] def GotSlotFrozen (pl : LinkPlacement) (tgt : TargetRef) : X86.SepProp :=
  AtomSep.ObjLink.GotSlotFrozenG pl tgt

instance instIsPersistentCodeAtomLoaded (atom : CodeAtom) (pl : LinkPlacement) :
    IsPersistent (L := instIpmLogicX86) (CodeAtomLoaded atom pl) :=
  AtomSep.ObjLink.instIsPersistentCodeAtomLoadedG x86RelocArch codeAtomRealizesSlice X86.codeAt atom pl

instance instIsPersistentRODataAtomLoaded (atom : ObjDataAtom) (pl : LinkPlacement) :
    IsPersistent (L := instIpmLogicX86) (RODataAtomLoaded atom pl) :=
  AtomSep.ObjLink.instIsPersistentRODataAtomLoadedG x86RelocArch atom pl

instance instIsPersistentGotSlotFrozen (pl : LinkPlacement) (tgt : TargetRef) :
    IsPersistent (L := instIpmLogicX86) (GotSlotFrozen pl tgt) :=
  AtomSep.ObjLink.instIsPersistentGotSlotFrozenG pl tgt

instance sepPersistent_codeAtomLoaded (atom : CodeAtom) (pl : LinkPlacement) :
    X86.SepPersistent (CodeAtomLoaded atom pl) :=
  (instIsPersistentCodeAtomLoaded atom pl).persistent

instance sepPersistent_roDataAtomLoaded (atom : ObjDataAtom) (pl : LinkPlacement) :
    X86.SepPersistent (RODataAtomLoaded atom pl) :=
  (instIsPersistentRODataAtomLoaded atom pl).persistent

instance sepPersistent_gotSlotFrozen (pl : LinkPlacement) (tgt : TargetRef) :
    X86.SepPersistent (GotSlotFrozen pl tgt) :=
  (instIsPersistentGotSlotFrozen pl tgt).persistent

/-! ## 3. `memPool` Realization Theorems -/

/-- Realize `CodeAtomLoaded atom pl` from `X86.memPool` via `phdrMapsFileSlice ... 5 2 = true`
    and `codeAtomRealizesSlice atom pl slice = true`. -/
theorem CodeAtomLoaded.of_phdrAndRealizes {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) ⊢
      CodeAtomLoaded atom pl :=
  @AtomSep.ObjLink.CodeAtomLoadedG.of_phdrAndRealizes X86.SepProp X86.Obj.RelocKind instIpmLogicX86
    x86WorldOps x86RelocArch codeAtomRealizesSlice X86.Process.x86ElfCfg 62
    elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hphdr hreal

/-- Realize `CodeAtomLoaded atom pl` from `X86.memPool` via `checkPhdrSliceCodeAtom`. -/
theorem CodeAtomLoaded.of_checkPhdrSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) ⊢
      CodeAtomLoaded atom pl := by
  have hch := Bool.and_eq_true_iff.mp hcheck
  exact @AtomSep.ObjLink.CodeAtomLoadedG.of_phdrSliceTakeExact X86.SepProp X86.Obj.RelocKind
    instIpmLogicX86 x86WorldOps x86RelocArch codeAtomRealizesSlice X86.Process.x86ElfCfg 62
    elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hch.1 hch.2

/-- Pure entailment realizing `RODataAtomLoaded atom pl` from `X86.memPool` via
    `checkPhdrSliceRODataAtom`. -/
theorem RODataAtomLoaded.of_checkPhdrSlice_pure {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      RODataAtomLoaded atom pl :=
  @AtomSep.ObjLink.RODataAtomLoadedG.of_checkPhdrSlice_pure X86.SepProp X86.Obj.RelocKind
    instIpmLogicX86 x86WorldOps x86RelocArch X86.Process.x86ElfCfg
    elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hcheck

/-- Basic-update form realizing `|==> RODataAtomLoaded atom pl` from `X86.memPool` via
    `checkPhdrSliceRODataAtom`. -/
theorem RODataAtomLoaded.of_checkPhdrSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      |==> RODataAtomLoaded atom pl :=
  @AtomSep.ObjLink.RODataAtomLoadedG.of_checkPhdrSlice X86.SepProp X86.Obj.RelocKind
    instIpmLogicX86 x86WorldOps x86RelocArch X86.Process.x86ElfCfg
    elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hcheck

/-- Freeze a `PT_GNU_RELRO` (`PF_R | PF_W`) data atom into persistent `RODataAtomLoaded atom pl`. -/
theorem RODataAtomLoaded.of_phdrRw_freeze {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      |==> RODataAtomLoaded atom pl :=
  @AtomSep.ObjLink.RODataAtomLoadedG.of_phdrRw_freeze X86.SepProp X86.Obj.RelocKind
    instIpmLogicX86 x86WorldOps x86RelocArch X86.Process.x86ElfCfg 62
    elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hphdr hreal

/-- Realize `RWDataAtomInit atom pl` from `X86.memPool` via `phdrMapsFileSlice ... 6 1 = true`
    and `dataAtomRealizesSlice atom pl slice = true`. -/
theorem RWDataAtomInit.of_phdrAndRealizes {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      RWDataAtomInit atom pl :=
  @AtomSep.ObjLink.RWDataAtomInitG.of_phdrAndRealizes X86.SepProp X86.Obj.RelocKind
    instIpmLogicX86 x86WorldOps x86RelocArch X86.Process.x86ElfCfg 62
    elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hphdr hreal

/-- Realize `BssDataAtomInit atom pl` from `X86.memPool` via `checkPhdrBssDataAtom`. -/
theorem BssDataAtomInit.of_checkPhdrBss {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    X86.memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      BssDataAtomInit atom pl :=
  @AtomSep.ObjLink.BssDataAtomInitG.of_checkPhdrBss X86.SepProp X86.Obj.RelocKind
    instIpmLogicX86 x86WorldOps x86RelocArch X86.Process.x86ElfCfg
    elfBytes img inputs s0.mem hdrBytes ePhnum atom pl
    hparse (elfMemLoaded_of_loadState hload) hhdr hcheck

/-- Upgrade `RWDataAtomInit atom pl` to `BssDataAtomInit atom pl` when `atom` has no relocations
    and all initial template bytes are zero. -/
theorem BssDataAtomInit.of_rwDataAtomInit_zero {atom : ObjDataAtom} {pl : LinkPlacement}
    (hzero : (atom.relocs.isEmpty && atom.bytes.all (· == 0#8)) = true) :
    RWDataAtomInit atom pl ⊢ BssDataAtomInit atom pl := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at hzero
  obtain ⟨hrelocs, hbytes⟩ := hzero
  unfold RWDataAtomInit BssDataAtomInit AtomSep.ObjLink.RWDataAtomInitG AtomSep.ObjLink.BssDataAtomInitG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  obtain ⟨hlen, hget⟩ := dataAtomRealizesSlice_noRelocs hreal hrelocs
  have hrep : slice = List.replicate atom.size 0#8 := by
    refine List.ext_getElem (by rw [hlen, List.length_replicate]) fun i hi1 hi2 => ?_
    have hi : i < atom.size := by rwa [hlen] at hi1
    rw [List.getElem_replicate, hget i hi]
    cases h : atom.bytes[i]? with
    | none => simp [List.getD, h]
    | some b =>
      simp only [List.getD, h, Option.getD_some]
      exact hbytes b (List.mem_of_getElem? h)
  rw [hrep]
  exact X86.Entails.rfl

/-- Upgrade `RWDataAtomInit atom pl` to `BssDataAtomInit atom pl` when `atom.relocs = []` and
    `atom.bytes = []`. -/
theorem BssDataAtomInit.of_rwDataAtomInit {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrelocs : atom.relocs = []) (hbytes : atom.bytes = []) :
    RWDataAtomInit atom pl ⊢ BssDataAtomInit atom pl :=
  BssDataAtomInit.of_rwDataAtomInit_zero (by simp [hrelocs, hbytes])

/-- Realize `GotSlotFrozen pl tgt` from a read-only (`PF_R`, non-`PF_W`) `PT_LOAD` slice. -/
theorem GotSlotFrozen.of_phdr_ro {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 4 2 = true)
    (hval : slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt)) :
    X86.memPool s0.mem (addrRangeDom (pl.gotSlot tgt) 8) ⊢
      GotSlotFrozen pl tgt :=
  @AtomSep.ObjLink.GotSlotFrozenG.of_phdr_ro X86.SepProp instIpmLogicX86 x86WorldOps
    X86.Process.x86ElfCfg 62 elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff pl tgt
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hphdr hval

/-- Realize `|==> GotSlotFrozen pl tgt` from a `PF_R | PF_W` (`PT_GNU_RELRO`) `PT_LOAD` slice. -/
theorem GotSlotFrozen.of_phdr_rw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : X86.Process.parseElf elfBytes = .ok img)
    (hload : X86.Process.loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 6 1 = true)
    (hval : slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt)) :
    X86.memPool s0.mem (addrRangeDom (pl.gotSlot tgt) 8) ⊢
      |==> GotSlotFrozen pl tgt :=
  @AtomSep.ObjLink.GotSlotFrozenG.of_phdr_rw X86.SepProp instIpmLogicX86 x86WorldOps
    X86.Process.x86ElfCfg 62 elfBytes img inputs s0.mem hdrBytes slice ePhnum fileOff pl tgt
    hparse (elfMemLoaded_of_loadState hload) hhdr hslice hphdr hval

/-! ## 4. Dead-Symbol Masking & Transport Lemmas -/

private theorem mem_mergeRelocsRight_iff (x : RelocSite) (xs : List RelocSite)
    (mergeXs : List RelocSite → List RelocSite)
    (hmerge : ∀ ys r, r ∈ mergeXs ys ↔ r ∈ xs ∨ r ∈ ys) :
    ∀ ys r, r ∈ mergeRelocsRight x xs mergeXs ys ↔ r = x ∨ r ∈ xs ∨ r ∈ ys
  | [], r => by simp [mergeRelocsRight]
  | y :: ys', r => by
    unfold mergeRelocsRight
    split
    · simp only [List.mem_cons, hmerge (y :: ys') r]
    · simp only [List.mem_cons, mem_mergeRelocsRight_iff x xs mergeXs hmerge ys' r]
      constructor
      · rintro (rfl | rfl | hxs | hys)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hxs)
        · exact Or.inr (Or.inr (Or.inr hys))
      · rintro (rfl | hxs | rfl | hys)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hxs))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hys))

private theorem mem_mergeRelocs_iff :
    ∀ xs ys r, r ∈ mergeRelocs xs ys ↔ r ∈ xs ∨ r ∈ ys
  | [], ys, r => by simp [mergeRelocs]
  | x :: xs, ys, r => by
    simp only [mergeRelocs, mem_mergeRelocsRight_iff x xs (mergeRelocs xs) (mem_mergeRelocs_iff xs) ys r,
      List.mem_cons, or_assoc]

private theorem mem_mergeAdjacentRelocRuns_iff :
    ∀ runs r, r ∈ (mergeAdjacentRelocRuns runs).flatten ↔ r ∈ runs.flatten
  | [], _ => by simp [mergeAdjacentRelocRuns]
  | [a], _ => by simp [mergeAdjacentRelocRuns]
  | a :: b :: rest, r => by
    simp only [mergeAdjacentRelocRuns, List.flatten_cons, List.mem_append,
      mem_mergeRelocs_iff, mem_mergeAdjacentRelocRuns_iff rest r, or_assoc]

private theorem mem_mergeAllRelocRuns_iff :
    ∀ fuel runs r, r ∈ mergeAllRelocRuns fuel runs ↔ r ∈ runs.flatten
  | _, [], _ => by simp [mergeAllRelocRuns]
  | _, [a], _ => by simp [mergeAllRelocRuns]
  | 0, a :: b :: rest, _ => by simp [mergeAllRelocRuns]
  | fuel + 1, a :: b :: rest, r => by
    change r ∈ mergeAllRelocRuns fuel (mergeAdjacentRelocRuns (a :: b :: rest)) ↔ _
    exact (mem_mergeAllRelocRuns_iff fuel _ r).trans (mem_mergeAdjacentRelocRuns_iff _ r)

/-- `sortRelocsByOffset rs` has the exact same elements as `rs`. -/
theorem mem_sortRelocsByOffset_iff (rs : List RelocSite) (r : RelocSite) :
    r ∈ sortRelocsByOffset rs ↔ r ∈ rs := by
  unfold sortRelocsByOffset
  split
  · rfl
  · rw [mem_mergeAllRelocRuns_iff]
    simp only [List.mem_flatten, List.mem_map]
    exact ⟨fun ⟨_, ⟨a, ha, hEq⟩, hr⟩ => by subst hEq; exact List.mem_singleton.mp hr ▸ ha,
      fun hr => ⟨[r], ⟨r, hr, rfl⟩, List.mem_singleton_self r⟩⟩

private theorem noDeadSymRelocs_iff (dead : List String) (rs : List RelocSite) :
    noDeadSymRelocs dead rs = true ↔ ∀ r ∈ rs, noDeadSymTarget dead r.target = true := by
  induction rs with
  | nil => simp [noDeadSymRelocs, AtomSep.ObjLink.noDeadSymRelocsFor]
  | cons r rs ih =>
    simp [noDeadSymRelocs, AtomSep.ObjLink.noDeadSymRelocsFor, Bool.and_eq_true, ih]

private theorem maskDeadSyms_codeTargetBase_of_noDead (pl : LinkPlacement) (dead : List String)
    (t : TargetRef) (hno : noDeadSymTarget dead t = true) :
    (maskDeadSyms pl dead).codeTargetBase t = pl.codeTargetBase t := by
  unfold LinkPlacement.codeTargetBase
  rw [maskDeadSyms_isUndefWeakTarget, maskDeadSyms_targetBase_of_noDead pl dead t hno]

private theorem codeAtomRealizesBytes_maskDeadSyms (pl : LinkPlacement) (dead : List String)
    (base : BitVec 64) :
    ∀ (rs : List RelocSite) (pos : Nat) (atomRest sliceRest : List (BitVec 8)),
      (∀ r ∈ rs, noDeadSymTarget dead r.target = true) →
      codeAtomRealizesBytes (maskDeadSyms pl dead) base pos atomRest sliceRest rs =
        codeAtomRealizesBytes pl base pos atomRest sliceRest rs
  | [], _, _, _, _ => rfl
  | r :: rs, pos, atomRest, sliceRest, hno => by
    have hr : noDeadSymTarget dead r.target = true := hno r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, noDeadSymTarget dead r'.target = true :=
      fun r' hr' => hno r' (List.mem_cons_of_mem r hr')
    unfold codeAtomRealizesBytes
    dsimp only
    rw [maskDeadSyms_codeTargetBase_of_noDead pl dead r.target hr, maskDeadSyms_gotSlot]
    by_cases hgot : r.kind.isGotPcRel = true
    · simp only [hgot, ↓reduceIte]
      split
      · cases matchVerbatimGap ((r.offset - 3) - pos) atomRest sliceRest with
        | none => rfl
        | some p =>
          rcases p with ⟨aW, sW⟩
          rcases aW with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩⟩ <;>
          rcases sW with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;>
          try rfl
          dsimp only
          rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs (r.offset + 4) aNext sNext hrs]
      · split
        · rcases atomRest with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩ <;>
          rcases sliceRest with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;>
          try rfl
          dsimp only
          rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs (r.offset + 4) aNext sNext hrs]
        · split
          · cases matchVerbatimGap (r.offset - pos) atomRest sliceRest with
            | none => rfl
            | some p =>
              rcases p with ⟨aW, sW⟩
              rcases aW with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩ <;>
              rcases sW with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;>
              try rfl
              dsimp only
              rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs (r.offset + 4) aNext sNext hrs]
          · rfl
    · simp only [hgot, Bool.false_eq_true, ↓reduceIte]
      by_cases hgd : (r.kind == .tlsgd) = true
      · simp only [hgd, ↓reduceIte]
        cases rs with
        | nil => rfl
        | cons r2 rs' =>
          dsimp only
          have hrs' : ∀ r' ∈ rs', noDeadSymTarget dead r'.target = true :=
            fun r' hr' => hrs r' (List.mem_cons_of_mem r2 hr')
          split
          · cases matchVerbatimGap ((r.offset - 4) - pos) atomRest sliceRest with
            | none => rfl
            | some p =>
              rcases p with ⟨aWin, sWin⟩
              dsimp only
              split
              · rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs' (r.offset + 12) (aWin.drop 16) (sWin.drop 16) hrs']
              · rfl
          · rfl
      · simp only [hgd, Bool.false_eq_true, ↓reduceIte]
        by_cases hld : (r.kind == .tlsld) = true
        · simp only [hld, ↓reduceIte]
          cases rs with
          | nil => rfl
          | cons r2 rs' =>
            dsimp only
            have hrs' : ∀ r' ∈ rs', noDeadSymTarget dead r'.target = true :=
              fun r' hr' => hrs r' (List.mem_cons_of_mem r2 hr')
            split
            · cases matchVerbatimGap ((r.offset - 3) - pos) atomRest sliceRest with
              | none => rfl
              | some p =>
                rcases p with ⟨aWin, sWin⟩
                dsimp only
                split
                · rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs' (r.offset + 9) (aWin.drop 12) (sWin.drop 12) hrs']
                · split
                  · rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs' (r.offset + 10) (aWin.drop 13) (sWin.drop 13) hrs']
                  · rfl
            · rfl
        · simp only [hld, Bool.false_eq_true, ↓reduceIte]
          split
          · cases matchVerbatimGap (r.offset - pos) atomRest sliceRest with
            | none => rfl
            | some p =>
              rcases p with ⟨aAt, sAt⟩
              dsimp only
              split
              · rw [codeAtomRealizesBytes_maskDeadSyms pl dead base rs (r.offset + relocWidth r.kind)
                  (aAt.drop (relocWidth r.kind)) (sAt.drop (relocWidth r.kind)) hrs]
              · rfl
          · rfl

/-- `codeAtomRealizesSlice` is invariant under `maskDeadSyms` when no relocation in `atom`
    references any symbol in `dead`. -/
theorem codeAtomRealizesSlice_maskDeadSyms {atom : CodeAtom} {pl : LinkPlacement}
    {dead : List String} {slice : List (BitVec 8)}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    codeAtomRealizesSlice atom (maskDeadSyms pl dead) slice =
      codeAtomRealizesSlice atom pl slice := by
  unfold codeAtomRealizesSlice
  simp only [maskDeadSyms_atomAddr]
  have hall : ∀ r ∈ sortRelocsByOffset atom.relocs, noDeadSymTarget dead r.target = true := by
    intro r hr
    exact (noDeadSymRelocs_iff dead atom.relocs).mp hno r ((mem_sortRelocsByOffset_iff atom.relocs r).mp hr)
  congr 1
  exact codeAtomRealizesBytes_maskDeadSyms pl dead (pl.atomAddr atom.id)
    (sortRelocsByOffset atom.relocs) 0 atom.bytes slice hall

theorem codeAtomLoaded_maskDeadSyms {atom : CodeAtom} {pl : LinkPlacement} {dead : List String}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (maskDeadSyms pl dead) :=
  AtomSep.ObjLink.codeAtomLoadedG_maskDeadSyms (fun _ => codeAtomRealizesSlice_maskDeadSyms hno)

theorem roDataAtomLoaded_maskDeadSyms {atom : ObjDataAtom} {pl : LinkPlacement} {dead : List String}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (maskDeadSyms pl dead) :=
  AtomSep.ObjLink.roDataAtomLoadedG_maskDeadSyms hno

theorem rwDataAtomInit_maskDeadSyms {atom : ObjDataAtom} {pl : LinkPlacement} {dead : List String}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (maskDeadSyms pl dead) :=
  AtomSep.ObjLink.rwDataAtomInitG_maskDeadSyms hno

theorem bssDataAtomInit_maskDeadSyms {atom : ObjDataAtom} {pl : LinkPlacement} {dead : List String} :
    BssDataAtomInit atom pl = BssDataAtomInit atom (maskDeadSyms pl dead) :=
  AtomSep.ObjLink.bssDataAtomInitG_maskDeadSyms

theorem gotSlotFrozen_maskDeadSyms {pl : LinkPlacement} {dead : List String} {tgt : TargetRef}
    (hno : noDeadSymTarget dead tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (maskDeadSyms pl dead) tgt :=
  AtomSep.ObjLink.gotSlotFrozenG_maskDeadSyms hno

theorem CodeAtomLoaded.transport_of_realizes {real canon : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hreal : ∀ slice, codeAtomRealizesSlice real pl₁ slice = true →
      codeAtomRealizesSlice canon pl₂ slice = true) :
    CodeAtomLoaded real pl₁ ⊢ CodeAtomLoaded canon pl₂ :=
  AtomSep.ObjLink.CodeAtomLoadedG.transport_of_realizes haddr hreal

theorem RODataAtomLoaded.of_subslice {primary secondary : ObjDataAtom} {pl : LinkPlacement}
    {primarySlice : List (BitVec 8)} {off : Nat}
    (hprim : dataAtomRealizesSlice primary pl primarySlice = true)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id + BitVec.ofNat 64 off)
    (hsub : off + secondary.size ≤ primary.size)
    (hsec : dataAtomRealizesSlice secondary pl
      ((primarySlice.drop off).take secondary.size) = true) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl :=
  AtomSep.ObjLink.RODataAtomLoadedG.of_subslice hprim haddr hsub hsec

/-! ## 5. Code & Read-Only Data Subslice & Byte-Extraction Lemmas -/

/-- Extract a contiguous executable subslice `X86.codeAt (base + off) ((bs.drop off).take len)`. -/
theorem codeAt_subslice {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hsub : off + len ≤ bs.length) (hbound : bs.length ≤ 2 ^ 64) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len) :=
  AtomSep.ObjLink.codeAt_subslice_core (Prop_ := X86.SepProp) (fun h => X86.codeAt_append h) hsub hbound

/-- Alignment and user-space upper-bound facts entailed by `CodeAtomLoaded atom pl`. -/
theorem codeAtomLoaded_bounds (atom : CodeAtom) (pl : LinkPlacement) :
    CodeAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48⌝ := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  exact X86.pure_intro ⟨hb.2.1, hb.2.2⟩

/-- Extract a realized contiguous subslice `[off, off + len)` from `CodeAtomLoaded atom pl`. -/
theorem codeAtomLoaded_subslice {atom : CodeAtom} {pl : LinkPlacement} {off len : Nat}
    (hsub : off + len ≤ atom.bytes.length) :
    CodeAtomLoaded atom pl ⊢
      (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((slice.drop off).take len)) := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slice)
  refine X86.pure_sepConj_intro_left hreal ?_
  exact codeAt_subslice (by omega) (by omega)

/-- When `atom.relocs = []`, `CodeAtomLoaded atom pl` entails verbatim `X86.codeAt` of `atom.bytes`. -/
theorem codeAtomLoaded_bytes_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = []) :
    CodeAtomLoaded atom pl ⊢ X86.codeAt (pl.atomAddr atom.id) atom.bytes := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  rw [codeAtomRealizesSlice_noRelocs_eq hreal hnorel]
  exact X86.Entails.rfl

/-- Subslice extraction from a relocation-free `CodeAtomLoaded atom pl`. -/
theorem codeAtomLoaded_subslice_noReloc {atom : CodeAtom} {pl : LinkPlacement} {off len : Nat}
    (hnorel : atom.relocs = []) (hsub : off + len ≤ atom.bytes.length) :
    CodeAtomLoaded atom pl ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((atom.bytes.drop off).take len) := by
  refine X86.Entails.trans (X86.assert_pure_left (codeAtomLoaded_bounds atom pl)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, hb48⟩ => ?_
  refine X86.Entails.trans (codeAtomLoaded_bytes_noReloc hnorel) ?_
  exact codeAt_subslice hsub (by omega)

private theorem matchVerbatimGap_sound :
    ∀ (n : Nat) (a s a' s' : List (BitVec 8)),
      matchVerbatimGap n a s = some (a', s') →
      n ≤ a.length ∧ n ≤ s.length ∧ a' = a.drop n ∧ s' = s.drop n ∧ a.take n = s.take n
  | 0, a, s, a', s', h => by
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨Nat.zero_le _, Nat.zero_le _, h.1.symm, h.2.symm, rfl⟩
  | n + 1, a0 :: as, s0 :: ss, a', s', h => by
    unfold matchVerbatimGap at h
    split at h
    · rename_i heq
      have h0 : a0 = s0 := beq_iff_eq.mp heq
      obtain ⟨ha, hs, ha', hs', htk⟩ := matchVerbatimGap_sound n as ss a' s' h
      refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · simpa using ha'
      · simpa using hs'
      · simp [h0, htk]
    · cases h
  | _ + 1, [], _, _, _, h => by cases h
  | _ + 1, _ :: _, [], _, _, h => by cases h

private theorem drop_drop_add {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop (b - a)).drop (c - b) = xs.drop (c - a) := by
  rw [List.drop_drop]
  congr 1
  omega

private theorem codeAtomRealizesBytes_direct_reloc (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (rs : List RelocSite) (pos : Nat) (atomRest sliceRest : List (BitVec 8)) (r : RelocSite),
      r ∈ rs →
      (∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld) →
      r.kind.isGotPcRel = false →
      codeAtomRealizesBytes pl base pos atomRest sliceRest rs = true →
      pos ≤ r.offset ∧
      (r.offset - pos) + relocWidth r.kind ≤ sliceRest.length ∧
      X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend = true ∧
      (sliceRest.drop (r.offset - pos)).take (relocWidth r.kind) =
        patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend
  | [], _, _, _, _, hmem, _, _, _ => by cases hmem
  | r0 :: rs, pos, atomRest, sliceRest, r, hmem, hnotls, hr_nogot, hok => by
    have hr0_notls := hnotls r0 (List.mem_cons_self ..)
    have hrs_notls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnotls r' (List.mem_cons_of_mem r0 hr')
    unfold codeAtomRealizesBytes at hok
    dsimp only at hok
    by_cases hgot0 : r0.kind.isGotPcRel = true
    · have hne : r ≠ r0 := by intro heq; subst heq; rw [hr_nogot] at hgot0; cases hgot0
      have hmem' : r ∈ rs := (List.mem_cons.mp hmem).resolve_left hne
      simp only [hgot0, ↓reduceIte] at hok
      by_cases hc1 : r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3
      · simp only [decide_eq_true hc1, ↓reduceIte] at hok
        cases hgap : matchVerbatimGap ((r0.offset - 3) - pos) atomRest sliceRest with
        | none => rw [hgap] at hok; cases hok
        | some p =>
          rw [hgap] at hok
          rcases p with ⟨aW, sW⟩
          obtain ⟨_, hlen_g, _, hsW, _⟩ := matchVerbatimGap_sound _ _ _ _ _ hgap
          rcases aW with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩⟩ <;>
          rcases sW with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;>
          try cases hok
          have hok2 := (Bool.and_eq_true_iff.mp hok).2
          have hlen7 : 7 ≤ sliceRest.length - ((r0.offset - 3) - pos) := by
            have := congrArg List.length hsW; simp at this; omega
          have hsNext : sNext = sliceRest.drop ((r0.offset + 4) - pos) := by
            have h1 : sNext = (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext).drop 7 := rfl
            rw [h1, hsW, List.drop_drop]; congr 1; omega
          obtain ⟨hpos', hlen', hinr, htk⟩ :=
            codeAtomRealizesBytes_direct_reloc pl base rs (r0.offset + 4) aNext sNext r
              hmem' hrs_notls hr_nogot hok2
          rw [hsNext, List.length_drop] at hlen'
          rw [hsNext, drop_drop_add sliceRest (by omega) hpos'] at htk
          exact ⟨by omega, by omega, hinr, htk⟩
      · simp only [decide_eq_false hc1, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hc2 : r0.offset ≥ 2 ∧ pos = r0.offset - 2
        · simp only [decide_eq_true hc2, ↓reduceIte] at hok
          rcases atomRest with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩ <;>
          rcases sliceRest with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;>
          try cases hok
          have hok2 := (Bool.and_eq_true_iff.mp hok).2
          have hlen6 : 6 ≤ (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext).length := by simp
          have hsNext : sNext = (s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext).drop ((r0.offset + 4) - pos) := by
            have h6 : (r0.offset + 4) - pos = 6 := by omega
            rw [h6]; rfl
          obtain ⟨hpos', hlen', hinr, htk⟩ :=
            codeAtomRealizesBytes_direct_reloc pl base rs (r0.offset + 4) aNext sNext r
              hmem' hrs_notls hr_nogot hok2
          rw [hsNext, List.length_drop] at hlen'
          rw [hsNext, drop_drop_add _ (by omega) hpos'] at htk
          exact ⟨by omega, by omega, hinr, htk⟩
        · simp only [decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hc3 : pos ≤ r0.offset
          · simp only [decide_eq_true hc3, ↓reduceIte] at hok
            cases hgap : matchVerbatimGap (r0.offset - pos) atomRest sliceRest with
            | none => rw [hgap] at hok; cases hok
            | some p =>
              rw [hgap] at hok
              rcases p with ⟨aW, sW⟩
              obtain ⟨_, hlen_g, _, hsW, _⟩ := matchVerbatimGap_sound _ _ _ _ _ hgap
              rcases aW with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩ <;>
              rcases sW with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;>
              try cases hok
              have hok2 := (Bool.and_eq_true_iff.mp hok).2
              have hlen4 : 4 ≤ sliceRest.length - (r0.offset - pos) := by
                have := congrArg List.length hsW; simp at this; omega
              have hsNext : sNext = sliceRest.drop ((r0.offset + 4) - pos) := by
                have h1 : sNext = (s3 :: s4 :: s5 :: s6 :: sNext).drop 4 := rfl
                rw [h1, hsW, List.drop_drop]; congr 1; omega
              obtain ⟨hpos', hlen', hinr, htk⟩ :=
                codeAtomRealizesBytes_direct_reloc pl base rs (r0.offset + 4) aNext sNext r
                  hmem' hrs_notls hr_nogot hok2
              rw [hsNext, List.length_drop] at hlen'
              rw [hsNext, drop_drop_add sliceRest (by omega) hpos'] at htk
              exact ⟨by omega, by omega, hinr, htk⟩
          · simp only [decide_eq_false hc3, Bool.false_eq_true, ↓reduceIte] at hok
    · have hgd0 : (r0.kind == .tlsgd) = false := beq_false_of_ne hr0_notls.1
      have hld0 : (r0.kind == .tlsld) = false := beq_false_of_ne hr0_notls.2
      simp only [hgot0, hgd0, hld0, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hpos0 : pos ≤ r0.offset
      · simp only [decide_eq_true hpos0, ↓reduceIte] at hok
        cases hgap : matchVerbatimGap (r0.offset - pos) atomRest sliceRest with
        | none => rw [hgap] at hok; cases hok
        | some p =>
          rw [hgap] at hok
          rcases p with ⟨aAt, sAt⟩
          obtain ⟨_, hlen_g, _, hsAt, _⟩ := matchVerbatimGap_sound _ _ _ _ _ hgap
          dsimp only at hok
          by_cases hw : relocWidth r0.kind ≤ aAt.length ∧ relocWidth r0.kind ≤ sAt.length
          · simp only [decide_eq_true hw, ↓reduceIte] at hok
            have h12 := Bool.and_eq_true_iff.mp hok
            have h1 := Bool.and_eq_true_iff.mp h12.1
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · refine ⟨hpos0, ?_, h1.1, ?_⟩
              · rw [hsAt, List.length_drop] at hw; omega
              · rw [← hsAt]; exact beq_iff_eq.mp h1.2
            · have hsNext : sAt.drop (relocWidth r0.kind) =
                  sliceRest.drop ((r0.offset + relocWidth r0.kind) - pos) := by
                rw [hsAt, List.drop_drop]; congr 1; omega
              obtain ⟨hpos', hlen', hinr, htk⟩ :=
                codeAtomRealizesBytes_direct_reloc pl base rs (r0.offset + relocWidth r0.kind)
                  (aAt.drop (relocWidth r0.kind)) (sAt.drop (relocWidth r0.kind)) r
                  hmem' hrs_notls hr_nogot h12.2
              rw [hsNext, List.length_drop] at hlen'
              rw [hsNext, drop_drop_add sliceRest (by omega) hpos'] at htk
              have hlen_sAt : relocWidth r0.kind ≤ sliceRest.length - (r0.offset - pos) := by
                rw [hsAt, List.length_drop] at hw; exact hw.2
              exact ⟨by omega, by omega, hinr, htk⟩
          · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [decide_eq_false hpos0, Bool.false_eq_true, ↓reduceIte] at hok

/-- Extract the 4 patched displacement bytes and range witness for any `R_X86_64_PC32` relocation
    in a non-TLS-GD/LD x86-64 code atom. -/
theorem codeAtomLoaded_pc32_bytes {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .pc32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
    CodeAtomLoaded atom pl ⊢
      (⌜X86.Obj.relocInRange .pc32 pc (pl.codeTargetBase r.target) r.addend = true⌝ ∗
        X86.codeAt pc (patchCodeRelocBytes .pc32 pc (pl.codeTargetBase r.target) r.addend)) := by
  intro pc
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true] at hreal
  have hmem_s : r ∈ sortRelocsByOffset atom.relocs := (mem_sortRelocsByOffset_iff atom.relocs r).mpr hmem
  have hnotls_s : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
    fun r' hr' => hnotls r' ((mem_sortRelocsByOffset_iff atom.relocs r').mp hr')
  obtain ⟨_, hlen, hinr, htk⟩ :=
    codeAtomRealizesBytes_direct_reloc pl (pl.atomAddr atom.id) (sortRelocsByOffset atom.relocs) 0
      atom.bytes slice r hmem_s hnotls_s (by rw [hkind]; rfl) hreal.2
  rw [Nat.sub_zero] at hlen htk
  rw [hkind] at hlen hinr htk
  refine X86.pure_sepConj_intro_left hinr ?_
  rw [← htk]
  exact codeAt_subslice hlen (by omega)

/-- Extract the 4 patched displacement bytes and range witness for any `R_X86_64_PLT32` relocation
    in a non-TLS-GD/LD x86-64 code atom. -/
theorem codeAtomLoaded_plt32_bytes {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .plt32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
    CodeAtomLoaded atom pl ⊢
      (⌜X86.Obj.relocInRange .plt32 pc (pl.codeTargetBase r.target) r.addend = true⌝ ∗
        X86.codeAt pc (patchCodeRelocBytes .plt32 pc (pl.codeTargetBase r.target) r.addend)) := by
  intro pc
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true] at hreal
  have hmem_s : r ∈ sortRelocsByOffset atom.relocs := (mem_sortRelocsByOffset_iff atom.relocs r).mpr hmem
  have hnotls_s : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
    fun r' hr' => hnotls r' ((mem_sortRelocsByOffset_iff atom.relocs r').mp hr')
  obtain ⟨_, hlen, hinr, htk⟩ :=
    codeAtomRealizesBytes_direct_reloc pl (pl.atomAddr atom.id) (sortRelocsByOffset atom.relocs) 0
      atom.bytes slice r hmem_s hnotls_s (by rw [hkind]; rfl) hreal.2
  rw [Nat.sub_zero] at hlen htk
  rw [hkind] at hlen hinr htk
  refine X86.pure_sepConj_intro_left hinr ?_
  rw [← htk]
  exact codeAt_subslice hlen (by omega)

/-- Alignment and user-space upper-bound facts entailed by `RODataAtomLoaded atom pl`. -/
theorem roDataAtomLoaded_bounds (atom : ObjDataAtom) (pl : LinkPlacement) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ :=
  AtomSep.ObjLink.roDataAtomLoadedG_bounds x86RelocArch atom pl

/-- When `atom.relocs = []` and `atom.bytes.length = atom.size`, `RODataAtomLoaded atom pl` entails
    `X86.ptsTo (pl.atomAddr atom.id) .discarded atom.bytes`. -/
theorem roDataAtomLoaded_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢ X86.ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  AtomSep.ObjLink.roDataAtomLoadedG_noRelocs hnorel hlen

/-- Extract a contiguous read-only byte slice from a relocation-free `RODataAtomLoaded atom pl`. -/
theorem roDataAtomLoaded_extract_slice {atom : ObjDataAtom} {pl : LinkPlacement} {off len : Nat}
    (hsub : off + len ≤ atom.size) (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      X86.ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        ((atom.bytes.drop off).take len) :=
  AtomSep.ObjLink.roDataAtomLoadedG_extract_slice hsub hnorel hlen

/-- Extract a single non-relocated byte from `RODataAtomLoaded atom pl`. -/
theorem roDataAtomLoaded_read_byte {atom : ObjDataAtom} {pl : LinkPlacement} {off : Nat}
    (hoff : off < atom.size) (hnone : relocSiteAt atom.relocs off = none)
    (hnot_in : isInsideDataReloc atom off = false) :
    RODataAtomLoaded atom pl ⊢
      X86.ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [atom.bytes.getD off 0#8] :=
  AtomSep.ObjLink.roDataAtomLoadedG_read_byte hoff hnone hnot_in

end X86.ObjLink

end
