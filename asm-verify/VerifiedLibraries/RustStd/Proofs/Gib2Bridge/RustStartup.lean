/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.MuslAllocDeps
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolIface
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartAt
import VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.WorldInit
import VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.CStartup
import VerifiedLibraries.Mallocng.Proofs.Deps
import ProofLib.Arm64.Sep.Tactics

/-!
# Rust `.gib2` `SlabPool` Startup & Whole-Binary `ElfRunsTo` Bridge

Placement-generic Rust startup glue at `VaGranularity.gib2` (`130,800` `vaSlotsAt .gib2`):
- `lookupAuxv51_and_altStack_bounds_gib2`: derives `AT_MINSIGSTKSZ` and `altStackTotalPgLen`
  bounds directly from `inputs.Valid` and `execveAuxvEntries`.
- `muslAllocDepsPlacement_of_leaves` and `mkMuslAllocDepsOfLeaves{At,Gib2}`: projects
  `MuslRustLeavesPlacement` onto `Mallocng.Gib2Bridge.MuslAllocDepsPlacement` and builds
  `MuslAllocVmaDepsIfaceAt` / `MallocngDepsIfaceAt`.
- `gib2_rust_slabPool_init_from_world`: initializes `SlabPoolWrapHeapCore` from
  `world_init_with_sigs_of_carve_static_gib2` while preserving full signal state
  (`sigActionsOwn`, `sigAltStackOwn`, `sigMaskOwn`, `sigPendingOwn`) and splitting off reserved
  physical memory and `.gib2` VA slots (e.g., for `lang_start_internal` altstack setup).
- `rust_gib2_slabPool_elfRunsTo`: CRT-parametric turnkey `ElfRunsTo` bridge at `.gib2`
  backed by `mkSlabPoolMallocngIface`.
- `rust_gib2_execve_elfRunsTo`: higher-level turnkey `ElfRunsTo` bridge composing
  `rust_gib2_slabPool_elfRunsTo` directly with `MuslRust.muslRust_execve_start_reaches`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Gib2Bridge

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Gib2Bridge
open VerifiedLibraries.MuslRust VerifiedLibraries.RustStd

private theorem lookupAuxvFirst_append_of_not_mem {xs ys : List (BitVec 64 × BitVec 64)}
    {tag : BitVec 64} (h : ∀ p ∈ xs, p.1 ≠ tag) :
    lookupAuxvFirst (xs ++ ys) tag = lookupAuxvFirst ys tag := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    have hk : (k == tag) = false := beq_eq_false_iff_ne.mpr (h (k, v) (List.mem_cons_self ..))
    simp only [List.cons_append, lookupAuxvFirst, hk]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem lookupAuxvFirst_le_of_forall {ys : List (BitVec 64 × BitVec 64)}
    {tag : BitVec 64} {B : Nat} (h : ∀ e ∈ ys, e.1 = tag → e.2.toNat ≤ B) :
    (lookupAuxvFirst ys tag).toNat ≤ B := by
  induction ys with
  | nil => simp [lookupAuxvFirst]
  | cons e rest ih =>
    rcases e with ⟨k, v⟩
    simp only [lookupAuxvFirst]
    by_cases hkt : k == tag
    · simp only [hkt, ↓reduceIte]
      exact h (k, v) (List.mem_cons_self ..) (beq_iff_eq.mp hkt)
    · simp only [hkt]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

public section

/-! ## 1. `AT_MINSIGSTKSZ` & Alternate Signal Stack Bounds -/

/-- Derive `AT_MINSIGSTKSZ` (`lookupAuxvFirst pairs 51#64 ≤ altStackAuxBound .gib2`) and
    `altStackTotalPgLen pairs ≤ 528384` (`= Mallocng.Pure.ALTSTACK_MAX_PHYS`) for the `execve`
    auxiliary vector directly from `inputs.Valid`. -/
theorem lookupAuxv51_and_altStack_bounds_gib2 {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (lookupAuxvFirst pairs 51#64).toNat ≤ altStackAuxBound .gib2 ∧
    altStackTotalPgLen pairs ≤ 528384 := by
  intro pairs
  have hno51 : ∀ p ∈ execveFixedAuxvEntries inputs phdrAddr 56 phnum entryAddr, p.1 ≠ 51#64 := by
    have hmap : (execveFixedAuxvEntries inputs phdrAddr 56 phnum entryAddr).map Prod.fst =
        AsmCore.Process.AuxvTag.fixedTags := rfl
    have hfix : AsmCore.Process.AuxvTag.fixedTags.all (· != 51#64) = true := by decide
    intro p hp
    have hm : p.1 ∈ AsmCore.Process.AuxvTag.fixedTags := hmap ▸ List.mem_map_of_mem hp
    exact bne_iff_ne.mp (List.all_eq_true.mp hfix p.1 hm)
  have heq : lookupAuxvFirst pairs 51#64 = lookupAuxvFirst inputs.init.auxv.extra 51#64 :=
    lookupAuxvFirst_append_of_not_mem hno51
  have hle512 : (lookupAuxvFirst pairs 51#64).toNat ≤ 524288 := by
    rw [heq]
    exact lookupAuxvFirst_le_of_forall hv.2.1.1.minsigstksz_bound
  have hdata_le : (altStackDataSize pairs).toNat ≤ 524288 := by
    unfold altStackDataSize
    dsimp only []
    split
    · exact hle512
    · decide
  have hadd_nat : (altStackDataSize pairs + 4096#64).toNat ≤ 528384 := by
    rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hpg : altStackTotalPgLen pairs ≤ 528384 := by
    unfold altStackTotalPgLen Arm64.pageAlignUp
    have hps : PAGE_SIZE = 4096 := rfl
    rw [hps]
    omega
  have haux_b : altStackAuxBound .gib2 = 2 ^ 30 := rfl
  rw [haux_b]
  exact ⟨by omega, hpg⟩

/-! ## 2. `MuslRustLeavesPlacement` → `MuslAllocDepsPlacement` Projections -/

/-- Project `MuslRustLeavesPlacement pl` onto the minimal allocator-dependency placement
    `MuslAllocDepsPlacement pl`. -/
theorem muslAllocDepsPlacement_of_leaves {pl : LinkPlacement}
    (hpl : MuslRustLeavesPlacement pl) :
    MuslAllocDepsPlacement pl :=
  { sym_errno := hpl.sym_errno
    sym_errno_alias := hpl.sym_errno_alias
    sym_lock := hpl.sym_lock
    sym_unlock := hpl.sym_unlock
    sym_memcpy := hpl.sym_memcpy
    sym_vw := hpl.sym_vw
    ndef_vw := hpl.ndef_vw
    sym_ret := hpl.sym_ret
    sym_mmap := hpl.sym_mmap
    sym_mprotect := hpl.sym_mprotect
    sym_munmap := hpl.sym_munmap
    sym_mremap := hpl.sym_mremap
    ven_mmap_ret := hpl.ven_mmap_ret
    ven_mmap_vw := hpl.ven_mmap_vw
    ven_mprotect_ret := hpl.ven_mprotect_ret
    ven_munmap_vw := hpl.ven_munmap_vw
    ven_munmap_ret := hpl.ven_munmap_ret
    ven_mremap_ret := hpl.ven_mremap_ret
    ven_syscall_ret_errno := hpl.ven_syscall_ret_errno }

/-- Build `MuslAllocVmaDepsIfaceAt vg onExit pl` directly from `MuslRustLeavesPlacement pl`. -/
def mkMuslAllocDepsOfLeavesAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    MuslAllocVmaDepsIfaceAt vg onExit pl :=
  mkMuslAllocDepsAt vg onExit (muslAllocDepsPlacement_of_leaves hpl)

@[simp] theorem mkMuslAllocDepsOfLeavesAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    (mkMuslAllocDepsOfLeavesAt vg onExit hpl).Ctx = MuslAllocDepsCtx pl := by
  exact mkMuslAllocDepsAt_ctx vg onExit (muslAllocDepsPlacement_of_leaves hpl)

/-- Build `.gib2` `MuslAllocVmaDepsIfaceAt .gib2 onExit pl` directly from
    `MuslRustLeavesPlacement pl`. -/
def mkMuslAllocDepsOfLeavesGib2 (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    MuslAllocVmaDepsIfaceAt .gib2 onExit pl :=
  mkMuslAllocDepsGib2 onExit (muslAllocDepsPlacement_of_leaves hpl)

@[simp] theorem mkMuslAllocDepsOfLeavesGib2_ctx (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    (mkMuslAllocDepsOfLeavesGib2 onExit hpl).Ctx = MuslAllocDepsCtx pl := by
  exact mkMuslAllocDepsGib2_ctx onExit (muslAllocDepsPlacement_of_leaves hpl)

/-- Lift `MuslRustLeavesPlacement pl` to `MallocngDepsIfaceAt vg onExit pl`. -/
def allocDepsIfaceOfLeavesAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    MallocngDepsIfaceAt vg onExit pl :=
  allocDepsIfaceAt vg onExit (muslAllocDepsPlacement_of_leaves hpl)

@[simp] theorem allocDepsIfaceOfLeavesAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    (allocDepsIfaceOfLeavesAt vg onExit hpl).Ctx = MuslAllocDepsCtx pl := by
  exact allocDepsIfaceAt_ctx vg onExit (muslAllocDepsPlacement_of_leaves hpl)

/-- Lift `MuslRustLeavesPlacement pl` to `.gib2` `MallocngDepsIfaceAt .gib2 onExit pl`. -/
def allocDepsIfaceOfLeavesGib2 (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    MallocngDepsIfaceAt .gib2 onExit pl :=
  allocDepsIfaceGib2 onExit (muslAllocDepsPlacement_of_leaves hpl)

@[simp] theorem allocDepsIfaceOfLeavesGib2_ctx (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslRustLeavesPlacement pl) :
    (allocDepsIfaceOfLeavesGib2 onExit hpl).Ctx = MuslAllocDepsCtx pl := by
  exact allocDepsIfaceGib2_ctx onExit (muslAllocDepsPlacement_of_leaves hpl)

/-! ## 3. `.gib2` Rust `SlabPool` World Initialization (Preserving Signal State & Altstack Reserve) -/

/-- Initialize `SlabPoolWrapHeapCore` at `VaGranularity.gib2` directly from a static-carve
    proof (`world_init_with_sigs_of_carve_static_gib2`), retaining full signal state
    (`sigActionsOwn`, `sigAltStackOwn`, `sigMaskOwn`, `sigPendingOwn`) and splitting
    `physMem` into `physAlloc` + `physReserve` + remainder and `vaSlotsAt .gib2 130800` into
    `slotsAlloc` + `slotsReserve` + remainder. -/
theorem gib2_rust_slabPool_init_from_world
    {elfBytes : List (BitVec 8)}
    {LoadedCtx WritableInit AppWritableInit : SepProp}
    {pl : LinkPlacement}
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (cfg : Mallocng.Pure.SlabPoolBounds)
    (physAlloc slotsAlloc physReserve slotsReserve physInit slotsInit : Nat)
    (hcarve : ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hwritable : WritableInit ⊢ AppWritableInit ∗ MallocngGlobalsInit pl)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hwf : img.WellFormed = true)
    (hentry : img.entry = entry)
    (hentry_min : MMAP_MIN_ADDR ≤ entry.toNat)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0)
    (hphys_avail : physAlloc + physReserve ≤ inputs.init.physMemAvail)
    (hphys_lo : cfg.physInit ≤ physAlloc)
    (hphys_alloc_hi : physAlloc ≤ maxHeapPhysInit .gib2)
    (hphys_hi : physInit ≤ 260000000)
    (hslots_avail : slotsAlloc + slotsReserve ≤ 130800)
    (hslots_lo : cfg.slotsInit ≤ slotsAlloc)
    (hslots_hi : slotsInit ≤ 1344) :
    fullStateWorldAt .gib2 s0 ⊢
      |==> ∃ₛ (γ γTemp : GName),
        LoadedCtx ∗
        regsOwn (initMachineRegs s0.sp) ∗
        ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
        StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
        AppWritableInit ∗
        tpidrOwn .full 0#64 ∗
        SlabPoolWrapHeapCore cfg γ γTemp pl physInit slotsInit ∗
        physMem physReserve ∗
        physMem (inputs.init.physMemAvail - physAlloc - physReserve) ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        vaSlotsAt .gib2 slotsReserve ∗
        vaSlotsAt .gib2 (130800 - slotsAlloc - slotsReserve) ∗
        sigActionsOwn (fun _ => {}) ∗
        sigAltStackOwn {} ∗
        sigMaskOwn 0#64 ∗
        sigPendingOwn 0#64 ∗
        stdinStream inputs.stdin ∗
        fdOwn 1#64 .full stdioOutFdEntry ∗
        fdOwn 2#64 .full stdioOutFdEntry ∗
        stdoutStream [] ∗
        stderrStream [] ∗
        fsEntries .full (initFsState inputs).entries := by
  obtain ⟨hbrk_min, hbrk_va⟩ :=
    VerifiedLibraries.Mallocng.Gib2Bridge.brk_bounds_of_wellFormed hwf hentry hentry_min hbrk
  have hworld := world_init_with_sigs_of_carve_static_gib2
    hcarve hparse hentry hphdr hphent hphnum hbrk hvalid hload
  have hheap := slabPoolWrap_init_heapCore cfg pl img.brkStart physAlloc slotsAlloc physInit slotsInit
    hbrk_min hbrk_va hphys_lo hphys_hi hphys_alloc_hi hslots_lo hslots_hi
  have hphys_eq :
      physMem inputs.init.physMemAvail =
        (physMem physAlloc ∗ physMem physReserve ∗
          physMem (inputs.init.physMemAvail - physAlloc - physReserve)) := by
    have hsum : inputs.init.physMemAvail =
        physAlloc + (physReserve + (inputs.init.physMemAvail - physAlloc - physReserve)) := by omega
    conv => lhs; rw [hsum]
    rw [physMem_add, physMem_add]
  have hslots_eq :
      vaSlotsAt .gib2 130800 =
        (vaSlotsAt .gib2 slotsAlloc ∗ vaSlotsAt .gib2 slotsReserve ∗
          vaSlotsAt .gib2 (130800 - slotsAlloc - slotsReserve)) := by
    have hsum : (130800 : Nat) =
        slotsAlloc + (slotsReserve + (130800 - slotsAlloc - slotsReserve)) := by omega
    conv => lhs; rw [hsum]
    rw [vaSlotsAt_add, vaSlotsAt_add]
  refine Entails.trans hworld (bupd_bind ?_)
  rw [hphys_eq, hslots_eq]
  let Rest : SepProp :=
    LoadedCtx ∗ regsOwn (initMachineRegs s0.sp) ∗
    ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
    StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
    AppWritableInit ∗ tpidrOwn .full 0#64 ∗
    physMem physReserve ∗ physMem (inputs.init.physMemAvail - physAlloc - physReserve) ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    vaSlotsAt .gib2 slotsReserve ∗ vaSlotsAt .gib2 (130800 - slotsAlloc - slotsReserve) ∗
    sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
    stdinStream inputs.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗ stdoutStream [] ∗ stderrStream [] ∗
    fsEntries .full (initFsState inputs).entries
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ hwritable)))))
    (Entails.trans
      (show _ ⊢ ((MallocngGlobalsInit pl ∗ brkOwn img.brkStart img.brkStart ∗
          physMem physAlloc ∗ vaSlotsAt .gib2 slotsAlloc) ∗ Rest) by
        dsimp only [Rest]; sep_perm)
      (Entails.trans (sepConj_mono_left Rest hheap)
        (Entails.trans (bupd_frame_r _ Rest) (bupd_mono ?_))))
  simp only [sepExists_sepConj_left]
  refine sepExists_mono fun γ => sepExists_mono fun γTemp => ?_
  dsimp only [Rest]
  sep_perm

/-! ## 4. CRT-Parametric Turnkey Rust `.gib2` `SlabPool` `ElfRunsTo` Bridge -/

/-- Turnkey whole-binary `ElfRunsTo` bridge at `VaGranularity.gib2` backed by
    `mkSlabPoolMallocngIface`, with full signal state (`sigActionsOwn`, `sigAltStackOwn`,
    `sigMaskOwn`, `sigPendingOwn`) and the `lang_start_internal` altstack reserve
    (`physMem (altStackTotalPgLen auxPairs)` and `vaSlotsAt .gib2 2`) already carved out.
    CRT/start-parametric so callers can plug in either `muslRust_execve_start_reaches` or a
    custom relational `_start`. -/
theorem rust_gib2_slabPool_elfRunsTo
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit AppWritableInit : SepProp}
    {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {ePhnum : Nat}
    (cfg : Mallocng.Pure.SlabPoolBounds := Mallocng.Pure.DEFAULT_SLAB_BOUNDS)
    (hcfg : SlabPoolBoundsOk cfg := by
      first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (physAlloc slotsAlloc : Nat)
    (physInit slotsInit : ProcessInputs → Nat)
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = ePhnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hentry_min : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hpl_m : MallocngPlacement pl)
    (hpl_deps : MuslAllocDepsPlacement pl)
    (hloaded_m : LoadedCtx ⊢ MallocngLoadedAtoms pl ∗ MuslAllocDepsCtx pl)
    (hwritable : WritableInit ⊢ AppWritableInit ∗ MallocngGlobalsInit pl)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hphys_avail : ∀ inputs, pre inputs →
      physAlloc + Mallocng.Pure.ALTSTACK_MAX_PHYS ≤ inputs.init.physMemAvail)
    (hphys_lo : cfg.physInit ≤ physAlloc)
    (hphys_alloc_hi : physAlloc ≤ maxHeapPhysInit .gib2)
    (hphys_hi : ∀ inputs, pre inputs → physInit inputs ≤ 260000000)
    (hslots_avail : slotsAlloc + 2 ≤ 130800)
    (hslots_lo : cfg.slotsInit ≤ slotsAlloc)
    (hslots_hi : ∀ inputs, pre inputs → slotsInit inputs ≤ 1344)
    (hrun : ∀ (inputs : ProcessInputs) (s0 : State) (γ γTemp : GName),
      pre inputs →
      inputs.Valid →
      s0.sp = execveInitialSp inputs →
      0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs →
      let muslDeps := mkMuslAllocDepsGib2 (post inputs) hpl_deps
      let auxvPtr := execveAuxvPtr s0.sp inputs
      let auxPairs := execveAuxvEntries inputs phdrAddr 56 ePhnum entryAddr
      let randPtr := execveRandomAddr inputs
      let m := mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr auxPairs randPtr
        inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound .gib2 →
      altStackTotalPgLen auxPairs ≤ 528384 →
      HasBlockVaLimit m →
      ((LoadedCtx ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxPairs randPtr
          inputs.init.auxv.randomBytes 0#8) ⊢ m.Ctx) →
      Reaches (post inputs) entryAddr
        (LoadedCtx ∗
         regsOwn (initMachineRegs s0.sp) ∗
         ExecveStackLayout s0.sp inputs phdrAddr 56 ePhnum entryAddr ∗
         StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
         AppWritableInit ∗
         tpidrOwn .full 0#64 ∗
         m.HeapCore (physInit inputs) (slotsInit inputs) ∗
         physMem (altStackTotalPgLen auxPairs) ∗
         physMem (inputs.init.physMemAvail - physAlloc - altStackTotalPgLen auxPairs) ∗
         fdCredit (FsState.maxOpenFds - 3) ∗
         vaSlotsAt .gib2 2 ∗
         vaSlotsAt .gib2 (130800 - slotsAlloc - 2) ∗
         sigActionsOwn (fun _ => {}) ∗
         sigAltStackOwn {} ∗
         sigMaskOwn 0#64 ∗
         sigPendingOwn 0#64 ∗
         stdinStream inputs.stdin ∗
         fdOwn 1#64 .full stdioOutFdEntry ∗
         fdOwn 2#64 .full stdioOutFdEntry ∗
         stdoutStream [] ∗
         stderrStream [] ∗
         fsEntries .full (initFsState inputs).entries)
        (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem := by
  rcases hparse_ok with ⟨img, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩
  refine elfRunsTo_of_loadState_reaches_at .gib2 (post := post) hparse hbrk hvalid ?_
  intro inputs s0 hpre hload
  have hv := hvalid inputs hpre
  have hs0 := loadState_state_props hv hbrk hload
  have hsp_eq : s0.sp = execveInitialSp inputs := hs0.2.2.2.1
  have hcap_ge : 0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hs0.2.2.2.2.2.2.1
  let auxPairs := execveAuxvEntries inputs phdrAddr 56 ePhnum entryAddr
  obtain ⟨haux51, halt_le⟩ :=
    lookupAuxv51_and_altStack_bounds_gib2 (phdrAddr := phdrAddr) (phnum := ePhnum)
      (entryAddr := entryAddr) hv
  have hphys_res_avail : physAlloc + altStackTotalPgLen auxPairs ≤ inputs.init.physMemAvail := by
    have hmax := hphys_avail inputs hpre
    have halt_def : Mallocng.Pure.ALTSTACK_MAX_PHYS = 528384 := rfl
    dsimp only [auxPairs] at halt_le ⊢
    omega
  rw [hentry]
  refine Reaches.bupd_left
    (gib2_rust_slabPool_init_from_world cfg physAlloc slotsAlloc
      (altStackTotalPgLen auxPairs) 2 (physInit inputs) (slotsInit inputs)
      (fun hp hl => hcarve hp hl) hwritable hparse hwf hentry hentry_min hphdr hphent hphnum hbrk
      hv hload hphys_res_avail hphys_lo hphys_alloc_hi (hphys_hi inputs hpre) hslots_avail
      hslots_lo (hslots_hi inputs hpre)) ?_
  refine Reaches.exists_left fun γ => Reaches.exists_left fun γTemp => ?_
  let muslDeps := mkMuslAllocDepsGib2 (post inputs) hpl_deps
  let auxvPtr := execveAuxvPtr s0.sp inputs
  let randPtr := execveRandomAddr inputs
  let m := mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr auxPairs randPtr
    inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
  have hva : HasBlockVaLimit m :=
    slabPoolMallocngIface_hasBlockVaLimit hpl_m muslDeps auxvPtr auxPairs randPtr
      inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
  have hm_ctx :
      (LoadedCtx ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxPairs randPtr
        inputs.init.auxv.randomBytes 0#8) ⊢ m.Ctx := by
    have h1 := mkSlabPoolMallocngIface_ctx_of_loaded hpl_m muslDeps auxvPtr auxPairs randPtr
      inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
    rw [mkMuslAllocDepsGib2_ctx] at h1
    exact Entails.trans (sepConj_mono_left _ hloaded_m)
      (Entails.trans (by sep_perm) h1)
  have hcore_eq :
      m.HeapCore (physInit inputs) (slotsInit inputs) =
        SlabPoolWrapHeapCore cfg γ γTemp pl (physInit inputs) (slotsInit inputs) := by
    dsimp only [m]
    rw [mkSlabPoolMallocngIface_HeapCore]
  rw [← hcore_eq]
  exact hrun inputs s0 γ γTemp hpre hv hsp_eq hcap_ge haux51 halt_le hva hm_ctx

/-! ## 5. Turnkey `MuslRust` Execve `.gib2` `SlabPool` `ElfRunsTo` Bridge -/

/-- Turnkey whole-binary `ElfRunsTo` bridge at `VaGranularity.gib2` composing
    `rust_gib2_slabPool_elfRunsTo` directly with `MuslRust.muslRust_execve_start_reaches` for
    binaries using the standard `MuslRust` CRT (`MuslRustStartupPlacement`,
    `MuslRustTlsPhdrLayout`, and `MuslRustExecveHooks`). Eliminates all `.gib2` world carve,
    `physMem`/`vaSlots` split, `SlabPoolWrapHeapCore` init, `memset`/`memcpy`, and
    `MallocngLibcAuxvCtx` boilerplate. -/
theorem rust_gib2_execve_elfRunsTo
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit AppWritableInit : SepProp}
    [SepPersistent LoadedCtx]
    {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {ePhnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (cfg : Mallocng.Pure.SlabPoolBounds := Mallocng.Pure.DEFAULT_SLAB_BOUNDS)
    (hcfg : SlabPoolBoundsOk cfg := by
      first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (physAlloc slotsAlloc : Nat)
    (physInit slotsInit : ProcessInputs → Nat)
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = ePhnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hentry_start : entryAddr = pl.atomAddr startAtom.id)
    (hentry_min : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hpl_startup : MuslRustStartupPlacement pl)
    (hpl_leaves : MuslRustLeavesPlacement pl)
    (hpl_m : MallocngPlacement pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr ePhnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hloaded_m : LoadedCtx ⊢ MallocngLoadedAtoms pl ∗ MuslRustLeavesCtx pl)
    (hloaded_phdr : LoadedCtx ⊢
      ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes)
    (hwritable : WritableInit ⊢
      AppWritableInit ∗ MuslRustStartupGlobalsInit pl ∗ MallocngGlobalsInit pl)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hphys_avail : ∀ inputs, pre inputs →
      physAlloc + Mallocng.Pure.ALTSTACK_MAX_PHYS ≤ inputs.init.physMemAvail)
    (hphys_lo : cfg.physInit ≤ physAlloc)
    (hphys_alloc_hi : physAlloc ≤ maxHeapPhysInit .gib2)
    (hphys_hi : ∀ inputs, pre inputs → physInit inputs ≤ 260000000)
    (hslots_avail : slotsAlloc + 2 ≤ 130800)
    (hslots_lo : cfg.slotsInit ≤ slotsAlloc)
    (hslots_hi : ∀ inputs, pre inputs → slotsInit inputs ≤ 1344)
    (hrun : ∀ (inputs : ProcessInputs) (s0 : State) (γ γTemp : GName),
      pre inputs →
      inputs.Valid →
      s0.sp = execveInitialSp inputs →
      0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs →
      let muslDeps := mkMuslAllocDepsOfLeavesGib2 (post inputs) hpl_leaves
      let auxvPtr := execveAuxvPtr s0.sp inputs
      let auxPairs := execveAuxvEntries inputs phdrAddr 56 ePhnum entryAddr
      let randPtr := execveRandomAddr inputs
      let m := mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr auxPairs randPtr
        inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
      let ctx := LoadedCtx ∗ ExecveStackLayout s0.sp inputs phdrAddr 56 ePhnum entryAddr
      let ctxPost := ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
      let R :=
        AppWritableInit ∗
        m.HeapCore (physInit inputs) (slotsInit inputs) ∗
        physMem (altStackTotalPgLen auxPairs) ∗
        physMem (inputs.init.physMemAvail - physAlloc - altStackTotalPgLen auxPairs) ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        vaSlotsAt .gib2 2 ∗
        vaSlotsAt .gib2 (130800 - slotsAlloc - 2) ∗
        sigActionsOwn (fun _ => {}) ∗
        sigAltStackOwn {} ∗
        sigMaskOwn 0#64 ∗
        sigPendingOwn 0#64 ∗
        stdinStream inputs.stdin ∗
        fdOwn 1#64 .full stdioOutFdEntry ∗
        fdOwn 2#64 .full stdioOutFdEntry ∗
        stdoutStream [] ∗
        stderrStream [] ∗
        fsEntries .full (initFsState inputs).entries
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound .gib2 →
      altStackTotalPgLen auxPairs ≤ 528384 →
      HasBlockVaLimit m →
      (ctxPost ⊢ m.Ctx) →
      ∃ (hk : MuslRustExecveHooks (post inputs) pl ctxPost)
        (mainSpec : AbiSpec) (R_main R_exit : SepProp),
        (ctx ⊢ MuslRustStartupCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0) ∧
        max 544 (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤
          s0.sp.toNat - execveStackBaseNat inputs ∧
        (MuslRustPostInitState pl s0.sp inputs phdrAddr tdataVaddr phdrBytes tdataBytes ⊢ hk.P0) ∧
        AbiCallOk (post inputs) (pl.symAddr "main") ctxPost mainSpec ∧
        mainSpec.FrameX30 ∧
        (∀ rb_in : MachineRegs,
          inputs.Valid →
          rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
          rb_in.x1 = execveArgvPtr s0.sp →
          rb_in.x2 = execveEnvpPtr s0.sp inputs →
          (ExecveStackLayout s0.sp inputs phdrAddr 56 ePhnum entryAddr ∗ hk.P3 ∗ R) ⊢
            mainSpec.pre rb_in ∗ R_main) ∧
        (∀ rb_in rb_main : MachineRegs,
          CalleeSavedPreserved rb_in rb_main →
          inputs.Valid →
          rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
          rb_in.x1 = execveArgvPtr s0.sp →
          rb_in.x2 = execveEnvpPtr s0.sp inputs →
          (mainSpec.post rb_in rb_main ∗ R_main) ⊢
            ⌜∀ fs : FsState, fs.entries = hk.entries →
              post inputs
                { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 0xff#64,
                  signal := none,
                  stdout := hk.outBytes,
                  stderr := hk.errBytes,
                  fs := fs }⌝ ∗
            hk.QFini0 ∗
            stdoutStream hk.outBytes ∗
            stderrStream hk.errBytes ∗
            fsEntries hk.dqFs hk.entries ∗
            R_exit)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem := by
  have hpl_deps : MuslAllocDepsPlacement pl := muslAllocDepsPlacement_of_leaves hpl_leaves
  have hloaded_deps : LoadedCtx ⊢ MallocngLoadedAtoms pl ∗ MuslAllocDepsCtx pl :=
    Entails.trans hloaded_m (sepConj_mono_right _ (MuslRustLeavesCtx_allocDeps pl))
  have hwrit_split :
      WritableInit ⊢ (AppWritableInit ∗ MuslRustStartupGlobalsInit pl) ∗ MallocngGlobalsInit pl :=
    Entails.trans hwritable (by sep_perm)
  refine rust_gib2_slabPool_elfRunsTo cfg hcfg physAlloc slotsAlloc physInit slotsInit
    hparse_ok hentry_min hcarve hpl_m hpl_deps hloaded_deps hwrit_split
    hvalid hphys_avail hphys_lo hphys_alloc_hi hphys_hi hslots_avail hslots_lo hslots_hi ?_
  intro inputs s0 γ γTemp hpre hv hsp_eq hcap_ge muslDeps auxvPtr auxPairs randPtr m
    haux51 halt_le hva hm_ctx
  let E := ExecveStackLayout s0.sp inputs phdrAddr 56 ePhnum entryAddr
  let ctx := LoadedCtx ∗ E
  let ctxPost := ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
  have hm_ctxPost : ctxPost ⊢ m.Ctx := by
    have haux_of := mallocngLibcAuxvCtx_of_execve (pl.symAddr "__libc") s0.sp inputs phdrAddr
      ePhnum entryAddr
    refine Entails.trans
      (show ctxPost ⊢ LoadedCtx ∗ (E ∗ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr 0#8) by
        dsimp only [ctxPost, ctx, E, auxvPtr]; sep_perm)
      (Entails.trans (sepConj_mono_right LoadedCtx haux_of)
        (Entails.trans (show _ ⊢ LoadedCtx ∗
            MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxPairs randPtr
              inputs.init.auxv.randomBytes 0#8 by sep_cancel) hm_ctx))
  obtain ⟨hk, mainSpec, R_main, R_exit, hctx_start, hcap, hinit_post, hmain, hmain_x30,
      hmain_pre, hmain_post⟩ :=
    hrun inputs s0 γ γTemp hpre hv hsp_eq hcap_ge haux51 halt_le hva hm_ctxPost
  have hmemset :
      AbiCallOk (post inputs) (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec :=
    AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel)
      (MuslRust.memset_uninit_sym_ok hpl_leaves.sym_memset)
  have hmemcpy :
      AbiCallOk (post inputs) (pl.symAddr "memcpy") (initLibcRustCtx pl)
        (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes) :=
    AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel)
      (MuslRust.memcpy_sym_ok .discarded (List.replicate 48 0#8) tdataBytes hpl_leaves.sym_memcpy)
  conv => arg 2; rw [hentry_start]
  have hstart := muslRust_execve_start_reaches
    (rb := initMachineRegs s0.sp) (oldTp := 0#64) (post := fun _ => ⌜False⌝)
    hpl_startup htls hk hctx_start hcap hmemset hmemcpy hinit_post
    hmain hmain_x30 hmain_pre hmain_post
  refine Reaches.mono_pre ?_ hstart
  have hdupL : LoadedCtx ⊢ LoadedCtx ∗ (ptsTo phdrAddr .discarded phdrBytes ∗
      ptsTo tdataVaddr .discarded tdataBytes) :=
    Entails.trans (Entails.of_eq (pers_dup LoadedCtx)) (sepConj_mono_right _ hloaded_phdr)
  have hdupE : E ⊢ E ∗ E := Entails.of_eq (pers_dup E)
  refine Entails.trans
    (sepConj_mono hdupL (sepConj_mono_right _ (sepConj_mono_left _ hdupE))) ?_
  dsimp only [ctx, E, auxPairs, m, muslDeps]
  sep_perm

end

end VerifiedLibraries.RustStd.Gib2Bridge
