/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.WorldInit
public import VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.MuslAllocDeps
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolIface
public import VerifiedLibraries.Mallocng.Proofs.Deps
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Process.ElfInit

/-!
# Placement-Generic C `.gib2` `SlabPool` Startup Bridge (`VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.CStartup`)

CRT-agnostic whole-binary `ElfRunsTo` startup assembly at `VaGranularity.gib2` backed by
`VerifiedLibraries.Mallocng`'s `SlabPoolWrapHeap` (`mkSlabPoolMallocngIface`):
- `brk_bounds_of_wellFormed`: derives `MMAP_MIN_ADDR ≤ img.brkStart ≤ USER_VA_LIMIT - 2^40` from `img.WellFormed`,
- `abiCallOk_ctx_to_pre`: moves a persistent post-init context `ctxPost` into `spec.pre` (for CRTs like `VerifiedLibraries.Musl.musl_crt_execve_start_reaches` whose `main` hook takes fixed `ctx`),
- `gib2_slabPool_init_from_world`: allocates ghost maps `(γ, γTemp)` and Phase-1 `SlabPoolWrapHeapCore` from `WorldInitGib2Ok`,
- `gib2_slabPool_elfRunsTo`: turnkey whole-binary `ElfRunsTo` bridge handing `m := mkSlabPoolMallocngIface ...`, `m.HeapCore`, `HasBlockVaLimit m`, and `LoadedCtx ∗ MallocngLibcAuxvCtx ... ⊢ m.Ctx` to any CRT `_start` → `main` proof.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Gib2Bridge

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process
open VerifiedLibraries.MuslRust VerifiedLibraries.Mallocng

public section

/-- Derive the `brk` lower and upper bounds required by `slabPoolWrap_init_heapCore`
    from `ElfImage.WellFormed = true`, `MMAP_MIN_ADDR ≤ entry`, and `brkStart ≤ STACK_BASE_MIN`. -/
theorem brk_bounds_of_wellFormed {img : ElfImage} {entryAddr : BitVec 64}
    (hwf : img.WellFormed = true)
    (hentry : img.entry = entryAddr)
    (hentry_min : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hbrk_hi : img.brkStart.toNat ≤ STACK_BASE_MIN) :
    MMAP_MIN_ADDR ≤ img.brkStart.toNat ∧ img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT := by
  have hwf' := hwf
  unfold ElfImage.WellFormed ElfImage.WellFormedFor at hwf'
  simp only [Bool.and_eq_true] at hwf'
  have hentry_in : entryInExecRegionFor arm64ElfCfg img.entry img.segments = true := hwf'.1.1.2
  have hall : img.segments.all (fun r => decide (r.start.toNat + r.bytes.length ≤ img.brkStart.toNat)) = true :=
    hwf'.2
  unfold entryInExecRegionFor at hentry_in
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hentry_in
  rcases hentry_in.2 with ⟨r, hr_mem, _, hle_end⟩
  rw [List.all_eq_true] at hall
  have hr_brk : r.start.toNat + r.bytes.length ≤ img.brkStart.toNat := of_decide_eq_true (hall r hr_mem)
  rw [hentry] at hle_end
  refine ⟨by omega, ?_⟩
  unfold STACK_BASE_MIN USER_VA_LIMIT at *
  omega

/-- Move a persistent post-init context `ctxPost` from `AbiCallOk onExit entry (ctx ∗ ctxPost) spec`
    into `spec.pre` (preserving `FrameX30`), allowing CRTs with fixed `ctx` to receive post-init
    persistent facts such as `MallocngLibcAuxvCtx`. -/
theorem abiCallOk_ctx_to_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx ctxPost : SepProp} [SepPersistent ctx] [SepPersistent ctxPost]
    {spec : AbiSpec}
    (hok : AbiCallOk onExit entry (ctx ∗ ctxPost) spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ctxPost ∗ spec.pre rb
        post := spec.post } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only []
  have h := hok rb spec.stackNeed hsp (Nat.le_refl _)
  exact Reaches.mono_pre (by sep_perm) h

/-- Initialize a Phase-1 `.gib2` `SlabPoolWrapHeapCore` (`γ`, `γTemp`) directly from
    `WorldInitGib2Ok`, splitting `physMem` into `physAlloc` + remainder and `vaSlotsAt .gib2 130800`
    into `slotsAlloc` + remainder. -/
theorem gib2_slabPool_init_from_world
    {elfBytes : List (BitVec 8)} {LoadedCtx WritableInit AppWritableInit : SepProp}
    {pl : LinkPlacement} {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (cfg : Pure.SlabPoolBounds)
    (physAlloc slotsAlloc physInit slotsInit : Nat)
    (hworld : WorldInitGib2Ok elfBytes LoadedCtx WritableInit)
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
    (hphys_avail : physAlloc ≤ inputs.init.physMemAvail)
    (hphys_lo : cfg.physInit ≤ physAlloc)
    (hphys_alloc_hi : physAlloc ≤ maxHeapPhysInit .gib2)
    (hphys_hi : physInit ≤ 260000000)
    (hslots_avail : slotsAlloc ≤ 130800)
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
        physMem (inputs.init.physMemAvail - physAlloc) ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        vaSlotsAt .gib2 (130800 - slotsAlloc) ∗
        sigAltStackOwn {} ∗
        stdinStream inputs.stdin ∗
        fdOwn 1#64 .full stdioOutFdEntry ∗
        fdOwn 2#64 .full stdioOutFdEntry ∗
        stdoutStream [] ∗
        stderrStream [] ∗
        fsEntries .full (initFsState inputs).entries := by
  have ⟨hbrk_min, hbrk_lim⟩ := brk_bounds_of_wellFormed hwf hentry hentry_min hbrk
  have hinit := hworld hparse hentry hphdr hphent hphnum hbrk hvalid hload
  refine Entails.trans hinit (bupd_bind ?_)
  have hphys_eq : inputs.init.physMemAvail = physAlloc + (inputs.init.physMemAvail - physAlloc) := by
    omega
  have hslots_eq : (130800 : Nat) = slotsAlloc + (130800 - slotsAlloc) := by omega
  have hphys_split : physMem inputs.init.physMemAvail =
      (physMem physAlloc ∗ physMem (inputs.init.physMemAvail - physAlloc)) := by
    calc physMem inputs.init.physMemAvail
      _ = physMem (physAlloc + (inputs.init.physMemAvail - physAlloc)) := by rw [← hphys_eq]
      _ = physMem physAlloc ∗ physMem (inputs.init.physMemAvail - physAlloc) :=
        physMem_add physAlloc (inputs.init.physMemAvail - physAlloc)
  have hslots_split : vaSlotsAt .gib2 130800 =
      (vaSlotsAt .gib2 slotsAlloc ∗ vaSlotsAt .gib2 (130800 - slotsAlloc)) := by
    calc vaSlotsAt .gib2 130800
      _ = vaSlotsAt .gib2 (slotsAlloc + (130800 - slotsAlloc)) := by rw [← hslots_eq]
      _ = vaSlotsAt .gib2 slotsAlloc ∗ vaSlotsAt .gib2 (130800 - slotsAlloc) :=
        vaSlotsAt_add .gib2 slotsAlloc (130800 - slotsAlloc)
  rw [hphys_split, hslots_split]
  have hprep :
      (LoadedCtx ∗
       regsOwn (initMachineRegs s0.sp) ∗
       ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
       StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
       WritableInit ∗
       tpidrOwn .full 0#64 ∗
       brkOwn img.brkStart img.brkStart ∗
       (physMem physAlloc ∗ physMem (inputs.init.physMemAvail - physAlloc)) ∗
       fdCredit (FsState.maxOpenFds - 3) ∗
       (vaSlotsAt .gib2 slotsAlloc ∗ vaSlotsAt .gib2 (130800 - slotsAlloc)) ∗
       sigAltStackOwn {} ∗
       stdinStream inputs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stdoutStream [] ∗
       stderrStream [] ∗
       fsEntries .full (initFsState inputs).entries) ⊢
      ((MallocngGlobalsInit pl ∗
        brkOwn img.brkStart img.brkStart ∗
        physMem physAlloc ∗
        vaSlotsAt .gib2 slotsAlloc) ∗
       (LoadedCtx ∗
        regsOwn (initMachineRegs s0.sp) ∗
        ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
        StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
        AppWritableInit ∗
        tpidrOwn .full 0#64 ∗
        physMem (inputs.init.physMemAvail - physAlloc) ∗
        fdCredit (FsState.maxOpenFds - 3) ∗
        vaSlotsAt .gib2 (130800 - slotsAlloc) ∗
        sigAltStackOwn {} ∗
        stdinStream inputs.stdin ∗
        fdOwn 1#64 .full stdioOutFdEntry ∗
        fdOwn 2#64 .full stdioOutFdEntry ∗
        stdoutStream [] ∗
        stderrStream [] ∗
        fsEntries .full (initFsState inputs).entries)) := by
    refine Entails.trans (Q := WritableInit ∗
      (LoadedCtx ∗
       regsOwn (initMachineRegs s0.sp) ∗
       ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
       StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
       tpidrOwn .full 0#64 ∗
       brkOwn img.brkStart img.brkStart ∗
       physMem physAlloc ∗ physMem (inputs.init.physMemAvail - physAlloc) ∗
       fdCredit (FsState.maxOpenFds - 3) ∗
       vaSlotsAt .gib2 slotsAlloc ∗ vaSlotsAt .gib2 (130800 - slotsAlloc) ∗
       sigAltStackOwn {} ∗
       stdinStream inputs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stdoutStream [] ∗
       stderrStream [] ∗
       fsEntries .full (initFsState inputs).entries)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono hwritable Entails.rfl) ?_
    sep_perm
  refine Entails.trans hprep ?_
  have hslab := slabPoolWrap_init_heapCore cfg pl img.brkStart physAlloc slotsAlloc
    physInit slotsInit hbrk_min hbrk_lim hphys_lo hphys_hi hphys_alloc_hi hslots_lo hslots_hi
  refine Entails.trans (sepConj_mono hslab Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γ => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γTemp => ?_
  sep_perm

/-- Turnkey CRT-agnostic whole-binary `ElfRunsTo` bridge at `VaGranularity.gib2` backed by
    `mkSlabPoolMallocngIface`. Hands each run's `m`, `HasBlockVaLimit m`, and `LoadedCtx ∗
    MallocngLibcAuxvCtx ... ⊢ m.Ctx` directly to `hrun`. -/
theorem gib2_slabPool_elfRunsTo
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit AppWritableInit : SepProp}
    {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {ePhnum : Nat}
    (cfg : Pure.SlabPoolBounds := Pure.DEFAULT_SLAB_BOUNDS)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (physAlloc slotsAlloc physInit slotsInit : Nat)
    (hparse_ok : ∃ img : ElfImage,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entryAddr ∧
      img.phdrVaddr = phdrAddr ∧
      img.phent = 56 ∧
      img.phnum = ePhnum ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hentry_min : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hworld : WorldInitGib2Ok elfBytes LoadedCtx WritableInit)
    (hpl_m : MallocngPlacement pl)
    (hpl_deps : MuslAllocDepsPlacement pl)
    (hloaded_m : LoadedCtx ⊢ MallocngLoadedAtoms pl ∗ MuslAllocDepsCtx pl)
    (hwritable : WritableInit ⊢ AppWritableInit ∗ MallocngGlobalsInit pl)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hphys_avail : ∀ inputs, pre inputs → physAlloc ≤ inputs.init.physMemAvail)
    (hphys_lo : cfg.physInit ≤ physAlloc)
    (hphys_alloc_hi : physAlloc ≤ maxHeapPhysInit .gib2)
    (hphys_hi : physInit ≤ 260000000)
    (hslots_avail : slotsAlloc ≤ 130800)
    (hslots_lo : cfg.slotsInit ≤ slotsAlloc)
    (hslots_hi : slotsInit ≤ 1344)
    (hrun : ∀ (inputs : ProcessInputs) (s0 : State) (γ γTemp : GName),
      pre inputs →
      inputs.Valid →
      let muslDeps := mkMuslAllocDepsGib2 (post inputs) hpl_deps
      let auxvPtr := execveAuxvPtr s0.sp inputs
      let auxPairs := execveAuxvEntries inputs phdrAddr 56 ePhnum entryAddr
      let randPtr := execveRandomAddr inputs
      let m := mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr auxPairs randPtr
        inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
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
         m.HeapCore physInit slotsInit ∗
         physMem (inputs.init.physMemAvail - physAlloc) ∗
         fdCredit (FsState.maxOpenFds - 3) ∗
         vaSlotsAt .gib2 (130800 - slotsAlloc) ∗
         sigAltStackOwn {} ∗
         stdinStream inputs.stdin ∗
         fdOwn 1#64 .full stdioOutFdEntry ∗
         fdOwn 2#64 .full stdioOutFdEntry ∗
         stdoutStream [] ∗
         stderrStream [] ∗
         fsEntries .full (initFsState inputs).entries)
        (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem := by
  rcases hparse_ok with ⟨img, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩
  refine elfRunsTo_of_loadState_reaches_at .gib2 hparse hbrk hvalid ?_
  intro inputs s0 hpre hload
  have hval := hvalid inputs hpre
  rw [hentry]
  have hinit := gib2_slabPool_init_from_world cfg physAlloc slotsAlloc physInit slotsInit
    hworld hwritable hparse hwf hentry hentry_min hphdr hphent hphnum hbrk hval hload
    (hphys_avail inputs hpre) hphys_lo hphys_alloc_hi hphys_hi hslots_avail hslots_lo hslots_hi
  refine Reaches.bupd_left hinit ?_
  refine Reaches.exists_left fun γ => Reaches.exists_left fun γTemp => ?_
  let muslDeps := mkMuslAllocDepsGib2 (post inputs) hpl_deps
  let auxvPtr := execveAuxvPtr s0.sp inputs
  let auxPairs := execveAuxvEntries inputs phdrAddr 56 ePhnum entryAddr
  let randPtr := execveRandomAddr inputs
  let m := mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr auxPairs randPtr
    inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
  have hvalim : HasBlockVaLimit m :=
    slabPoolMallocngIface_hasBlockVaLimit hpl_m muslDeps auxvPtr auxPairs randPtr
      inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
  have hmctx :
      (LoadedCtx ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxPairs randPtr
        inputs.init.auxv.randomBytes 0#8) ⊢ m.Ctx := by
    have h1 := mkSlabPoolMallocngIface_ctx_of_loaded hpl_m muslDeps auxvPtr auxPairs randPtr
      inputs.init.auxv.randomBytes 0#8 γ γTemp cfg hcfg
    rw [mkMuslAllocDepsGib2_ctx] at h1
    refine Entails.trans (sepConj_mono hloaded_m Entails.rfl) ?_
    refine Entails.trans ?_ h1
    sep_perm
  have h := hrun inputs s0 γ γTemp hpre hval hvalim hmctx
  rw [mkSlabPoolMallocngIface_HeapCore] at h
  exact h

end

end VerifiedLibraries.Mallocng.Gib2Bridge
