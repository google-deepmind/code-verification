/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Mathlib.Tactic.Set
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux

/-!
# Memory, VM-Syscall, Shadow-Projection, and Hook-Return Soundness (`PartialEvalSoundMem`)

100% spec-free memory and state-transition soundness lemmas for `PartialEvalSoundCore`:
1. Register, SIMD, PC, flag, OS, and writeback agreement preservation + `GuardedStaticMapped`;
2. `ResolvedAddr` byte/word/SIMD/C-string read and write soundness (`MemAgrees`, `KeepsFrozen`,
   `GuardedPreserved`, `GuardedStaticMapped`);
3. Virtual-memory syscall `MemAgrees` lemmas (`brk`, static/relocatable `munmap`, fixed/demonic
   non-fixed `mmap`, `mprotect`);
4. Concrete shadow-state projection `mkShadowState` enabling zero-duplication reuse of unchanged
   `FastEval` soundness theorems;
5. Spec-free `PartialHookPost`, `applyHookReturn_agrees`, and `initPartialState_agrees_of_fast`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem

private theorem ite_true_of {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp only [eq_true h, ↓reduceIte]

private theorem ite_false_of {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp only [eq_false h, ↓reduceIte]

open Arm64 Arm64.Mem Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
open Symbolic.BugInjection.Proofs.CliExec.FastEval
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux

/-! ## 1. State-Update, Tag-Construction, and `GuardedStaticMapped` Lemmas -/

/-- Side invariant asserting that every byte in every range of `ps.guardedStatic` lies within
`[0, USER_VA_LIMIT)` and is mapped in `ps.fs.mem`. Guaranteed vacuously when `ps.guardedStatic = []`,
and guarantees that active relocatable `mmap` regions (which are disjoint from all mapped static
addresses by `relDisjointStatic`) can never collide with guarded static bytes (e.g. `STORAGE.0`). -/
@[expose] def GuardedStaticMapped (ps : PartialFastState) : Prop :=
  ∀ p ∈ ps.guardedStatic,
    p.1.toNat + p.2 ≤ USER_VA_LIMIT ∧
    ∀ a : BitVec 64, p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2 →
      (ps.fs.mem.perm a).mapped = true

theorem guardedStaticMapped_nil {ps : PartialFastState} (h : ps.guardedStatic = []) :
    GuardedStaticMapped ps := by
  intro p hp; rw [h] at hp; cases hp

theorem guardedStaticMapped_congr_perm {ps1 ps2 : PartialFastState}
    (hgs : ps2.guardedStatic = ps1.guardedStatic)
    (hperm : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT →
      (ps1.fs.mem.perm a).mapped = true → (ps2.fs.mem.perm a).mapped = true)
    (h : GuardedStaticMapped ps1) : GuardedStaticMapped ps2 := by
  intro p hp
  rw [hgs] at hp
  obtain ⟨hlim, hm⟩ := h p hp
  exact ⟨hlim, fun a ha => hperm a (by omega) (hm a ha)⟩

/-- Helper to update `MemAgrees` when `ps.fs.mem` is replaced by a `FastMem` with identical
`cellAt` and all other `MemAgrees`-relevant fields (`mmaps`, `memTags`, `staticLoEnd`,
`staticHiStart`) are unchanged. -/
theorem memAgrees_congr_cellAt {ρ : Nat → BitVec 64} {ps ps' : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m)
    (hcell : ∀ a : BitVec 64, ps'.fs.mem.cellAt a = ps.fs.mem.cellAt a)
    (hmmaps : ps'.mmaps = ps.mmaps)
    (hmt : ps'.memTags = ps.memTags)
    (hlo : ps'.staticLoEnd = ps.staticLoEnd)
    (hhi : ps'.staticHiStart = ps.staticHiStart) :
    MemAgrees ρ ps' m := by
  have hp : ∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a := fun a => by
    simp only [FastMem.perm, hcell a]
  have han : ∀ a, ps'.fs.mem.isAnon a = ps.fs.mem.isAnon a := fun a => by
    simp only [FastMem.isAnon, hcell a]
  have hlf : ∀ a, ps'.fs.mem.isLazyFree a = ps.fs.mem.isLazyFree a := fun a => by
    simp only [FastMem.isLazyFree, hcell a]
  have hr : ∀ a, ps'.fs.mem.read8 a = ps.fs.mem.read8 a := fun a => by
    rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hcell a]
  have hgt : ∀ a, ps'.getMemTag a = ps.getMemTag a := fun a => by
    simp only [PartialFastState.getMemTag, hmt]
  refine
    { mmapsWf := hmmaps ▸ hm.mmapsWf
      relBounds := hmmaps ▸ hm.relBounds
      relDisjoint := hmmaps ▸ hm.relDisjoint
      relDisjointStatic := fun r hr' hact off hoff => by
        rw [hp]; exact hm.relDisjointStatic r (hmmaps ▸ hr') hact off hoff
      staticGapBounds := by rw [hlo, hhi]; exact hm.staticGapBounds
      staticGapUnmapped := fun a ha hmp => by
        rw [hlo, hhi]; exact hm.staticGapUnmapped a ha (by rwa [← hp])
      shadowFresh := fun a ha => by
        rw [hp]; exact hm.shadowFresh a (by rwa [← hmmaps])
      shadowPerm := fun r hr' hact off hoff => by
        rw [hp, hlf, han]; exact hm.shadowPerm r (hmmaps ▸ hr') hact off hoff
      userVa := hm.userVa
      noLazyFree := hm.noLazyFree
      shadowNoLazyFree := fun a ha => by rw [hlf]; exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => by
        rw [hp, han, hr, hgt, hmmaps]
        exact hm.staticCells a ha (fun r hr' => hnot r (hmmaps ▸ hr'))
      mmapCells := fun r hr' hact off hoff => by
        dsimp only
        rw [hp, han, hr, hgt, hmmaps]
        exact hm.mmapCells r (hmmaps ▸ hr') hact off hoff }

@[expose] def fastFsToFsState (ffs : FastFs) : FsState :=
  { entries := fun q => (assocLookup q ffs.entries).join
    stdin := ffs.stdin
    fds := fun fd => (assocLookup fd ffs.fds).join }

@[expose] def fastStateToState (fs : FastState) : State :=
  { regs := { regs := fun i => fs.regs.readGpr i }
    vregs := { regs := fun i => fs.regs.readVReg i }
    sp := fs.sp, pc := fs.pc, pstate := fs.pstate, mem := fastMemToMemory fs.mem
    tpidrEl0 := fs.tpidrEl0, fpsr := fs.fpsr, exclFails := fs.exclFails
    status := fs.status
    os := { brkStart := fs.brkStart, brk := fs.brk, physMemAvail := fs.physMemAvail,
            fs := fastFsToFsState fs.fs, trace := fs.trace, sigAltStack := fs.sigAltStack } }

theorem fastStateToState_agrees (fs : FastState) : fs.Agrees (fastStateToState fs) :=
  { regs := ⟨fun _ => rfl, fun _ => rfl⟩, sp := rfl, pc := rfl, pstate := rfl,
    mem := fastMem_agrees_toMemory fs.mem, tpidrEl0 := rfl, fpsr := rfl,
    brkStart := rfl, brk := rfl, physMemAvail := rfl,
    fs := ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩, exclFails := rfl, trace := rfl,
    status := rfl, sigAltStack := rfl }

theorem setGprTag_eq_update (ps : PartialFastState) (r : Reg) (tag : RegTag) :
    ∃ g', ps.setGprTag r tag = { ps with gprTags := g' } := by
  cases r with
  | sp | xzr => exact ⟨ps.gprTags, rfl⟩
  | gpr idx =>
    unfold PartialFastState.setGprTag
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]; exact ⟨ps.gprTags, rfl⟩
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      cases tag with
      | conc =>
        cases ps.gprTags with
        | empty => exact ⟨.empty, rfl⟩
        | twig _ _ | branch _ _ =>
          simp only [withForcedBinTree_eq]; exact ⟨_, rfl⟩
      | unknown => simp only [withForcedBinTree_eq]; exact ⟨_, rfl⟩
      | relPtr id off =>
        simp only [withForcedNat_eq, withForcedBV_eq, withForcedBinTree_eq]; exact ⟨_, rfl⟩
      | bytes bs => simp only [withForcedBinTree_eq]; exact ⟨_, rfl⟩

theorem setVRegTag_eq_update (ps : PartialFastState) (idx : BitVec 5) (tag : VRegTag) :
    ∃ v', ps.setVRegTag idx tag = { ps with vregTags := v' } := by
  unfold PartialFastState.setVRegTag
  simp only [withForcedBinTree_eq]
  exact ⟨_, rfl⟩

private theorem readReg64_writeReg64_same (s : State) (r : Reg) (v : BitVec 64) :
    match r with
    | .gpr idx => idx ≠ 31#5 → (s.writeReg64 r v).readReg64 r = v
    | .sp => (s.writeReg64 r v).readReg64 r = v
    | .xzr => (s.writeReg64 r v).readReg64 r = 0#64 := by
  cases r with
  | gpr idx =>
    intro hne
    simp only [CpuState.writeReg64, CpuState.readReg64, beq_false_of_ne hne, Bool.false_eq_true,
      ↓reduceIte, RegFile.write, RegFile.read]
  | sp => rfl
  | xzr => rfl

private theorem readReg64_writeReg64_ne (s : State) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : BitVec 64) :
    (s.writeReg64 r1 v).readReg64 r2 = s.readReg64 r2 := by
  cases r1 with
  | gpr i1 =>
    cases r2 with
    | gpr i2 =>
      have hi : i1 ≠ i2 := fun h => hne (congrArg Reg.gpr h)
      simp only [CpuState.writeReg64, CpuState.readReg64]
      by_cases h1 : (i1 == 31#5) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (i2 == 31#5) = true
        · simp only [h2, ↓reduceIte]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, RegFile.write, RegFile.read,
            eq_false (Ne.symm hi)]
    | sp => rfl
    | xzr => rfl
  | sp =>
    cases r2 with
    | gpr _ => simp only [CpuState.writeReg64, CpuState.readReg64]
    | sp => exact absurd rfl hne
    | xzr => rfl
  | xzr => rfl

private theorem fastReadReg64_writeReg64_same (fs : FastState) (r : Reg) (v : BitVec 64) :
    match r with
    | .gpr idx => idx ≠ 31#5 → (fs.writeReg64 r v).readReg64 r = v
    | .sp => (fs.writeReg64 r v).readReg64 r = v
    | .xzr => (fs.writeReg64 r v).readReg64 r = 0#64 := by
  have hag0 := fastStateToState_agrees fs
  have hag1 := FastState.writeReg64_agrees hag0 r v
  cases r with
  | gpr idx =>
    intro hne
    rw [FastState.readReg64_eq hag1]
    exact readReg64_writeReg64_same (fastStateToState fs) (.gpr idx) v hne
  | sp =>
    rw [FastState.readReg64_eq hag1]
    exact readReg64_writeReg64_same (fastStateToState fs) .sp v
  | xzr => rfl

private theorem fastReadReg64_writeReg64_ne (fs : FastState) {r1 r2 : Reg} (hne : r1 ≠ r2)
    (v : BitVec 64) : (fs.writeReg64 r1 v).readReg64 r2 = fs.readReg64 r2 := by
  have hag0 := fastStateToState_agrees fs
  have hag1 := FastState.writeReg64_agrees hag0 r1 v
  rw [FastState.readReg64_eq hag1, FastState.readReg64_eq hag0]
  exact readReg64_writeReg64_ne (fastStateToState fs) hne v

private theorem fastReadVReg128_writeReg64 (fs : FastState) (r : Reg) (v : BitVec 64)
    (idx : BitVec 5) : (fs.writeReg64 r v).readVReg128 idx = fs.readVReg128 idx := by
  have hag0 := fastStateToState_agrees fs
  have hag1 := FastState.writeReg64_agrees hag0 r v
  rw [FastState.readVReg128_eq hag1, FastState.readVReg128_eq hag0]
  cases r with
  | gpr _ => rfl
  | sp | xzr => rfl

/-- Updating a GPR (or `sp` when `shVal = realVal`) in `PartialFastState` preserves `Agrees`. -/
theorem agrees_writeReg64_tag {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (r : Reg) {shVal realVal : BitVec 64} {tag : RegTag}
    (htag : RegTag.Agrees ρ ps.mmaps.length shVal realVal tag)
    (hsp : r = .sp → realVal = shVal) :
    ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).Agrees ρ (s.writeReg64 r realVal) := by
  have hfs_fields : (ps.fs.writeReg64 r shVal).pc = ps.fs.pc ∧
      (ps.fs.writeReg64 r shVal).pstate = ps.fs.pstate ∧
      (ps.fs.writeReg64 r shVal).mem = ps.fs.mem ∧
      (ps.fs.writeReg64 r shVal).tpidrEl0 = ps.fs.tpidrEl0 ∧
      (ps.fs.writeReg64 r shVal).fpsr = ps.fs.fpsr ∧
      (ps.fs.writeReg64 r shVal).brkStart = ps.fs.brkStart ∧
      (ps.fs.writeReg64 r shVal).brk = ps.fs.brk ∧
      (ps.fs.writeReg64 r shVal).physMemAvail = ps.fs.physMemAvail ∧
      (ps.fs.writeReg64 r shVal).fs = ps.fs.fs ∧
      (ps.fs.writeReg64 r shVal).exclFails = ps.fs.exclFails ∧
      (ps.fs.writeReg64 r shVal).trace = ps.fs.trace ∧
      (ps.fs.writeReg64 r shVal).status = ps.fs.status ∧
      (ps.fs.writeReg64 r shVal).sigAltStack = ps.fs.sigAltStack := by
    cases r with
    | gpr idx =>
      rcases ps.fs with ⟨rg, sp, pc, pst, m, tp, fp, bs, bk, ph, ffs, ex, tr, st, sg⟩
      dsimp only [FastState.writeReg64]
      by_cases h31 : (idx == 31#5) = true
      · rw [ite_true_of h31]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ite_false_of h31]
        rcases rg.writeGpr idx shVal with ⟨_, _⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | sp =>
      rcases ps.fs with ⟨rg, sp, pc, pst, m, tp, fp, bs, bk, ph, ffs, ex, tr, st, sg⟩
      dsimp only [FastState.writeReg64]
      cases shVal.toNat <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | xzr => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs_fields : (s.writeReg64 r realVal).pc = s.pc ∧
      (s.writeReg64 r realVal).pstate = s.pstate ∧
      (s.writeReg64 r realVal).mem = s.mem ∧
      (s.writeReg64 r realVal).tpidrEl0 = s.tpidrEl0 ∧
      (s.writeReg64 r realVal).fpsr = s.fpsr ∧
      (s.writeReg64 r realVal).os = s.os ∧
      (s.writeReg64 r realVal).exclFails = s.exclFails ∧
      (s.writeReg64 r realVal).status = s.status := by
    cases r with
    | gpr _ | sp | xzr => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g', hupd⟩ := setGprTag_eq_update { ps with fs := ps.fs.writeReg64 r shVal } r tag
  have hfs_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).fs =
      ps.fs.writeReg64 r shVal := by rw [hupd]
  have hmmaps_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).mmaps = ps.mmaps := by
    rw [hupd]
  have hvtags_same : ∀ i, ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).getVRegTag i =
      ps.getVRegTag i := fun i => by rw [hupd]; rfl
  have hmt_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).memTags = ps.memTags := by
    rw [hupd]
  have hlo_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).staticLoEnd = ps.staticLoEnd := by
    rw [hupd]
  have hhi_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).staticHiStart = ps.staticHiStart := by
    rw [hupd]
  have hpp_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).pstatePoison = ps.pstatePoison := by
    rw [hupd]
  have hfp_same : ({ ps with fs := ps.fs.writeReg64 r shVal }.setGprTag r tag).fpsrPoison = ps.fpsrPoison := by
    rw [hupd]
  refine
    { gprs := fun idx hne => ?_
      vregs := fun idx => ?_
      sp := ?_
      pc := by rw [hfs_same, hfs_fields.1, hs_fields.1]; exact h.pc
      pstate := fun hp => by rw [hpp_same] at hp; rw [hfs_same, hfs_fields.2.1, hs_fields.2.1]; exact h.pstate hp
      fpsr := fun hf => by rw [hfp_same] at hf; rw [hfs_same, hfs_fields.2.2.2.2.1, hs_fields.2.2.2.2.1]; exact h.fpsr hf
      mem := by
        rw [hs_fields.2.2.1]
        exact memAgrees_congr_cellAt h.mem (fun a => by rw [hfs_same, hfs_fields.2.2.1])
          hmmaps_same hmt_same hlo_same hhi_same
      tpidrEl0 := by rw [hfs_same, hfs_fields.2.2.2.1, hs_fields.2.2.2.1]; exact h.tpidrEl0
      brkStart := by rw [hfs_same, hfs_fields.2.2.2.2.2.1]; exact h.brkStart.trans (congrArg LinuxOsState.brkStart hs_fields.2.2.2.2.2.1).symm
      brk := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.1]; exact h.brk.trans (congrArg LinuxOsState.brk hs_fields.2.2.2.2.2.1).symm
      physMemAvail := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.2.1]; exact h.physMemAvail.trans (congrArg LinuxOsState.physMemAvail hs_fields.2.2.2.2.2.1).symm
      fs := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.2.2.1]; simpa only [CpuState.fs, hs_fields.2.2.2.2.2.1] using h.fs
      exclFails := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.2.2.2.1, hs_fields.2.2.2.2.2.2.1]; exact h.exclFails
      trace := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.2.2.2.2.1]; exact h.trace.trans (congrArg LinuxOsState.trace hs_fields.2.2.2.2.2.1).symm
      status := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.2.2.2.2.2.1, hs_fields.2.2.2.2.2.2.2]; exact h.status
      sigAltStack := by rw [hfs_same, hfs_fields.2.2.2.2.2.2.2.2.2.2.2.2]; exact h.sigAltStack.trans (congrArg LinuxOsState.sigAltStack hs_fields.2.2.2.2.2.1).symm
      sigInv := by
        unfold PartialSigStateInv CpuState.sigPending CpuState.sigMask
        rw [hs_fields.2.2.2.2.2.1]; exact h.sigInv }
  · rw [hmmaps_same, hfs_same]
    by_cases hreq : r = .gpr idx
    · subst hreq
      rw [getGprTag_setGprTag_same _ (.gpr idx) tag hne,
          fastReadReg64_writeReg64_same ps.fs (.gpr idx) shVal hne,
          readReg64_writeReg64_same s (.gpr idx) realVal hne]
      exact htag
    · rw [getGprTag_setGprTag_ne _ hreq tag,
          fastReadReg64_writeReg64_ne ps.fs hreq shVal,
          readReg64_writeReg64_ne s hreq realVal]
      exact h.gprs idx hne
  · rw [hmmaps_same, hfs_same, hvtags_same, fastReadVReg128_writeReg64]
    have hsv : (s.writeReg64 r realVal).readVReg128 idx = s.readVReg128 idx := by
      cases r with
      | gpr i1 =>
        dsimp only [CpuState.writeReg64]
        by_cases h1 : (i1 == 31#5) = true
        · rw [ite_true_of h1]
        · rw [ite_false_of h1]; rfl
      | sp | xzr => rfl
    rw [hsv]; exact h.vregs idx
  · rw [hfs_same]
    cases r with
    | sp =>
      have hspEq : (ps.fs.writeReg64 .sp shVal).sp = shVal :=
        fastReadReg64_writeReg64_same ps.fs .sp shVal
      rw [hspEq, hsp rfl]; rfl
    | gpr idx =>
      have hne : Reg.gpr idx ≠ Reg.sp := by intro hc; cases hc
      have h1 : (ps.fs.writeReg64 (.gpr idx) shVal).sp = ps.fs.sp :=
        fastReadReg64_writeReg64_ne ps.fs hne shVal
      have h2 : (s.writeReg64 (.gpr idx) realVal).sp = s.sp :=
        readReg64_writeReg64_ne s hne realVal
      rw [h1, h2]; exact h.sp
    | xzr => exact h.sp

theorem agrees_writeReg64_conc {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (r : Reg) (v : BitVec 64) :
    ({ ps with fs := ps.fs.writeReg64 r v }.setGprTag r .conc).Agrees ρ (s.writeReg64 r v) :=
  agrees_writeReg64_tag h r (shVal := v) (realVal := v) (tag := .conc) rfl (fun _ => rfl)

theorem agrees_writeReg32_tag {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (r : Reg) {shVal realVal : BitVec 32} {tag : RegTag}
    (htag : RegTag.Agrees ρ ps.mmaps.length (shVal.zeroExtend 64) (realVal.zeroExtend 64) tag)
    (hsp : r = .sp → realVal = shVal) :
    ({ ps with fs := ps.fs.writeReg32 r shVal }.setGprTag r tag).Agrees ρ (s.writeReg32 r realVal) :=
  agrees_writeReg64_tag h r htag (fun hr => congrArg (BitVec.zeroExtend 64) (hsp hr))

theorem agrees_writeReg_tag {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (w : Width) (r : Reg) {shVal realVal : BitVec 64} {tag : RegTag}
    (htag : RegTag.Agrees ρ ps.mmaps.length
      (match w with | .W32 => (shVal.truncate 32).zeroExtend 64 | .W64 => shVal)
      (match w with | .W32 => (realVal.truncate 32).zeroExtend 64 | .W64 => realVal) tag)
    (hsp : r = .sp →
      (match w with | .W32 => (realVal.truncate 32).zeroExtend 64 | .W64 => realVal) =
      (match w with | .W32 => (shVal.truncate 32).zeroExtend 64 | .W64 => shVal)) :
    ({ ps with fs := ps.fs.writeReg w r shVal }.setGprTag r tag).Agrees ρ (s.writeReg w r realVal) := by
  cases w with
  | W32 => exact agrees_writeReg64_tag h r htag hsp
  | W64 => exact agrees_writeReg64_tag h r htag hsp

theorem agrees_writeReg_conc {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (w : Width) (r : Reg) (v : BitVec 64) :
    ({ ps with fs := ps.fs.writeReg w r v }.setGprTag r .conc).Agrees ρ (s.writeReg w r v) := by
  cases w with
  | W32 => exact agrees_writeReg_tag h .W32 r rfl (fun _ => rfl)
  | W64 => exact agrees_writeReg_tag h .W64 r rfl (fun _ => rfl)

theorem agrees_writeVReg128_tag {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (idx : BitVec 5) {shVal realVal : BitVec 128} {tag : VRegTag}
    (htag : VRegTag.Agrees ρ ps.mmaps.length shVal realVal tag) :
    ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).Agrees ρ
      (s.writeVReg128 idx realVal) := by
  obtain ⟨v', hupd⟩ := setVRegTag_eq_update { ps with fs := ps.fs.writeVReg128 idx shVal } idx tag
  have hfs_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).fs =
      ps.fs.writeVReg128 idx shVal := by rw [hupd]
  have hmmaps_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).mmaps = ps.mmaps := by
    rw [hupd]
  have hgtags_same : ∀ r, ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).getGprTag r =
      ps.getGprTag r := fun r => by rw [hupd]; rfl
  have hmt_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).memTags = ps.memTags := by
    rw [hupd]
  have hlo_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).staticLoEnd = ps.staticLoEnd := by
    rw [hupd]
  have hhi_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).staticHiStart = ps.staticHiStart := by
    rw [hupd]
  have hpp_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).pstatePoison = ps.pstatePoison := by
    rw [hupd]
  have hfp_same : ({ ps with fs := ps.fs.writeVReg128 idx shVal }.setVRegTag idx tag).fpsrPoison = ps.fpsrPoison := by
    rw [hupd]
  have hag0 := fastStateToState_agrees ps.fs
  have hag1 := FastState.writeVReg128_agrees hag0 idx shVal
  refine
    { gprs := fun i hne => by
        rw [hmmaps_same, hfs_same, hgtags_same, FastState.readReg64_eq hag1]
        have hr0 : ((fastStateToState ps.fs).writeVReg128 idx shVal).readReg64 (.gpr i) = ps.fs.readReg64 (.gpr i) := by
          have := FastState.readReg64_eq hag0 (.gpr i); rw [this]; rfl
        rw [hr0]; exact h.gprs i hne
      vregs := fun j => by
        rw [hmmaps_same, hfs_same]
        by_cases hjeq : j = idx
        · subst hjeq
          rw [getVRegTag_setVRegTag_same, FastState.readVReg128_eq hag1]
          simp only [CpuState.writeVReg128, CpuState.readVReg128, VRegFile.write, VRegFile.read, ↓reduceIte]
          exact htag
        · rw [getVRegTag_setVRegTag_ne _ (Ne.symm hjeq), FastState.readVReg128_eq hag1]
          simp only [CpuState.writeVReg128, CpuState.readVReg128, VRegFile.write, VRegFile.read,
            eq_false hjeq, ↓reduceIte]
          exact h.vregs j
      sp := by rw [hfs_same, hag1.sp]; exact h.sp
      pc := by rw [hfs_same, hag1.pc]; exact h.pc
      pstate := fun hp => by rw [hpp_same] at hp; rw [hfs_same, hag1.pstate]; exact h.pstate hp
      fpsr := fun hf => by rw [hfp_same] at hf; rw [hfs_same, hag1.fpsr]; exact h.fpsr hf
      mem := memAgrees_congr_cellAt h.mem (fun a => by rw [hfs_same, hag1.mem a]; rfl)
        hmmaps_same hmt_same hlo_same hhi_same
      tpidrEl0 := by rw [hfs_same, hag1.tpidrEl0]; exact h.tpidrEl0
      brkStart := by rw [hfs_same, hag1.brkStart]; exact h.brkStart
      brk := by rw [hfs_same, hag1.brk]; exact h.brk
      physMemAvail := by rw [hfs_same, hag1.physMemAvail]; exact h.physMemAvail
      fs := by
        rw [hfs_same]
        have hfeq : (ps.fs.writeVReg128 idx shVal).fs = ps.fs.fs := by
          rcases ps.fs with ⟨rg, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rfl
        rw [hfeq]; exact h.fs
      exclFails := by rw [hfs_same, hag1.exclFails]; exact h.exclFails
      trace := by rw [hfs_same, hag1.trace]; exact h.trace
      status := by rw [hfs_same, hag1.status]; exact h.status
      sigAltStack := by rw [hfs_same, hag1.sigAltStack]; exact h.sigAltStack
      sigInv := h.sigInv }

theorem agrees_writeVReg128_conc {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (idx : BitVec 5) (v : BitVec 128) :
    ({ ps with fs := ps.fs.writeVReg128 idx v }.setVRegTag idx .conc).Agrees ρ
      (s.writeVReg128 idx v) :=
  agrees_writeVReg128_tag h idx rfl

theorem agrees_setPC {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (newPC : BitVec 64) :
    { ps with fs := ps.fs.setPC newPC }.Agrees ρ (s.setPC newPC) := by
  have hpc : (ps.fs.setPC newPC).pc = newPC := by
    have hag := FastState.setPC_agrees (fastStateToState_agrees ps.fs) newPC
    exact hag.pc
  have hrest : (ps.fs.setPC newPC).regs = ps.fs.regs ∧
      (ps.fs.setPC newPC).sp = ps.fs.sp ∧
      (ps.fs.setPC newPC).pstate = ps.fs.pstate ∧
      (ps.fs.setPC newPC).mem = ps.fs.mem ∧
      (ps.fs.setPC newPC).tpidrEl0 = ps.fs.tpidrEl0 ∧
      (ps.fs.setPC newPC).fpsr = ps.fs.fpsr ∧
      (ps.fs.setPC newPC).brkStart = ps.fs.brkStart ∧
      (ps.fs.setPC newPC).brk = ps.fs.brk ∧
      (ps.fs.setPC newPC).physMemAvail = ps.fs.physMemAvail ∧
      (ps.fs.setPC newPC).fs = ps.fs.fs ∧
      (ps.fs.setPC newPC).exclFails = ps.fs.exclFails ∧
      (ps.fs.setPC newPC).trace = ps.fs.trace ∧
      (ps.fs.setPC newPC).status = ps.fs.status ∧
      (ps.fs.setPC newPC).sigAltStack = ps.fs.sigAltStack := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only [FastState.setPC]
    cases newPC.toNat <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { gprs := fun i hne => by simp only [FastState.readReg64, hrest.1]; exact h.gprs i hne
      vregs := fun i => by simp only [FastState.readVReg128, hrest.1]; exact h.vregs i
      sp := by rw [hrest.2.1]; exact h.sp
      pc := hpc
      pstate := fun hp => by rw [hrest.2.2.1]; exact h.pstate hp
      fpsr := fun hf => by rw [hrest.2.2.2.2.2.1]; exact h.fpsr hf
      mem := memAgrees_congr_cellAt h.mem (fun a => by rw [hrest.2.2.2.1]) rfl rfl rfl rfl
      tpidrEl0 := by rw [hrest.2.2.2.2.1]; exact h.tpidrEl0
      brkStart := by rw [hrest.2.2.2.2.2.2.1]; exact h.brkStart
      brk := by rw [hrest.2.2.2.2.2.2.2.1]; exact h.brk
      physMemAvail := by rw [hrest.2.2.2.2.2.2.2.2.1]; exact h.physMemAvail
      fs := by rw [hrest.2.2.2.2.2.2.2.2.2.1]; exact h.fs
      exclFails := by rw [hrest.2.2.2.2.2.2.2.2.2.2.1]; exact h.exclFails
      trace := by rw [hrest.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.trace
      status := by rw [hrest.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.status
      sigAltStack := by rw [hrest.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h.sigAltStack
      sigInv := h.sigInv }

theorem agrees_advancePC {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) :
    { ps with fs := ps.fs.advancePC }.Agrees ρ s.advancePC := by
  simp only [FastState.advancePC, CpuState.advancePC, ← h.pc]
  exact agrees_setPC h (ps.fs.pc + 4#64)

theorem agrees_setPState {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (pst : PState) :
    { ps with fs := ps.fs.setPState pst, pstatePoison := false }.Agrees ρ (s.setPState pst) := by
  have hpst : (ps.fs.setPState pst).pstate = pst := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only [FastState.setPState]; exact canonPState_eq pst
  have hrest : (ps.fs.setPState pst).regs = ps.fs.regs ∧
      (ps.fs.setPState pst).sp = ps.fs.sp ∧
      (ps.fs.setPState pst).pc = ps.fs.pc ∧
      (ps.fs.setPState pst).mem = ps.fs.mem ∧
      (ps.fs.setPState pst).tpidrEl0 = ps.fs.tpidrEl0 ∧
      (ps.fs.setPState pst).fpsr = ps.fs.fpsr ∧
      (ps.fs.setPState pst).brkStart = ps.fs.brkStart ∧
      (ps.fs.setPState pst).brk = ps.fs.brk ∧
      (ps.fs.setPState pst).physMemAvail = ps.fs.physMemAvail ∧
      (ps.fs.setPState pst).fs = ps.fs.fs ∧
      (ps.fs.setPState pst).exclFails = ps.fs.exclFails ∧
      (ps.fs.setPState pst).trace = ps.fs.trace ∧
      (ps.fs.setPState pst).status = ps.fs.status ∧
      (ps.fs.setPState pst).sigAltStack = ps.fs.sigAltStack := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { gprs := fun i hne => by simp only [FastState.readReg64, hrest.1]; exact h.gprs i hne
      vregs := fun i => by simp only [FastState.readVReg128, hrest.1]; exact h.vregs i
      sp := by rw [hrest.2.1]; exact h.sp
      pc := by rw [hrest.2.2.1]; exact h.pc
      pstate := fun _ => hpst
      fpsr := fun hf => by rw [hrest.2.2.2.2.2.1]; exact h.fpsr hf
      mem := memAgrees_congr_cellAt h.mem (fun a => by rw [hrest.2.2.2.1]) rfl rfl rfl rfl
      tpidrEl0 := by rw [hrest.2.2.2.2.1]; exact h.tpidrEl0
      brkStart := by rw [hrest.2.2.2.2.2.2.1]; exact h.brkStart
      brk := by rw [hrest.2.2.2.2.2.2.2.1]; exact h.brk
      physMemAvail := by rw [hrest.2.2.2.2.2.2.2.2.1]; exact h.physMemAvail
      fs := by rw [hrest.2.2.2.2.2.2.2.2.2.1]; exact h.fs
      exclFails := by rw [hrest.2.2.2.2.2.2.2.2.2.2.1]; exact h.exclFails
      trace := by rw [hrest.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.trace
      status := by rw [hrest.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.status
      sigAltStack := by rw [hrest.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h.sigAltStack
      sigInv := h.sigInv }

theorem agrees_setFpsr {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (fp : BitVec 32) :
    { ps with fs := ps.fs.setFpsr fp, fpsrPoison := false }.Agrees ρ (s.setFpsr fp) := by
  have hdef : ps.fs.setFpsr fp = { ps.fs with fpsr := fp } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [FastState.setFpsr, withForcedBV_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := fun _ => rfl,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk, physMemAvail := h.physMemAvail,
      fs := h.fs, exclFails := h.exclFails, trace := h.trace, status := h.status,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_orFpsr {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (flags : BitVec 32) :
    { ps with fs := ps.fs.orFpsr flags }.Agrees ρ (s.orFpsr flags) := by
  have hdef : ps.fs.orFpsr flags = { ps.fs with fpsr := ps.fs.fpsr ||| flags } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [FastState.orFpsr, FastState.setFpsr, withForcedBV_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := fun hf => by dsimp only [CpuState.orFpsr, CpuState.setFpsr]; rw [h.fpsr hf],
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk,
      physMemAvail := h.physMemAvail, fs := h.fs, exclFails := h.exclFails,
      trace := h.trace, status := h.status, sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_setTpidrEl0 {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (v : BitVec 64) :
    { ps with fs := setTpidrEl0 ps.fs v }.Agrees ρ { s with tpidrEl0 := v } := by
  have hdef : setTpidrEl0 ps.fs v = { ps.fs with tpidrEl0 := v } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [setTpidrEl0, withForcedBV_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := rfl, brkStart := h.brkStart, brk := h.brk, physMemAvail := h.physMemAvail,
      fs := h.fs, exclFails := h.exclFails, trace := h.trace, status := h.status,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_setStatus {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (st : ExecStatus) :
    { ps with fs := ps.fs.setStatus st }.Agrees ρ (s.setStatus st) := by
  have hdef : ps.fs.setStatus st = { ps.fs with status := st } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [FastState.setStatus, withForcedExecStatus_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk, physMemAvail := h.physMemAvail,
      fs := h.fs, exclFails := h.exclFails, trace := h.trace, status := rfl,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_stepExclOracle {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) :
    { ps with fs := fastStepExclOracle ps.fs }.Agrees ρ { s with exclFails := s.exclFails.tail } := by
  have hdef : fastStepExclOracle ps.fs = { ps.fs with exclFails := ps.fs.exclFails.tail } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [fastStepExclOracle, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk, physMemAvail := h.physMemAvail,
      fs := h.fs, exclFails := congrArg List.tail h.exclFails, trace := h.trace, status := h.status,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_setFs {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {ffs : FastFs} {sfs : FsState} (hfs : ffs.Agrees sfs) :
    { ps with fs := ps.fs.setFs ffs }.Agrees ρ (s.setFs sfs) := by
  have hdef : ps.fs.setFs ffs = { ps.fs with fs := ffs } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [FastState.setFs, withForcedFastFs_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk, physMemAvail := h.physMemAvail,
      fs := hfs, exclFails := h.exclFails, trace := h.trace, status := h.status,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_appendTrace {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (evs : List TraceEvent) :
    { ps with fs := ps.fs.appendTrace evs }.Agrees ρ (s.appendTrace evs) := by
  have hdef : ps.fs.appendTrace evs = { ps.fs with trace := ps.fs.trace ++ evs } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [FastState.appendTrace, withForcedListSpine_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk, physMemAvail := h.physMemAvail,
      fs := h.fs, exclFails := h.exclFails,
      trace := by simpa only [CpuState.trace, CpuState.appendTrace] using congrArg (· ++ evs) h.trace,
      status := h.status, sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_setBrk {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (b : BitVec 64) :
    { ps with fs := fastSetBrk ps.fs b }.Agrees ρ (s.setBrk b) := by
  have hdef : fastSetBrk ps.fs b = { ps.fs with brk := b } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [fastSetBrk, withForcedBV_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := rfl, physMemAvail := h.physMemAvail,
      fs := h.fs, exclFails := h.exclFails, trace := h.trace, status := h.status,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem agrees_setPhysMemAvail {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (p : Nat) :
    { ps with fs := fastSetPhysMemAvail ps.fs p }.Agrees ρ (s.setPhysMemAvail p) := by
  have hdef : fastSetPhysMemAvail ps.fs p = { ps.fs with physMemAvail := p } := by
    rcases ps.fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp [fastSetPhysMemAvail, withForcedNat_eq, FastState.withFields_eq]
  rw [hdef]
  exact
    { gprs := fun i hne => h.gprs i hne, vregs := h.vregs, sp := h.sp, pc := h.pc,
      pstate := h.pstate, fpsr := h.fpsr,
      mem := memAgrees_congr_cellAt h.mem (fun _ => rfl) rfl rfl rfl rfl,
      tpidrEl0 := h.tpidrEl0, brkStart := h.brkStart, brk := h.brk, physMemAvail := rfl,
      fs := h.fs, exclFails := h.exclFails, trace := h.trace, status := h.status,
      sigAltStack := h.sigAltStack, sigInv := h.sigInv }

theorem applyPartialWriteback_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {wb : PartialWriteback} {realWb : Option (Reg × BitVec 64)}
    (hwb : match wb, realWb with
      | none, none => True
      | some (r1, shVal, tag), some (r2, realVal) =>
          r1 = r2 ∧ RegTag.Agrees ρ ps.mmaps.length shVal realVal tag ∧
          (r1 = .sp → realVal = shVal)
      | _, _ => False) :
    (PartialEvalCore.applyPartialWriteback ps wb).Agrees ρ
      (match realWb with | none => s | some (r, v) => s.writeReg64 r v) := by
  cases wb with
  | none =>
    cases realWb with
    | none => exact h
    | some _ => cases hwb
  | some p =>
    rcases p with ⟨r1, shVal, tag⟩
    cases realWb with
    | none => cases hwb
    | some q =>
      rcases q with ⟨r2, realVal⟩
      rcases hwb with ⟨rfl, htag, hsp⟩
      exact agrees_writeReg64_tag h r1 htag hsp

/-- Soundness of `regTagByteRangeConc`: concrete byte slice `[lo, hi]` agrees byte-for-byte. -/
theorem regTagByteRangeConc_eq {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 64} {tag : RegTag}
    {lo hi : Nat} (h : RegTag.Agrees ρ n sh re tag)
    (hc : regTagByteRangeConc tag lo hi = true) :
    ∀ j, lo ≤ j → j ≤ hi → j < 8 → re.extractLsb' (8 * j) 8 = sh.extractLsb' (8 * j) 8 := by
  unfold regTagByteRangeConc at hc
  cases tag with
  | conc =>
    intro j _ _ _; rw [h]
  | unknown | relPtr _ _ => cases hc
  | bytes bs =>
    have hgo : ∀ (rem start : Nat),
        regTagByteRangeConc.go bs start rem = true →
        ∀ j, start ≤ j → j < start + rem → bs.get j = .conc := by
      intro rem
      induction rem with
      | zero => intro start _ j h1 h2; omega
      | succ r ih =>
        intro start hg j h1 h2
        unfold regTagByteRangeConc.go at hg
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        by_cases hjs : j = start
        · subst hjs; exact hg.1
        · exact ih (start + 1) hg.2 j (by omega) (by omega)
    intro j hlo hhi hj8
    have hgj : bs.get j = .conc := hgo (hi + 1 - lo) lo hc j hlo (by omega)
    have hag := h j hj8
    rw [hgj] at hag
    exact hag

theorem regTagOfFn_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 64}
    (f : Nat → ByteTag)
    (hf : ∀ j < 8, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8) (f j)) :
    RegTag.Agrees ρ n sh re (regTagOfFn f) := by
  unfold regTagOfFn
  apply regTag_ofByteTag8_agrees
  intro j hj
  match j, hj with
  | 0, _ => exact hf 0 (by omega)
  | 1, _ => exact hf 1 (by omega)
  | 2, _ => exact hf 2 (by omega)
  | 3, _ => exact hf 3 (by omega)
  | 4, _ => exact hf 4 (by omega)
  | 5, _ => exact hf 5 (by omega)
  | 6, _ => exact hf 6 (by omega)
  | 7, _ => exact hf 7 (by omega)

theorem vregTagOfFn_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 128}
    (f : Nat → ByteTag)
    (hf : ∀ j < 16, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8) (f j)) :
    VRegTag.Agrees ρ n sh re (vregTagOfFn f) := by
  unfold vregTagOfFn
  apply vregTag_ofByteTag8s_agrees
  · intro j hj
    match j, hj with
    | 0, _ => exact hf 0 (by omega)
    | 1, _ => exact hf 1 (by omega)
    | 2, _ => exact hf 2 (by omega)
    | 3, _ => exact hf 3 (by omega)
    | 4, _ => exact hf 4 (by omega)
    | 5, _ => exact hf 5 (by omega)
    | 6, _ => exact hf 6 (by omega)
    | 7, _ => exact hf 7 (by omega)
  · intro j hj
    match j, hj with
    | 0, _ => exact hf 8 (by omega)
    | 1, _ => exact hf 9 (by omega)
    | 2, _ => exact hf 10 (by omega)
    | 3, _ => exact hf 11 (by omega)
    | 4, _ => exact hf 12 (by omega)
    | 5, _ => exact hf 13 (by omega)
    | 6, _ => exact hf 14 (by omega)
    | 7, _ => exact hf 15 (by omega)

theorem getMemTagAt_writeMemVRegTag (mt : BinTree LineTag) (a : BitVec 64) {len : Nat}
    (hlen : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16)
    (hwrap : a.toNat + len ≤ 2 ^ 64) (vt : VRegTag) (x : BitVec 64) :
    getMemTagAt (writeMemVRegTag mt a len vt) x.toNat =
      if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + len then
        vt.byteTag (x.toNat - a.toNat)
      else
        getMemTagAt mt x.toNat := by
  have hlo8 : ∀ k < 8, vt.lo8.get k = vt.byteTag k := by
    intro k hk
    cases vt with
    | conc | unknown | hiUnknown =>
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp [VRegTag.lo8, VRegTag.byteTag, ByteTag8.allConc, ByteTag8.allUnknown, ByteTag8.get]
    | bytes lo hi =>
      unfold VRegTag.lo8 VRegTag.byteTag
      exact (ite_true_of hk).symm
  have hhi8 : ∀ k < 8, vt.hi8.get k = vt.byteTag (k + 8) := by
    intro k hk
    cases vt with
    | conc | unknown | hiUnknown =>
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp [VRegTag.hi8, VRegTag.byteTag, ByteTag8.allConc, ByteTag8.allUnknown, ByteTag8.get]
    | bytes lo hi =>
      unfold VRegTag.hi8 VRegTag.byteTag
      have hge : ¬ (k + 8 < 8) := by omega
      rw [ite_false_of hge, Nat.add_sub_cancel]; rfl
  unfold writeMemVRegTag
  rcases hlen with rfl | rfl | rfl | rfl | rfl
  · simp only [show (1 ≤ 8) from by decide, ↓reduceIte]
    rw [getMemTagAt_writeMemByteTag8 mt a (by omega) hwrap vt.lo8 x]
    split
    · rename_i hr; exact hlo8 (x.toNat - a.toNat) (by omega)
    · rfl
  · simp only [show (2 ≤ 8) from by decide, ↓reduceIte]
    rw [getMemTagAt_writeMemByteTag8 mt a (by omega) hwrap vt.lo8 x]
    split
    · rename_i hr; exact hlo8 (x.toNat - a.toNat) (by omega)
    · rfl
  · simp only [show (4 ≤ 8) from by decide, ↓reduceIte]
    rw [getMemTagAt_writeMemByteTag8 mt a (by omega) hwrap vt.lo8 x]
    split
    · rename_i hr; exact hlo8 (x.toNat - a.toNat) (by omega)
    · rfl
  · simp only [show (8 ≤ 8) from by decide, ↓reduceIte]
    rw [getMemTagAt_writeMemByteTag8 mt a (by omega) hwrap vt.lo8 x]
    split
    · rename_i hr; exact hlo8 (x.toNat - a.toNat) (by omega)
    · rfl
  · simp only [show ¬ (16 ≤ 8) from by decide, ↓reduceIte]
    have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [getMemTagAt_writeMemByteTag8 _ (a + 8#64) (by omega) (by rw [ha8]; omega) vt.hi8 x,
        getMemTagAt_writeMemByteTag8 mt a (by omega) (by omega) vt.lo8 x, ha8]
    by_cases hhi : a.toNat + 8 ≤ x.toNat ∧ x.toNat < a.toNat + 8 + 8
    · have hall : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 16 := by omega
      simp only [eq_true hhi, eq_true hall, ↓reduceIte]
      have hk := hhi8 (x.toNat - (a.toNat + 8)) (by omega)
      have heq : x.toNat - (a.toNat + 8) + 8 = x.toNat - a.toNat := by omega
      rwa [heq] at hk
    · simp only [eq_false hhi, ↓reduceIte]
      by_cases hlo : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8
      · have hall : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 16 := by omega
        simp only [eq_true hlo, eq_true hall, ↓reduceIte]
        exact hlo8 (x.toNat - a.toNat) (by omega)
      · have hall : ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 16) := by omega
        simp only [eq_false hlo, eq_false hall, ↓reduceIte]

theorem staticUnmappedSafe_not_inActive {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {a : BitVec 64} (hs : staticUnmappedSafe ps a = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  unfold staticUnmappedSafe at hs
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
  intro r hrmem ⟨hact, hlo, _⟩
  rcases hs with hno | hlt
  · unfold PartialFastState.noActiveMmaps at hno
    have hfa := List.all_eq_true.mp hno r hrmem
    rw [hact] at hfa; cases hfa
  · have hmin := (hm.relBounds r hrmem).1
    omega

theorem untaggedAddr_eq_of_lt_userVa {a : BitVec 64} (ha : a.toNat < USER_VA_LIMIT) :
    untaggedAddr a = a := by
  unfold untaggedAddr
  have hb55 : a.getLsbD 55 = false := by
    rw [BitVec.getLsbD]
    have hlt : a.toNat < 2 ^ 55 := by unfold USER_VA_LIMIT at ha; omega
    exact Nat.testBit_lt_two_pow hlt
  simp only [hb55, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmask : (0x00ffffffffffffff : Nat) % 2 ^ 64 = 2 ^ 56 - 1 := by
    have hlt : (0x00ffffffffffffff : Nat) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  unfold USER_VA_LIMIT at ha
  exact Nat.mod_eq_of_lt (by omega)

theorem byteTag_agrees_extend_rho {ρ : Nat → BitVec 64} {n : Nat} {base : BitVec 64}
    {sh re : BitVec 8} {t : ByteTag} (h : ByteTag.Agrees ρ n sh re t) :
    ByteTag.Agrees (fun k => if k = n then base else ρ k) (n + 1) sh re t := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | relByte id idx off =>
    rcases h with ⟨hlt, hidx, hsh, hre⟩
    have hne : id ≠ n := Nat.ne_of_lt hlt
    exact ⟨Nat.lt_succ_of_lt hlt, hidx, hsh, by simp only [eq_false hne, ↓reduceIte]; exact hre⟩

theorem regTag_agrees_extend_rho {ρ : Nat → BitVec 64} {n : Nat} {base : BitVec 64}
    {sh re : BitVec 64} {t : RegTag} (h : RegTag.Agrees ρ n sh re t) :
    RegTag.Agrees (fun k => if k = n then base else ρ k) (n + 1) sh re t := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | relPtr id off =>
    rcases h with ⟨hlt, hsh, hre⟩
    have hne : id ≠ n := Nat.ne_of_lt hlt
    exact ⟨Nat.lt_succ_of_lt hlt, hsh, by simp only [eq_false hne, ↓reduceIte]; exact hre⟩
  | bytes bs => exact fun j hj => byteTag_agrees_extend_rho (h j hj)

theorem vregTag_agrees_extend_rho {ρ : Nat → BitVec 64} {n : Nat} {base : BitVec 64}
    {sh re : BitVec 128} {t : VRegTag} (h : VRegTag.Agrees ρ n sh re t) :
    VRegTag.Agrees (fun k => if k = n then base else ρ k) (n + 1) sh re t := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | hiUnknown => exact h
  | bytes lo hi =>
    exact ⟨fun j hj => byteTag_agrees_extend_rho (h.1 j hj),
           fun j hj => byteTag_agrees_extend_rho (h.2 j hj)⟩

/-! ## 2. `ResolvedAddr` Read, Write, `KeepsFrozen`, and `GuardedPreserved` Lemmas -/

private theorem bv64_add_ofNat_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a :=
  BitVec.add_zero a

theorem allPerm_mem_byte {m : Memory} {pred : Option Perm → Bool} {base : BitVec 64} :
    ∀ {n k : Nat}, k < n → m.allPerm pred base n = true →
      pred (m.perm (base + BitVec.ofNat 64 k)) = true
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, hall => by
    unfold Mem.allPerm at hall
    simp only [Bool.and_eq_true] at hall
    cases k with
    | zero => simpa only [bv64_add_ofNat_zero] using hall.1
    | succ j =>
      have hrec := allPerm_mem_byte (base := base + 1#64) (n := n) (k := j) (by omega) hall.2
      have hadd : (base + 1#64) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rwa [hadd] at hrec

theorem allPerm_of_bytes {m : Memory} {pred : Option Perm → Bool} {base : BitVec 64} :
    ∀ {n : Nat}, (∀ k < n, pred (m.perm (base + BitVec.ofNat 64 k)) = true) →
      m.allPerm pred base n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold Mem.allPerm
    simp only [Bool.and_eq_true]
    refine ⟨by simpa only [bv64_add_ofNat_zero] using h 0 (Nat.zero_lt_succ _), ?_⟩
    apply allPerm_of_bytes
    intro k hk
    have hadd : (base + 1#64) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hadd]
    exact h (k + 1) (Nat.succ_lt_succ hk)

theorem canRead_fastMem_byte {fm : FastMem} {base : BitVec 64} {n k : Nat}
    (hk : k < n) (hcr : fm.canRead base n = true) :
    (fm.perm (base + BitVec.ofNat 64 k)).r = true ∧
    (fm.perm (base + BitVec.ofNat 64 k)).mapped = true := by
  have hag := fastMem_agrees_toMemory fm
  rw [FastMem.canRead_eq hag] at hcr
  unfold Mem.canRead at hcr
  simp only [Bool.and_eq_true] at hcr
  have hr := allPerm_mem_byte hk hcr.1
  rw [← FastMem.perm_eq hag] at hr
  refine ⟨hr, ?_⟩
  cases hp : fm.perm (base + BitVec.ofNat 64 k) with
  | none => rw [hp] at hr; cases hr
  | some _ => rfl

theorem canWrite_fastMem_byte {fm : FastMem} {base : BitVec 64} {n k : Nat}
    (hk : k < n) (hcw : fm.canWrite base n = true) :
    (fm.perm (base + BitVec.ofNat 64 k)).w = true ∧
    (fm.perm (base + BitVec.ofNat 64 k)).x = false ∧
    (fm.perm (base + BitVec.ofNat 64 k)).mapped = true := by
  have hag := fastMem_agrees_toMemory fm
  rw [FastMem.canWrite_eq hag] at hcw
  unfold Mem.canWrite at hcw
  have hwx := allPerm_mem_byte hk hcw
  rw [← FastMem.perm_eq hag] at hwx
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwx
  refine ⟨hwx.1, hwx.2, ?_⟩
  cases hp : fm.perm (base + BitVec.ofNat 64 k) with
  | none => rw [hp] at hwx; cases hwx.1
  | some _ => rfl

theorem resolved_read8_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len k : Nat}
    (hv : resolvedAddrValid ps len ra) (hk : k < len)
    (hcr : ps.fs.mem.canRead ra.shadowEa len = true) :
    ByteTag.Agrees ρ ps.mmaps.length
      (ps.fs.mem.read8 (ra.shadowEa + BitVec.ofNat 64 k))
      (m.read8 (ra.realEa ρ + BitVec.ofNat 64 k))
      (ps.getMemTag (ra.shadowEa + BitVec.ofNat 64 k)) := by
  have hmp := (canRead_fastMem_byte hk hcr).2
  have hcor := resolved_byte_corresp hm hv hk
    (by cases ra with | static _ => exact Or.inl hmp | rel _ _ _ => trivial)
  exact hcor.2.2.2.2 hmp

private theorem readMemByteTag8_get {mt : BinTree LineTag} {shEa : BitVec 64} {len j : Nat}
    (hj : j < 8) :
    (readMemByteTag8 mt shEa len).get j =
      if j < len then getMemTagAt mt (shEa + BitVec.ofNat 64 j).toNat else .conc := by
  unfold readMemByteTag8
  cases mt with
  | empty =>
    rw [getMemTagAt_eq, btGet_empty]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp [ByteTag8.allConc, ByteTag8.get]
  | twig _ _ | branch _ _ =>
    match j, hj with
    | 0, _ => simp only [ByteTag8.get, bv64_add_ofNat_zero]
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp only [ByteTag8.get]

private theorem extractLsb'_self8 (b : BitVec 8) : b.extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]

private theorem bv_getLsbD_ge {k : Nat} (v : BitVec k) {i : Nat} (hi : k ≤ i) :
    v.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem extractLsb'_append_lo {n m k : Nat} (hi : BitVec n) (lo : BitVec m)
    (h : k + 8 ≤ m) : (hi ++ lo).extractLsb' k 8 = lo.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hii
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hii, decide_true, Bool.true_and]
  have hlt : k + i < m := by omega
  simp only [hlt, ↓reduceIte]

private theorem extractLsb'_append_hi {n m k : Nat} (hi : BitVec n) (lo : BitVec m)
    (h : m ≤ k) : (hi ++ lo).extractLsb' k 8 = hi.extractLsb' (k - m) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hii
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hii, decide_true, Bool.true_and]
  have hge : ¬ (k + i < m) := by omega
  simp only [hge, ↓reduceIte]
  congr 1; omega

private theorem extractLsb'_read16_eq (m : Memory) (a : BitVec 64) :
    (m.read16 a).extractLsb' 0 8 = m.read8 a ∧
    (m.read16 a).extractLsb' 8 8 = m.read8 (a + 1#64) := by
  unfold Mem.read16
  refine ⟨?_, ?_⟩
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_self8, BitVec.add_zero]
  · rw [extractLsb'_append_hi _ _ (by omega)]; exact extractLsb'_self8 _

private theorem extractLsb'_read32_eq (m : Memory) (a : BitVec 64) :
    (m.read32 a).extractLsb' 0 8 = m.read8 a ∧
    (m.read32 a).extractLsb' 8 8 = m.read8 (a + 1#64) ∧
    (m.read32 a).extractLsb' 16 8 = m.read8 (a + 2#64) ∧
    (m.read32 a).extractLsb' 24 8 = m.read8 (a + 3#64) := by
  unfold Mem.read32
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_self8, BitVec.add_zero]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_self8]

private theorem extractLsb'_read64_eq (m : Memory) (a : BitVec 64) :
    (m.read64 a).extractLsb' 0 8 = m.read8 a ∧
    (m.read64 a).extractLsb' 8 8 = m.read8 (a + 1#64) ∧
    (m.read64 a).extractLsb' 16 8 = m.read8 (a + 2#64) ∧
    (m.read64 a).extractLsb' 24 8 = m.read8 (a + 3#64) ∧
    (m.read64 a).extractLsb' 32 8 = m.read8 (a + 4#64) ∧
    (m.read64 a).extractLsb' 40 8 = m.read8 (a + 5#64) ∧
    (m.read64 a).extractLsb' 48 8 = m.read8 (a + 6#64) ∧
    (m.read64 a).extractLsb' 56 8 = m.read8 (a + 7#64) := by
  unfold Mem.read64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_self8, BitVec.add_zero]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_lo _ _ (by omega), extractLsb'_self8]
  · rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
        extractLsb'_append_hi _ _ (by omega), extractLsb'_self8]

private theorem extractLsb'_zeroExtend64_eq {k : Nat} (v : BitVec k) (j : Nat) (hj : j < 8) :
    (v.zeroExtend 64).extractLsb' (8 * j) 8 =
      if 8 * j + 8 ≤ k then v.extractLsb' (8 * j) 8
      else if k ≤ 8 * j then 0#8
      else (v.zeroExtend 64).extractLsb' (8 * j) 8 := by
  split
  · rename_i hle
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
      decide_true, Bool.true_and]
    have hlt1 : 8 * j + i < 64 := by omega
    simp only [hlt1, decide_true, Bool.true_and]
  · split
    · rename_i _ hge
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      rw [bv_getLsbD_ge v (by omega), Bool.and_false]
    · rfl

private theorem extractLsb'_signExtend64_low_eq {k : Nat} (v : BitVec k) (j : Nat)
    (hle : 8 * j + 8 ≤ k) (hj : j < 8) :
    (v.signExtend 64).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  have h1 : 8 * j + i < 64 := by omega
  have h2 : 8 * j + i < k := by omega
  simp only [h1, h2, decide_true, Bool.true_and, ↓reduceIte]

private theorem extractLsb'_readSized_low_eq (m : Memory) (sz : MemWidth) (signed : Bool)
    (a : BitVec 64) {j : Nat} (hj : j < sz.bytes) :
    (m.readSized sz signed a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  cases sz with
  | B8 =>
    have hj0 : j = 0 := by simp [MemWidth.bytes] at hj; omega
    subst hj0
    rw [bv64_add_ofNat_zero]
    cases signed with
    | false =>
      simp only [Mem.readSized, Bool.false_eq_true, ↓reduceIte]
      rw [extractLsb'_zeroExtend64_eq (m.read8 a) 0 (by omega), ite_true_of (by omega), extractLsb'_self8]
    | true =>
      simp only [Mem.readSized, ↓reduceIte]
      rw [extractLsb'_signExtend64_low_eq (m.read8 a) 0 (by omega) (by omega), extractLsb'_self8]
  | H16 =>
    have hj2 : j < 2 := by simpa [MemWidth.bytes] using hj
    have h16 := extractLsb'_read16_eq m a
    cases signed with
    | false =>
      simp only [Mem.readSized, Bool.false_eq_true, ↓reduceIte]
      rw [extractLsb'_zeroExtend64_eq (m.read16 a) j (by omega), ite_true_of (by omega)]
      match j, hj2 with
      | 0, _ => rw [bv64_add_ofNat_zero]; exact h16.1
      | 1, _ => exact h16.2
    | true =>
      simp only [Mem.readSized, ↓reduceIte]
      rw [extractLsb'_signExtend64_low_eq (m.read16 a) j (by omega) (by omega)]
      match j, hj2 with
      | 0, _ => rw [bv64_add_ofNat_zero]; exact h16.1
      | 1, _ => exact h16.2
  | W32 =>
    have hj4 : j < 4 := by simpa [MemWidth.bytes] using hj
    have h32 := extractLsb'_read32_eq m a
    cases signed with
    | false =>
      simp only [Mem.readSized, Bool.false_eq_true, ↓reduceIte]
      rw [extractLsb'_zeroExtend64_eq (m.read32 a) j (by omega), ite_true_of (by omega)]
      match j, hj4 with
      | 0, _ => rw [bv64_add_ofNat_zero]; exact h32.1
      | 1, _ => exact h32.2.1
      | 2, _ => exact h32.2.2.1
      | 3, _ => exact h32.2.2.2
    | true =>
      simp only [Mem.readSized, ↓reduceIte]
      rw [extractLsb'_signExtend64_low_eq (m.read32 a) j (by omega) (by omega)]
      match j, hj4 with
      | 0, _ => rw [bv64_add_ofNat_zero]; exact h32.1
      | 1, _ => exact h32.2.1
      | 2, _ => exact h32.2.2.1
      | 3, _ => exact h32.2.2.2
  | X64 =>
    have hj8 : j < 8 := by simpa [MemWidth.bytes] using hj
    have h64 := extractLsb'_read64_eq m a
    cases signed <;> dsimp only [Mem.readSized] <;>
      match j, hj8 with
      | 0, _ => rw [bv64_add_ofNat_zero]; exact h64.1
      | 1, _ => exact h64.2.1
      | 2, _ => exact h64.2.2.1
      | 3, _ => exact h64.2.2.2.1
      | 4, _ => exact h64.2.2.2.2.1
      | 5, _ => exact h64.2.2.2.2.2.1
      | 6, _ => exact h64.2.2.2.2.2.2.1
      | 7, _ => exact h64.2.2.2.2.2.2.2

private theorem extractLsb'_readSized_unsigned_hi_zero (m : Memory) (sz : MemWidth)
    (a : BitVec 64) {j : Nat} (hj : j < 8) (hge : sz.bytes ≤ j) :
    (m.readSized sz false a).extractLsb' (8 * j) 8 = 0#8 := by
  cases sz with
  | B8 =>
    simp only [MemWidth.bytes] at hge
    simp only [Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [extractLsb'_zeroExtend64_eq (m.read8 a) j hj, ite_false_of (by omega), ite_true_of (by omega)]
  | H16 =>
    simp only [MemWidth.bytes] at hge
    simp only [Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [extractLsb'_zeroExtend64_eq (m.read16 a) j hj, ite_false_of (by omega), ite_true_of (by omega)]
  | W32 =>
    simp only [MemWidth.bytes] at hge
    simp only [Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [extractLsb'_zeroExtend64_eq (m.read32 a) j hj, ite_false_of (by omega), ite_true_of (by omega)]
  | X64 => simp only [MemWidth.bytes] at hge; omega

/-- Soundness of `readSized` + `readMemRegTag` masked to target register width `w`. -/
theorem resolved_readSized_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} (w : Width) (sz : MemWidth) (signed : Bool)
    (hv : resolvedAddrValid ps sz.bytes ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true) :
    let shRaw := ps.fs.mem.readSized sz signed ra.shadowEa
    let reRaw := m.readSized sz signed (ra.realEa ρ)
    let mask (v : BitVec 64) : BitVec 64 :=
      match w with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v
    RegTag.Agrees ρ ps.mmaps.length (mask shRaw) (mask reRaw)
      (readMemRegTag ps.memTags w sz signed ra.shadowEa) := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  have hsh_eq : ps.fs.mem.readSized sz signed ra.shadowEa =
      (fastMemToMemory ps.fs.mem).readSized sz signed ra.shadowEa :=
    FastMem.readSized_eq hagSh sz signed ra.shadowEa
  have hbyte : ∀ j < sz.bytes,
      ByteTag.Agrees ρ ps.mmaps.length
        ((fastMemToMemory ps.fs.mem).readSized sz signed ra.shadowEa |>.extractLsb' (8 * j) 8)
        ((m.readSized sz signed (ra.realEa ρ)).extractLsb' (8 * j) 8)
        (getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 j).toNat) := by
    intro j hj
    rw [extractLsb'_readSized_low_eq (fastMemToMemory ps.fs.mem) sz signed ra.shadowEa hj,
        extractLsb'_readSized_low_eq m sz signed (ra.realEa ρ) hj,
        ← FastMem.read8_eq hagSh]
    exact resolved_read8_agrees hm hv hj hcr
  have hall_eq_of_conc :
      (∀ j < sz.bytes, getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 j).toNat = .conc) →
      m.readSized sz signed (ra.realEa ρ) = (fastMemToMemory ps.fs.mem).readSized sz signed ra.shadowEa := by
    intro hconc
    have hlow : ∀ j < sz.bytes,
        m.read8 (ra.realEa ρ + BitVec.ofNat 64 j) =
        (fastMemToMemory ps.fs.mem).read8 (ra.shadowEa + BitVec.ofNat 64 j) := by
      intro j hj
      have hb := hbyte j hj
      rw [hconc j hj] at hb
      rw [extractLsb'_readSized_low_eq m sz signed (ra.realEa ρ) hj,
          extractLsb'_readSized_low_eq (fastMemToMemory ps.fs.mem) sz signed ra.shadowEa hj] at hb
      exact hb
    cases sz with
    | B8 =>
      have h0 := hlow 0 (by simp [MemWidth.bytes]); simp only [bv64_add_ofNat_zero] at h0
      cases signed <;> simp [Mem.readSized, h0]
    | H16 =>
      have h0 := hlow 0 (by simp [MemWidth.bytes]); simp only [bv64_add_ofNat_zero] at h0
      have h1 := hlow 1 (by simp [MemWidth.bytes])
      have h16 : m.read16 (ra.realEa ρ) = (fastMemToMemory ps.fs.mem).read16 ra.shadowEa := by
        simp [Mem.read16, h0, h1]
      cases signed <;> simp [Mem.readSized, h16]
    | W32 =>
      have h0 := hlow 0 (by simp [MemWidth.bytes]); simp only [bv64_add_ofNat_zero] at h0
      have h1 := hlow 1 (by simp [MemWidth.bytes])
      have h2 := hlow 2 (by simp [MemWidth.bytes])
      have h3 := hlow 3 (by simp [MemWidth.bytes])
      have h32 : m.read32 (ra.realEa ρ) = (fastMemToMemory ps.fs.mem).read32 ra.shadowEa := by
        simp [Mem.read32, h0, h1, h2, h3]
      cases signed <;> simp [Mem.readSized, h32]
    | X64 =>
      have h0 := hlow 0 (by simp [MemWidth.bytes]); simp only [bv64_add_ofNat_zero] at h0
      have h1 := hlow 1 (by simp [MemWidth.bytes])
      have h2 := hlow 2 (by simp [MemWidth.bytes])
      have h3 := hlow 3 (by simp [MemWidth.bytes])
      have h4 := hlow 4 (by simp [MemWidth.bytes])
      have h5 := hlow 5 (by simp [MemWidth.bytes])
      have h6 := hlow 6 (by simp [MemWidth.bytes])
      have h7 := hlow 7 (by simp [MemWidth.bytes])
      have h64 : m.read64 (ra.realEa ρ) = (fastMemToMemory ps.fs.mem).read64 ra.shadowEa := by
        simp [Mem.read64, h0, h1, h2, h3, h4, h5, h6, h7]
      cases signed <;> simp [Mem.readSized, h64]
  have hextract_mask : ∀ (w' : Width) (v : BitVec 64) (j : Nat), j < 8 →
      (match w' with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v).extractLsb' (8 * j) 8 =
      if w' = .W32 ∧ ¬ (j < 4) then 0#8 else v.extractLsb' (8 * j) 8 := by
    intro w' v j hj
    cases w' with
    | W64 =>
      have hne : ¬ (RegWidth.W64 = .W32 ∧ ¬ j < 4) := fun h => by cases h.1
      rw [ite_false_of hne]
    | W32 =>
      dsimp only
      by_cases hj4 : j < 4
      · have hne : ¬ (RegWidth.W32 = .W32 ∧ ¬ j < 4) := fun h => h.2 hj4
        rw [ite_false_of hne]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
        have h1 : 8 * j + i < 64 := by omega
        have h2 : 8 * j + i < 32 := by omega
        simp only [h1, h2, decide_true, Bool.true_and]
      · have hpos : RegWidth.W32 = .W32 ∧ ¬ j < 4 := ⟨rfl, hj4⟩
        rw [ite_true_of hpos]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        have h2 : ¬ (8 * j + i < 32) := by omega
        simp only [h2, decide_false, Bool.false_and, Bool.and_false]
  dsimp only
  rw [hsh_eq]
  unfold readMemRegTag
  cases hmt : ps.memTags with
  | empty =>
    dsimp only [RegTag.Agrees]
    have hconc : ∀ j < sz.bytes, getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 j).toNat = .conc := by
      intro j _; rw [hmt, getMemTagAt_eq, btGet_empty]
    rw [hall_eq_of_conc hconc]
  | twig _ _ | branch _ _ =>
    dsimp only
    rw [← hmt]
    cases w with
    | W64 =>
      dsimp only
      set bs := readMemByteTag8 ps.memTags ra.shadowEa sz.bytes with hbs_def
      cases signed with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        apply regTag_ofByteTag8_agrees
        intro j hj
        rw [hbs_def, readMemByteTag8_get hj]
        by_cases hjsz : j < sz.bytes
        · rw [ite_true_of hjsz]; exact hbyte j hjsz
        · rw [ite_false_of hjsz]
          rw [extractLsb'_readSized_unsigned_hi_zero m sz (ra.realEa ρ) hj (by omega),
              extractLsb'_readSized_unsigned_hi_zero (fastMemToMemory ps.fs.mem) sz ra.shadowEa hj (by omega)]
          rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hac : bs.isAllConc = true
        · rw [ite_true_of hac]
          dsimp only [RegTag.Agrees]
          apply hall_eq_of_conc
          intro j hj
          have hj8 : j < 8 := by cases sz <;> simp only [MemWidth.bytes] at hj <;> omega
          have hget := (byteTag8_isAllConc_iff bs).mp hac j hj8
          rw [hbs_def, readMemByteTag8_get hj8, ite_true_of hj] at hget
          exact hget
        · rw [ite_false_of hac]
          apply regTag_ofByteTag8_agrees
          intro j hj
          have hbs_at : ∀ k < sz.bytes, bs.get k = getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 k).toNat := by
            intro k hk
            have hk8 : k < 8 := by cases sz <;> simp only [MemWidth.bytes] at hk <;> omega
            rw [hbs_def, readMemByteTag8_get hk8, ite_true_of hk]
          cases sz with
          | B8 =>
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change ByteTag.Agrees _ _ _ _ (bs.get 0)
              rw [hbs_at 0 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 0 (by simp only [MemWidth.bytes]; omega)
            · trivial
            · trivial
            · trivial
            · trivial
            · trivial
            · trivial
            · trivial
          | H16 =>
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change ByteTag.Agrees _ _ _ _ (bs.get 0)
              rw [hbs_at 0 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 0 (by simp only [MemWidth.bytes]; omega)
            · change ByteTag.Agrees _ _ _ _ (bs.get 1)
              rw [hbs_at 1 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 1 (by simp only [MemWidth.bytes]; omega)
            · trivial
            · trivial
            · trivial
            · trivial
            · trivial
            · trivial
          | W32 =>
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change ByteTag.Agrees _ _ _ _ (bs.get 0)
              rw [hbs_at 0 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 0 (by simp only [MemWidth.bytes]; omega)
            · change ByteTag.Agrees _ _ _ _ (bs.get 1)
              rw [hbs_at 1 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 1 (by simp only [MemWidth.bytes]; omega)
            · change ByteTag.Agrees _ _ _ _ (bs.get 2)
              rw [hbs_at 2 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 2 (by simp only [MemWidth.bytes]; omega)
            · change ByteTag.Agrees _ _ _ _ (bs.get 3)
              rw [hbs_at 3 (by simp only [MemWidth.bytes]; omega)]; exact hbyte 3 (by simp only [MemWidth.bytes]; omega)
            · trivial
            · trivial
            · trivial
            · trivial
          | X64 =>
            rw [hbs_def, readMemByteTag8_get hj, ite_true_of (by simp only [MemWidth.bytes]; exact hj)]
            exact hbyte j (by simp only [MemWidth.bytes]; exact hj)
    | W32 =>
      dsimp only
      set readLen := min sz.bytes 4 with hrl_def
      set bs := readMemByteTag8 ps.memTags ra.shadowEa readLen with hbs_def
      have hrl_le_sz : readLen ≤ sz.bytes := Nat.min_le_left _ _
      have hrl_le_4 : readLen ≤ 4 := Nat.min_le_right _ _
      cases signed with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        apply regTag_ofByteTag8_agrees
        intro j hj
        rw [hextract_mask .W32 _ j hj, hextract_mask .W32 _ j hj, hbs_def, readMemByteTag8_get hj]
        by_cases hj4 : j < 4
        · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ j < 4) := fun h => h.2 hj4
          rw [ite_false_of hnf, ite_false_of hnf]
          have hj_iff : j < readLen ↔ j < sz.bytes := by rw [hrl_def]; omega
          by_cases hjsz : j < sz.bytes
          · rw [ite_true_of (hj_iff.mpr hjsz)]; exact hbyte j hjsz
          · rw [ite_false_of (fun h => hjsz (hj_iff.mp h))]
            rw [extractLsb'_readSized_unsigned_hi_zero m sz (ra.realEa ρ) hj (by omega),
                extractLsb'_readSized_unsigned_hi_zero (fastMemToMemory ps.fs.mem) sz ra.shadowEa hj (by omega)]
            rfl
        · have hpos : RegWidth.W32 = .W32 ∧ ¬ j < 4 := ⟨rfl, hj4⟩
          rw [ite_true_of hpos, ite_true_of hpos, ite_false_of (by omega)]; rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hac : bs.isAllConc = true
        · rw [ite_true_of hac]
          dsimp only [RegTag.Agrees]
          have hlow_conc : ∀ j < readLen,
              getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 j).toNat = .conc := by
            intro j hj
            have hget := (byteTag8_isAllConc_iff bs).mp hac j (by omega)
            rw [hbs_def, readMemByteTag8_get (by omega), ite_true_of hj] at hget
            exact hget
          apply bv64_eq_of_bytes_eq
          intro j hj
          rw [hextract_mask .W32 _ j hj, hextract_mask .W32 _ j hj]
          by_cases hj4 : j < 4
          · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ j < 4) := fun h => h.2 hj4
            rw [ite_false_of hnf, ite_false_of hnf]
            cases sz with
            | X64 =>
              have hb := hbyte j (by simp only [MemWidth.bytes]; omega)
              rw [hlow_conc j (by rw [hrl_def]; simp only [MemWidth.bytes]; omega)] at hb
              exact hb
            | B8 | H16 | W32 =>
              rw [hall_eq_of_conc (fun k hk => hlow_conc k (by rw [hrl_def]; simp only [MemWidth.bytes] at hk ⊢; omega))]
          · rw [ite_true_of ⟨rfl, hj4⟩, ite_true_of ⟨rfl, hj4⟩]
        · rw [ite_false_of hac]
          apply regTag_ofByteTag8_agrees
          intro j hj
          rw [hextract_mask .W32 _ j hj, hextract_mask .W32 _ j hj]
          have hbs_at : ∀ k < readLen, bs.get k = getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 k).toNat := by
            intro k hk
            rw [hbs_def, readMemByteTag8_get (by omega), ite_true_of hk]
          cases sz with
          | B8 =>
            have hrl1 : readLen = 1 := rfl
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 0 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 0)
              rw [hbs_at 0 (by omega)]; exact hbyte 0 (by simp only [MemWidth.bytes]; omega)
            · trivial
            · trivial
            · trivial
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
          | H16 =>
            have hrl2 : readLen = 2 := rfl
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 0 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 0)
              rw [hbs_at 0 (by omega)]; exact hbyte 0 (by simp only [MemWidth.bytes]; omega)
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 1 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 1)
              rw [hbs_at 1 (by omega)]; exact hbyte 1 (by simp only [MemWidth.bytes]; omega)
            · trivial
            · trivial
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
          | W32 =>
            have hrl4 : readLen = 4 := rfl
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 0 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 0)
              rw [hbs_at 0 (by omega)]; exact hbyte 0 (by simp only [MemWidth.bytes]; omega)
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 1 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 1)
              rw [hbs_at 1 (by omega)]; exact hbyte 1 (by simp only [MemWidth.bytes]; omega)
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 2 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 2)
              rw [hbs_at 2 (by omega)]; exact hbyte 2 (by simp only [MemWidth.bytes]; omega)
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ 3 < 4) := by omega
              rw [ite_false_of hnf, ite_false_of hnf]
              change ByteTag.Agrees _ _ _ _ (bs.get 3)
              rw [hbs_at 3 (by omega)]; exact hbyte 3 (by simp only [MemWidth.bytes]; omega)
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
            · rw [ite_true_of ⟨rfl, by omega⟩, ite_true_of ⟨rfl, by omega⟩]; rfl
          | X64 =>
            rw [hbs_def, readMemByteTag8_get hj]
            have hrl4 : readLen = 4 := rfl
            by_cases hj4 : j < 4
            · have hnf : ¬ (RegWidth.W32 = .W32 ∧ ¬ j < 4) := fun h => h.2 hj4
              rw [ite_false_of hnf, ite_false_of hnf, ite_true_of (by omega)]
              exact hbyte j (by simp only [MemWidth.bytes]; exact hj)
            · rw [ite_true_of ⟨rfl, hj4⟩, ite_true_of ⟨rfl, hj4⟩, ite_false_of (by omega)]; rfl

private theorem extractLsb'_readSimdSized_eq (m : Memory) (sz : SimdMemSize) (a : BitVec 64)
    {j : Nat} (hj : j < 16) :
    (m.readSimdSized sz a).extractLsb' (8 * j) 8 =
      if j < sz.bytes then m.read8 (a + BitVec.ofNat 64 j) else 0#8 := by
  have hz128 : ∀ {k : Nat} (v : BitVec k),
      (v.zeroExtend 128).extractLsb' (8 * j) 8 =
        if 8 * j + 8 ≤ k then v.extractLsb' (8 * j) 8
        else if k ≤ 8 * j then 0#8
        else (v.zeroExtend 128).extractLsb' (8 * j) 8 := by
    intro k v
    split
    · rename_i hle
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      have h1 : 8 * j + i < 128 := by omega
      simp only [h1, decide_true, Bool.true_and]
    · split
      · rename_i _ hge
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        rw [bv_getLsbD_ge v (by omega), Bool.and_false]
      · rfl
  have hread64_byte : ∀ (x : BitVec 64) (t : Nat), t < 8 →
      (m.read64 x).extractLsb' (8 * t) 8 = m.read8 (x + BitVec.ofNat 64 t) := by
    intro x t ht
    have h64 := extractLsb'_read64_eq m x
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [bv64_add_ofNat_zero]; exact h64.1
    · exact h64.2.1
    · exact h64.2.2.1
    · exact h64.2.2.2.1
    · exact h64.2.2.2.2.1
    · exact h64.2.2.2.2.2.1
    · exact h64.2.2.2.2.2.2.1
    · exact h64.2.2.2.2.2.2.2
  cases sz with
  | B8 =>
    simp only [Mem.readSimdSized, SimdMemSize.bytes]
    rw [hz128]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.mul_zero, Nat.zero_add, Nat.le_refl, ↓reduceIte,
        Nat.zero_lt_one, bv64_add_ofNat_zero]; exact extractLsb'_self8 _
    · rw [ite_false_of (by omega), ite_true_of (by omega), ite_false_of (by omega)]
  | H16 =>
    simp only [Mem.readSimdSized, SimdMemSize.bytes]
    rw [hz128]
    by_cases hj2 : j < 2
    · rw [ite_true_of (by omega), ite_true_of hj2]
      have h16 := extractLsb'_read16_eq m a
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [bv64_add_ofNat_zero]; exact h16.1
      · exact h16.2
    · rw [ite_false_of (by omega), ite_true_of (by omega), ite_false_of hj2]
  | S32 =>
    simp only [Mem.readSimdSized, SimdMemSize.bytes]
    rw [hz128]
    by_cases hj4 : j < 4
    · rw [ite_true_of (by omega), ite_true_of hj4]
      have h32 := extractLsb'_read32_eq m a
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · rw [bv64_add_ofNat_zero]; exact h32.1
      · exact h32.2.1
      · exact h32.2.2.1
      · exact h32.2.2.2
    · rw [ite_false_of (by omega), ite_true_of (by omega), ite_false_of hj4]
  | D64 =>
    simp only [Mem.readSimdSized, SimdMemSize.bytes]
    rw [hz128]
    by_cases hj8 : j < 8
    · rw [ite_true_of (by omega), ite_true_of hj8]
      exact hread64_byte a j hj8
    · rw [ite_false_of (by omega), ite_true_of (by omega), ite_false_of hj8]
  | Q128 =>
    simp only [Mem.readSimdSized, SimdMemSize.bytes, hj, ↓reduceIte, Mem.read128]
    by_cases hj8 : j < 8
    · have hex : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
          (m.read64 a).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        have hlt : 8 * j + i < 64 := by omega
        simp only [hlt, ↓reduceIte]
      rw [hex]
      exact hread64_byte a j hj8
    · have hex : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
          (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        have hge : ¬ (8 * j + i < 64) := by omega
        simp only [hge, ↓reduceIte]
        congr 1; omega
      rw [hex, hread64_byte (a + 8#64) (j - 8) (by omega)]
      congr 1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega

theorem resolved_readSimdSized_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} (sz : SimdMemSize)
    (hv : resolvedAddrValid ps sz.bytes ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa sz.bytes = true) :
    VRegTag.Agrees ρ ps.mmaps.length
      (ps.fs.mem.readSimdSized sz ra.shadowEa)
      (m.readSimdSized sz (ra.realEa ρ))
      (readMemVRegTag ps.memTags ra.shadowEa sz.bytes) := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.readSimdSized_eq hagSh]
  unfold readMemVRegTag
  cases hmt : ps.memTags with
  | empty =>
    dsimp only [VRegTag.Agrees]
    apply bv128_eq_of_bytes_eq
    intro j hj
    rw [extractLsb'_readSimdSized_eq m sz (ra.realEa ρ) hj,
        extractLsb'_readSimdSized_eq (fastMemToMemory ps.fs.mem) sz ra.shadowEa hj]
    split
    · rename_i hjsz
      have hb := resolved_read8_agrees hm hv hjsz hcr
      rw [PartialFastState.getMemTag, hmt, getMemTagAt_eq, btGet_empty] at hb
      rw [← FastMem.read8_eq hagSh]; exact hb
    · rfl
  | twig _ _ | branch _ _ =>
    dsimp only
    rw [← hmt]
    have hbyte : ∀ j < 16,
        ByteTag.Agrees ρ ps.mmaps.length
          (((fastMemToMemory ps.fs.mem).readSimdSized sz ra.shadowEa).extractLsb' (8 * j) 8)
          ((m.readSimdSized sz (ra.realEa ρ)).extractLsb' (8 * j) 8)
          (if j < sz.bytes then getMemTagAt ps.memTags (ra.shadowEa + BitVec.ofNat 64 j).toNat else .conc) := by
      intro j hj
      rw [extractLsb'_readSimdSized_eq m sz (ra.realEa ρ) hj,
          extractLsb'_readSimdSized_eq (fastMemToMemory ps.fs.mem) sz ra.shadowEa hj]
      split
      · rename_i hjsz
        rw [← FastMem.read8_eq hagSh]
        exact resolved_read8_agrees hm hv hjsz hcr
      · rfl
    by_cases hle8 : sz.bytes ≤ 8
    · simp only [hle8, ↓reduceIte]
      apply vregTag_ofByteTag8s_agrees
      · intro j hj
        rw [readMemByteTag8_get hj]
        exact hbyte j (by omega)
      · intro j hj
        have hge : ¬ (j + 8 < sz.bytes) := by omega
        have hb := hbyte (j + 8) (by omega)
        rw [ite_false_of hge] at hb
        have hc : ByteTag8.allConc.get j = .conc := by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hc]; exact hb
    · have hsz16 : sz.bytes = 16 := by cases sz <;> simp [SimdMemSize.bytes] at hle8 ⊢
      simp only [hle8, ↓reduceIte]
      apply vregTag_ofByteTag8s_agrees
      · intro j hj
        rw [readMemByteTag8_get hj]
        have hjlt : j < sz.bytes := by omega
        rw [ite_true_of (by omega)]
        have hb := hbyte j (by omega)
        rwa [ite_true_of hjlt] at hb
      · intro j hj
        rw [readMemByteTag8_get hj]
        have hjlt : j + 8 < sz.bytes := by omega
        rw [ite_true_of (by omega)]
        have hadd8 : (ra.shadowEa + 8#64) + BitVec.ofNat 64 j = ra.shadowEa + BitVec.ofNat 64 (j + 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [hadd8]
        have hb := hbyte (j + 8) (by omega)
        rwa [ite_true_of hjlt] at hb

theorem setMem_mem (fs : FastState) (fm : FastMem) : (fs.setMem fm).mem = fm := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases fm with ⟨_, _, _⟩
  rfl

private theorem canRead1_of_r_not_lf {m : Memory} {a : BitVec 64}
    (hr : (m.perm a).r = true) (hlf : m.isLazyFree a = false) :
    m.canRead a 1 = true := by
  unfold Mem.canRead Mem.allPerm Mem.allMetaReadable Mem.metaReadable
  rw [hr]
  unfold Mem.isLazyFree at hlf
  cases hc : m.cells a with
  | none => rfl
  | some c =>
    rcases c with ⟨_ | ⟨p, v⟩, b⟩
    · rfl
    · rw [hc] at hlf
      dsimp only at hlf
      change (true && true) && (VmMeta.readable v && true) = true
      have : VmMeta.readable v = true := by
        change !v.lazyFree = true
        rw [hlf]; rfl
      rw [this]; rfl

private theorem shadowBaseOfId_add_bv_toNat {id : Nat} (hid : id < MAX_MMAP_COUNT)
    {off : BitVec 64} (hoff : off.toNat ≤ MAX_MMAP_SIZE) :
    (shadowBaseOfId id + off).toNat = (shadowBaseOfId id).toNat + off.toNat := by
  have h := shadowBaseOfId_add_toNat hid hoff
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

private theorem resolved_readBytes_loop {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa len = true)
    (hconc : memRangeAllConc ps.memTags ra.shadowEa len = true) :
    ∀ (n k : Nat), k + n ≤ len →
      Mem.readBytes (fastMemToMemory ps.fs.mem) (ra.shadowEa + BitVec.ofNat 64 k) n =
      Mem.readBytes m (ra.realEa ρ + BitVec.ofNat 64 k) n
  | 0, _, _ => by change [] = []; rfl
  | r + 1, k, hk => by
    change (fastMemToMemory ps.fs.mem).read8 (ra.shadowEa + BitVec.ofNat 64 k) ::
        Mem.readBytes (fastMemToMemory ps.fs.mem) ((ra.shadowEa + BitVec.ofNat 64 k) + 1#64) r =
      m.read8 (ra.realEa ρ + BitVec.ofNat 64 k) ::
        Mem.readBytes m ((ra.realEa ρ + BitVec.ofNat 64 k) + 1#64) r
    have hagSh := fastMem_agrees_toMemory ps.fs.mem
    have hb := resolved_read8_agrees hm hv (by omega : k < len) hcr
    have hc := memRangeAllConc_sound hconc k (by omega)
    rw [PartialFastState.getMemTag, hc] at hb
    have hhead : (fastMemToMemory ps.fs.mem).read8 (ra.shadowEa + BitVec.ofNat 64 k) =
        m.read8 (ra.realEa ρ + BitVec.ofNat 64 k) := by
      rw [← FastMem.read8_eq hagSh]
      exact hb.symm
    have htail : Mem.readBytes (fastMemToMemory ps.fs.mem) ((ra.shadowEa + BitVec.ofNat 64 k) + 1#64) r =
        Mem.readBytes m ((ra.realEa ρ + BitVec.ofNat 64 k) + 1#64) r := by
      have ha1 : ∀ x : BitVec 64, (x + BitVec.ofNat 64 k) + 1#64 = x + BitVec.ofNat 64 (k + 1) := by
        intro x; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha1, ha1]
      exact resolved_readBytes_loop hm hv hcr hconc r (k + 1) (by omega)
    rw [hhead, htail]

theorem resolved_readBytes_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa len = true)
    (hconc : memRangeAllConc ps.memTags ra.shadowEa len = true) :
    ps.fs.mem.readBytes ra.shadowEa len = m.readBytes (ra.realEa ρ) len := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.readBytes_eq hagSh]
  have h0 := resolved_readBytes_loop hm hv hcr hconc len 0 (by omega)
  rw [bv64_add_ofNat_zero, bv64_add_ofNat_zero] at h0
  exact h0

theorem readCStringAuxPartial_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr}
    (hBaseValid : match ra with
      | .static a => a.toNat < USER_VA_LIMIT
      | .rel id sz off => ∃ r ∈ ps.mmaps, r.id = id ∧ r.size = sz ∧ r.active = true ∧ off.toNat ≤ sz)
    : ∀ (fuel step : Nat) (acc : List Char) (res : FsResolve String),
      readCStringAuxPartial ps ra step fuel acc = some res →
      readCStringAux m (ra.realEa ρ + BitVec.ofNat 64 step) fuel acc = res
  | 0, _, _, res, h => by
    dsimp only [readCStringAuxPartial, readCStringAux] at h ⊢
    exact Option.some.inj h
  | fuel + 1, step, acc, res, h => by
    dsimp only [readCStringAuxPartial] at h
    by_cases hib : ra.inBounds (step + 1) = false
    · rw [hib] at h; simp at h
    · have hibT : ra.inBounds (step + 1) = true := by
        cases h0 : ra.inBounds (step + 1) with
        | false => exact absurd h0 hib
        | true => rfl
      simp only [hibT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hv : resolvedAddrValid ps (step + 1) ra := by
        cases ra with
        | static a =>
          simp only [ResolvedAddr.inBounds, decide_eq_true_eq] at hibT
          exact hibT
        | rel id sz off =>
          simp only [ResolvedAddr.inBounds, decide_eq_true_eq] at hibT
          rcases hBaseValid with ⟨r, hrmem, hid, hsz, hact, _⟩
          exact ⟨r, hrmem, hid, hsz, hact, hibT⟩
      have hsh_lt : ra.shadowEa.toNat + step < 2 ^ 64 := by
        cases ra with
        | static a =>
          simp only [ResolvedAddr.inBounds, decide_eq_true_eq] at hibT
          unfold USER_VA_LIMIT at hibT; dsimp only [ResolvedAddr.shadowEa]; omega
        | rel id sz off =>
          rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
          have hwf := hm.mmapsWf.2.1 r hrmem
          have hsh := shadowBaseOfId_props (Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1)
          have hadd := shadowBaseOfId_add_bv_toNat (Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1)
            (show off.toNat ≤ MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
          dsimp only [ResolvedAddr.shadowEa]
          rw [hadd]; unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega
      set sh := ra.shadowEa + BitVec.ofNat 64 step
      set re := ra.realEa ρ + BitVec.ofNat 64 step
      dsimp only [readCStringAux]
      by_cases hr : (ps.fs.mem.perm sh).r = false
      · simp only [hr, Bool.not_false, ↓reduceIte] at h
        have hperm_eq : m.perm re = ps.fs.mem.perm sh := by
          cases ra with
          | static a =>
            by_cases hsafe : staticUnmappedSafe ps sh = true
            · have hnot := staticUnmappedSafe_not_inActive hm hsafe
              have hlt : sh.toNat < USER_VA_LIMIT := by
                simp only [ResolvedAddr.inBounds, decide_eq_true_eq] at hibT
                dsimp only [sh, ResolvedAddr.shadowEa]
                unfold USER_VA_LIMIT at hibT ⊢
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]; omega
              exact (hm.staticCells sh hlt hnot).1
            · rw [ite_false_of hsafe] at h; nomatch h
          | rel id sz off =>
            exact (resolved_byte_corresp hm hv (by omega : step < step + 1) trivial).1
        have hr_m : (m.perm re).r = false := by rw [hperm_eq, hr]
        simp only [hr_m, Bool.not_false, ↓reduceIte]
        cases ra with
        | static a =>
          dsimp only at h
          by_cases hsafe : staticUnmappedSafe ps sh = true
          · rw [ite_true_of hsafe] at h; exact Option.some.inj h
          · rw [ite_false_of hsafe] at h; nomatch h
        | rel _ _ _ =>
          exact Option.some.inj h
      · have hrT : (ps.fs.mem.perm sh).r = true := by
          cases h0 : (ps.fs.mem.perm sh).r with
          | false => exact absurd h0 hr
          | true => rfl
        simp only [hrT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hmp : (ps.fs.mem.perm sh).mapped = true := by
          cases hp : ps.fs.mem.perm sh with
          | none => rw [hp] at hrT; cases hrT
          | some _ => rfl
        have hcor := resolved_byte_corresp hm hv (by omega : step < step + 1)
          (by cases ra with | static _ => exact Or.inl hmp | rel _ _ _ => trivial)
        have hr_m : (m.perm re).r = true := by rw [hcor.1]; exact hrT
        simp only [hr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcr_sh : ps.fs.mem.canRead sh 1 = true := by
          have hagSh := fastMem_agrees_toMemory ps.fs.mem
          rw [FastMem.canRead_eq hagSh]
          have hlf : (fastMemToMemory ps.fs.mem).isLazyFree sh = false := by
            rw [← FastMem.isLazyFree_eq hagSh]; exact hcor.2.2.2.1
          exact canRead1_of_r_not_lf (by rw [← FastMem.perm_eq hagSh]; exact hrT) hlf
        have hcr_m : m.canRead re 1 = true :=
          canRead1_of_r_not_lf hr_m (hm.noLazyFree re)
        simp only [hcr_sh, hcr_m, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases htag : (ps.getMemTag sh != .conc) = true
        · simp only [htag, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr htag, Bool.false_eq_true, ↓reduceIte] at h
          have hconc : ps.getMemTag sh = .conc := by
            have := Bool.eq_false_iff.mpr htag
            simp only [bne_eq_false_iff_eq] at this; exact this
          have hbeq : m.read8 re = ps.fs.mem.read8 sh := by
            have hb := hcor.2.2.2.2 hmp; rw [hconc] at hb; exact hb
          rw [hbeq]
          by_cases hz : (ps.fs.mem.read8 sh == 0#8) = true
          · simp only [hz, ↓reduceIte] at h ⊢; exact Option.some.inj h
          · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hadd1 : re + 1#64 = ra.realEa ρ + BitVec.ofNat 64 (step + 1) := by
              dsimp only [re]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [hadd1]
            exact readCStringAuxPartial_sound hm hBaseValid fuel (step + 1) _ res h

/-- Single-byte write at `(ra, k)` (`k < len`) preserving `MemAgrees`, `KeepsFrozen`,
`GuardedPreserved`, and `GuardedStaticMapped`. -/
theorem resolved_write8_memAgrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {ra : ResolvedAddr} {len k : Nat}
    (hv : resolvedAddrValid ps len ra) (hk : k < len)
    (hw : (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).w = true)
    (hguard : resolvedOverlapsGuarded ps ra len = false)
    {shB reB : BitVec 8} {tag : ByteTag}
    (htag : ByteTag.Agrees ρ ps.mmaps.length shB reB tag) :
    let sh := ra.shadowEa + BitVec.ofNat 64 k
    let re := ra.realEa ρ + BitVec.ofNat 64 k
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.write8 sh shB),
                memTags := setMemTagAt ps.memTags sh.toNat tag }
    MemAgrees ρ ps' (m.write8 re reB) ∧
    m.KeepsFrozen (m.write8 re reB) ∧
    GuardedPreserved ps.guardedStatic m (m.write8 re reB) ∧
    GuardedStaticMapped ps' := by
  set sh := ra.shadowEa + BitVec.ofNat 64 k
  set re := ra.realEa ρ + BitVec.ofNat 64 k
  set ps' : PartialFastState :=
    { ps with fs := ps.fs.setMem (ps.fs.mem.write8 sh shB),
              memTags := setMemTagAt ps.memTags sh.toNat tag }
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  have hagSh' : (ps.fs.mem.write8 sh shB).Agrees ((fastMemToMemory ps.fs.mem).write8 sh shB) :=
    FastMem.write8_agrees hagSh sh shB
  have hsh_perm : ∀ a : BitVec 64, (ps.fs.mem.write8 sh shB).perm a = ps.fs.mem.perm a := by
    intro a
    rw [FastMem.perm_eq hagSh', perm_write8_eq, ← FastMem.perm_eq hagSh]
  have hsh_anon : ∀ a : BitVec 64, (ps.fs.mem.write8 sh shB).isAnon a = ps.fs.mem.isAnon a := by
    intro a
    rw [FastMem.isAnon_eq hagSh', FastMem.isAnon_eq hagSh]
    unfold Mem.isAnon Mem.write8; dsimp only
    by_cases heq : a = sh
    · subst heq; simp only [↓reduceIte]
      cases hc : (fastMemToMemory ps.fs.mem).cells sh with
      | none => rfl
      | some c => rcases c with ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
    · simp only [heq, ↓reduceIte]
  have hsh_lf : ∀ a : BitVec 64, (ps.fs.mem.write8 sh shB).isLazyFree a =
      if a = sh then false else ps.fs.mem.isLazyFree a := by
    intro a
    rw [FastMem.isLazyFree_eq hagSh', FastMem.isLazyFree_eq hagSh]
    unfold Mem.isLazyFree Mem.write8; dsimp only
    by_cases heq : a = sh
    · subst heq; simp only [↓reduceIte]
      cases hc : (fastMemToMemory ps.fs.mem).cells sh with
      | none => rfl
      | some c => rcases c with ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
    · simp only [heq, ↓reduceIte]
  have hsh_read : ∀ a : BitVec 64, (ps.fs.mem.write8 sh shB).read8 a =
      if a = sh then shB else ps.fs.mem.read8 a := by
    intro a
    rw [FastMem.read8_eq hagSh', FastMem.read8_eq hagSh]
    unfold Mem.read8 Mem.write8; dsimp only
    by_cases heq : a = sh
    · subst heq; simp only [↓reduceIte]
    · simp only [heq, ↓reduceIte]
  have hre_perm : ∀ a : BitVec 64, (m.write8 re reB).perm a = m.perm a := perm_write8_eq m re reB
  have hre_anon : ∀ a : BitVec 64, (m.write8 re reB).isAnon a = m.isAnon a := by
    intro a; unfold Mem.isAnon Mem.write8; dsimp only
    by_cases heq : a = re
    · subst heq; simp only [↓reduceIte]
      cases hc : m.cells re with
      | none => rfl
      | some c => rcases c with ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
    · simp only [heq, ↓reduceIte]
  have hre_lf : ∀ a : BitVec 64, (m.write8 re reB).isLazyFree a =
      if a = re then false else m.isLazyFree a := by
    intro a; unfold Mem.isLazyFree Mem.write8; dsimp only
    by_cases heq : a = re
    · subst heq; simp only [↓reduceIte]
      cases hc : m.cells re with
      | none => rfl
      | some c => rcases c with ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
    · simp only [heq, ↓reduceIte]
  have hre_read : ∀ a : BitVec 64, (m.write8 re reB).read8 a =
      if a = re then reB else m.read8 a := by
    intro a; unfold Mem.read8 Mem.write8; dsimp only
    by_cases heq : a = re
    · subst heq; simp only [↓reduceIte]
    · simp only [heq, ↓reduceIte]
  have hsh_mapped : (ps.fs.mem.perm sh).mapped = true := by
    cases hp : ps.fs.mem.perm sh with
    | none => rw [hp] at hw; cases hw
    | some _ => rfl
  have hcor_self := resolved_byte_corresp hm hv hk
    (by cases ra with | static _ => exact Or.inl hsh_mapped | rel _ _ _ => trivial)
  have hre_w : (m.perm re).w = true := by rw [hcor_self.1]; exact hw
  have hre_mapped : (m.perm re).mapped = true := by rw [hcor_self.1]; exact hsh_mapped
  have hkf : m.KeepsFrozen (m.write8 re reB) := keepsFrozen_write8_of_w hre_w reB
  have hgp : GuardedPreserved ps.guardedStatic m (m.write8 re reB) := by
    intro p hp a ha
    have hne : a ≠ re := by
      intro heq; subst heq
      cases ra with
      | static base =>
        unfold resolvedOverlapsGuarded at hguard
        have hdisj := overlapsGuarded_false_disjoint hguard p hp re ha
        have hre_nat : re.toNat = base.toNat + k := by
          dsimp only [re, ResolvedAddr.realEa]
          simp only [resolvedAddrValid, USER_VA_LIMIT] at hv
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
        exact hdisj (by omega)
      | rel id sz off =>
        rcases hv with ⟨r, hrmem, rfl, rfl, hact, hle⟩
        have hmp_a := (hgm p hp).2 re ha
        have hre_eq : re = ρ r.id + BitVec.ofNat 64 (off.toNat + k) := by
          dsimp only [re, ResolvedAddr.realEa]
          have hwf := hm.mmapsWf.2.1 r hrmem
          unfold MAX_MMAP_SIZE at hwf
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hre_eq] at hmp_a
        have hunm := hm.relDisjointStatic r hrmem hact (off.toNat + k) (by omega)
        rw [hunm] at hmp_a; cases hmp_a
    unfold Mem.write8; dsimp only; exact ite_false_of hne
  have hgm' : GuardedStaticMapped ps' :=
    guardedStaticMapped_congr_perm (ps1 := ps) (ps2 := ps') rfl
      (fun a _ hmp => by dsimp only [ps']; rw [setMem_mem, hsh_perm]; exact hmp) hgm
  refine ⟨?_, hkf, hgp, hgm'⟩
  refine
    { mmapsWf := hm.mmapsWf
      relBounds := hm.relBounds
      relDisjoint := hm.relDisjoint
      relDisjointStatic := fun r hrmem hact off hoff => by
        dsimp only [ps']; rw [setMem_mem, hsh_perm]; exact hm.relDisjointStatic r hrmem hact off hoff
      staticGapBounds := hm.staticGapBounds
      staticGapUnmapped := fun a ha hmp => by
        dsimp only [ps'] at hmp ⊢; rw [setMem_mem, hsh_perm] at hmp; exact hm.staticGapUnmapped a ha hmp
      shadowFresh := fun a ha => by
        dsimp only [ps']; rw [setMem_mem, hsh_perm]; exact hm.shadowFresh a ha
      shadowPerm := fun r hrmem hact off hoff => by
        dsimp only [ps']; rw [setMem_mem, hsh_perm, hsh_lf, hsh_anon]
        obtain ⟨hp0, hlf0, han0⟩ := hm.shadowPerm r hrmem hact off hoff
        refine ⟨hp0, ?_, han0⟩
        split
        · rfl
        · exact hlf0
      userVa := fun a hmp => hm.userVa a (by rwa [hre_perm] at hmp)
      noLazyFree := fun a => by
        rw [hre_lf]; split
        · rfl
        · exact hm.noLazyFree a
      shadowNoLazyFree := fun a ha => by
        dsimp only [ps']; rw [setMem_mem, hsh_lf]; split
        · rfl
        · exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => ?_
      mmapCells := fun r hrmem hact off hoff => ?_ }
  · dsimp only [ps']
    rw [setMem_mem, hre_perm, hsh_perm, hre_anon, hsh_anon]
    obtain ⟨hp, han, hbd⟩ := hm.staticCells a ha hnot
    refine ⟨hp, han, fun hmp => ?_⟩
    rw [hsh_read, hre_read]
    cases ra with
    | static base =>
      have hshre : sh = re := rfl
      by_cases haeq : a = re
      · subst haeq
        simp only [← hshre, ↓reduceIte, PartialFastState.getMemTag]
        rw [getMemTagAt_setMemTagAt_same ps.memTags sh.isLt tag]
        exact htag
      · have ha_ne_sh : a ≠ sh := by rwa [hshre]
        have ha_ne_nat : a.toNat ≠ sh.toNat := fun h => ha_ne_sh (BitVec.eq_of_toNat_eq h)
        simp only [haeq, ha_ne_sh, ↓reduceIte, PartialFastState.getMemTag]
        rw [getMemTagAt_setMemTagAt_ne ps.memTags sh.isLt a.isLt ha_ne_nat tag]
        exact hbd hmp
    | rel id sz off =>
      rcases hv with ⟨r, hrmem, rfl, rfl, hact, hle⟩
      have hwf := hm.mmapsWf.2.1 r hrmem
      have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1
      have hsh_ge : SHADOW_MMAP_BASE ≤ sh.toNat := by
        dsimp only [sh, ResolvedAddr.shadowEa]
        have hprops := shadowBaseOfId_props hcnt
        have hoff_add := shadowBaseOfId_add_bv_toNat hcnt
          (show off.toNat ≤ MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
        unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *
        rw [BitVec.toNat_add, hoff_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have ha_ne_sh : a ≠ sh := by
        intro heq; subst heq; unfold USER_VA_LIMIT SHADOW_MMAP_BASE at *; omega
      have ha_ne_nat : a.toNat ≠ sh.toNat := fun h => ha_ne_sh (BitVec.eq_of_toNat_eq h)
      have ha_ne_re : a ≠ re := by
        intro heq; subst heq
        apply hnot r hrmem
        have hrb := hm.relBounds r hrmem
        have hre_nat : re.toNat = (ρ r.id).toNat + off.toNat + k := by
          dsimp only [re, ResolvedAddr.realEa]
          unfold USER_VA_LIMIT at hrb
          have hoff_lt : (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, hoff_lt, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨hact, by omega, by omega⟩
      simp only [ha_ne_re, ha_ne_sh, ↓reduceIte, PartialFastState.getMemTag]
      rw [getMemTagAt_setMemTagAt_ne ps.memTags sh.isLt a.isLt ha_ne_nat tag]
      exact hbd hmp
  · dsimp only [ps']
    set a_sh := r.shadowBase + BitVec.ofNat 64 off
    set a_re := ρ r.id + BitVec.ofNat 64 off
    rw [setMem_mem, hre_perm, hsh_perm, hre_anon, hsh_anon]
    obtain ⟨hp, han, hbd⟩ := hm.mmapCells r hrmem hact off hoff
    refine ⟨hp, han, ?_⟩
    rw [hsh_read, hre_read]
    have hwf_r := hm.mmapsWf.2.1 r hrmem
    have hcnt_r : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf_r.1 hm.mmapsWf.1
    have hash_nat : a_sh.toNat = (shadowBaseOfId r.id).toNat + off := by
      dsimp only [a_sh, MmapRegion.shadowBase]
      have hprops := shadowBaseOfId_props hcnt_r
      unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    have hare_nat : a_re.toNat = (ρ r.id).toNat + off := by
      dsimp only [a_re]
      have hrb := hm.relBounds r hrmem; unfold USER_VA_LIMIT at hrb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    cases ra with
    | static base =>
      have hsh_lt : sh.toNat < USER_VA_LIMIT := by
        dsimp only [sh, ResolvedAddr.shadowEa]
        simp only [resolvedAddrValid, USER_VA_LIMIT] at hv
        unfold USER_VA_LIMIT
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hne_sh : a_sh ≠ sh := by
        intro heq; have hprops := shadowBaseOfId_props hcnt_r
        have := congrArg BitVec.toNat heq; rw [hash_nat] at this
        unfold USER_VA_LIMIT SHADOW_MMAP_BASE at *; omega
      have hne_sh_nat : a_sh.toNat ≠ sh.toNat := fun h => hne_sh (BitVec.eq_of_toNat_eq h)
      have hne_re : a_re ≠ re := by
        intro heq
        have hunm := hm.relDisjointStatic r hrmem hact off hoff
        change (ps.fs.mem.perm a_re).mapped = false at hunm
        rw [heq] at hunm
        change (ps.fs.mem.perm sh).mapped = false at hunm
        rw [hsh_mapped] at hunm; cases hunm
      simp only [hne_re, hne_sh, ↓reduceIte, PartialFastState.getMemTag]
      rw [getMemTagAt_setMemTagAt_ne ps.memTags sh.isLt a_sh.isLt hne_sh_nat tag]
      exact hbd
    | rel id sz off0 =>
      rcases hv with ⟨r0, hr0mem, rfl, rfl, hact0, hle0⟩
      have hwf0 := hm.mmapsWf.2.1 r0 hr0mem
      have hcnt0 : r0.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf0.1 hm.mmapsWf.1
      have hsh_nat : sh.toNat = (shadowBaseOfId r0.id).toNat + off0.toNat + k := by
        dsimp only [sh, ResolvedAddr.shadowEa]
        have hprops0 := shadowBaseOfId_props hcnt0
        have hoff0 := shadowBaseOfId_add_bv_toNat hcnt0
          (show off0.toNat ≤ MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
        unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *
        rw [BitVec.toNat_add, hoff0, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hre_nat : re.toNat = (ρ r0.id).toNat + off0.toNat + k := by
        dsimp only [re, ResolvedAddr.realEa]
        have hrb0 := hm.relBounds r0 hr0mem; unfold USER_VA_LIMIT at hrb0
        have hoff0 : (ρ r0.id + off0).toNat = (ρ r0.id).toNat + off0.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, hoff0, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hid_eq : r.id = r0.id
      · have hr_eq : r = r0 := hm.mmapsWf.2.2.2 r hrmem r0 hr0mem hid_eq
        subst hr_eq
        by_cases hoff_eq : off = off0.toNat + k
        · have hsh_eq : a_sh = sh := BitVec.eq_of_toNat_eq (by rw [hash_nat, hsh_nat]; omega)
          have hre_eq : a_re = re := BitVec.eq_of_toNat_eq (by rw [hare_nat, hre_nat]; omega)
          rw [hsh_eq, hre_eq]
          simp only [↓reduceIte, PartialFastState.getMemTag]
          rw [getMemTagAt_setMemTagAt_same ps.memTags sh.isLt tag]
          exact htag
        · have hne_sh : a_sh ≠ sh := fun h => hoff_eq (by have := congrArg BitVec.toNat h; rw [hash_nat, hsh_nat] at this; omega)
          have hne_sh_nat : a_sh.toNat ≠ sh.toNat := fun h => hne_sh (BitVec.eq_of_toNat_eq h)
          have hne_re : a_re ≠ re := fun h => hoff_eq (by have := congrArg BitVec.toNat h; rw [hare_nat, hre_nat] at this; omega)
          simp only [hne_re, hne_sh, ↓reduceIte, PartialFastState.getMemTag]
          rw [getMemTagAt_setMemTagAt_ne ps.memTags sh.isLt a_sh.isLt hne_sh_nat tag]
          exact hbd
      · have hne_sh : a_sh ≠ sh := by
          intro h
          have hnat := congrArg BitVec.toNat h
          rw [hash_nat, hsh_nat] at hnat
          have hdisj := PartialFastState.shadowBaseOfId_disjoint hcnt_r hcnt0
            (show off < MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
            (show off0.toNat + k < MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega) hid_eq
          omega
        have hne_sh_nat : a_sh.toNat ≠ sh.toNat := fun h => hne_sh (BitVec.eq_of_toNat_eq h)
        have hne_re : a_re ≠ re := by
          intro h
          have hnat := congrArg BitVec.toNat h
          rw [hare_nat, hre_nat] at hnat
          rcases hm.relDisjoint r hrmem r0 hr0mem hact hact0 hid_eq with hL | hR <;> omega
        simp only [hne_re, hne_sh, ↓reduceIte, PartialFastState.getMemTag]
        rw [getMemTagAt_setMemTagAt_ne ps.memTags sh.isLt a_sh.isLt hne_sh_nat tag]
        exact hbd

private theorem resolved_writeBytes_loop {ρ : Nat → BitVec 64} {ra : ResolvedAddr} {len : Nat} :
    ∀ (bs : List (BitVec 8)) (k : Nat) (ps : PartialFastState) (m : Memory),
      k + bs.length ≤ len →
      MemAgrees ρ ps m →
      GuardedStaticMapped ps →
      resolvedAddrValid ps len ra →
      ps.fs.mem.canWrite ra.shadowEa len = true →
      resolvedOverlapsGuarded ps ra len = false →
      let sh := ra.shadowEa + BitVec.ofNat 64 k
      let re := ra.realEa ρ + BitVec.ofNat 64 k
      let ps' : PartialFastState :=
        { ps with fs := ps.fs.setMem (ps.fs.mem.writeBytes sh bs),
                  memTags := setMemTagBytesLoop ps.memTags sh.toNat .conc bs.length }
      MemAgrees ρ ps' (m.writeBytes re bs) ∧
      m.KeepsFrozen (m.writeBytes re bs) ∧
      GuardedPreserved ps.guardedStatic m (m.writeBytes re bs) ∧
      GuardedStaticMapped ps'
  | [], k, ps, m, _, hm, hgm, _, _, _ => by
    dsimp only [FastMem.writeBytes, Mem.writeBytes, setMemTagBytesLoop]
    refine ⟨memAgrees_congr_cellAt hm (fun _ => by rw [setMem_mem]) rfl rfl rfl rfl,
      keepsFrozen_refl m, guardedPreserved_refl _ m,
      guardedStaticMapped_congr_perm rfl (fun _ _ h => by simpa [setMem_mem] using h) hgm⟩
  | b :: rest, k, ps, m, hkle, hm, hgm, hv, hcw, hguard => by
    simp only [List.length_cons] at hkle ⊢
    have hsh_w := (canWrite_fastMem_byte (by omega : k < len) hcw).1
    obtain ⟨hm1, hkf1, hgp1, hgm1⟩ := resolved_write8_memAgrees hm hgm hv (by omega : k < len) hsh_w hguard (shB := b) (reB := b) (tag := .conc) rfl
    set sh := ra.shadowEa + BitVec.ofNat 64 k
    set re := ra.realEa ρ + BitVec.ofNat 64 k
    set ps1 : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.write8 sh b),
                memTags := setMemTagAt ps.memTags sh.toNat .conc }
    have hsh_add1 : sh + 1#64 = ra.shadowEa + BitVec.ofNat 64 (k + 1) := by
      dsimp only [sh]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hre_add1 : re + 1#64 = ra.realEa ρ + BitVec.ofNat 64 (k + 1) := by
      dsimp only [re]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsh_toNat_succ : (ra.shadowEa + BitVec.ofNat 64 (k + 1)).toNat = sh.toNat + 1 := by
      have hsh_wrap : ra.shadowEa.toNat + len < 2 ^ 64 := by
        cases ra with
        | static a =>
          simp only [resolvedAddrValid, USER_VA_LIMIT] at hv
          dsimp only [ResolvedAddr.shadowEa]; omega
        | rel id sz off =>
          rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
          have hwf := hm.mmapsWf.2.1 r hrmem
          have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1
          have hprops := shadowBaseOfId_props hcnt
          have hoff := shadowBaseOfId_add_bv_toNat hcnt
            (show off.toNat ≤ MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
          dsimp only [ResolvedAddr.shadowEa]; rw [hoff]
          unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega
      rw [← hsh_add1]
      have hsh_lt : sh.toNat + 1 < 2 ^ 64 := by
        dsimp only [sh]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    have hcw1 : ps1.fs.mem.canWrite ra.shadowEa len = true := by
      dsimp only [ps1]; rw [setMem_mem]
      have hag0 := fastMem_agrees_toMemory ps.fs.mem
      have hag1 := FastMem.write8_agrees hag0 sh b
      rw [FastMem.canWrite_eq hag1, canWrite_congr_perm (perm_write8_eq _ sh b),
          ← FastMem.canWrite_eq hag0]
      exact hcw
    obtain ⟨hm2, hkf2, hgp2, hgm2⟩ := resolved_writeBytes_loop rest (k + 1) ps1 (m.write8 re b)
      (by omega) hm1 hgm1 hv hcw1 hguard
    dsimp only [Mem.writeBytes, setMemTagBytesLoop]
    simp only [withForcedBinTree_eq, withForcedNat_eq]
    rw [hsh_toNat_succ] at hm2 hgm2
    rw [← hsh_add1] at hm2 hgm2
    rw [← hre_add1] at hm2 hkf2 hgp2
    have hset2 : ∀ fm2 : FastMem, (ps.fs.setMem (ps.fs.mem.write8 sh b)).setMem fm2 = ps.fs.setMem fm2 := by
      intro fm2; rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl
    simp only [ps1, setMem_mem, hset2] at hm2 hgm2
    have hcell_wb : ∀ x : BitVec 64,
        (ps.fs.mem.writeBytes sh (b :: rest)).cellAt x =
        ((ps.fs.mem.write8 sh b).writeBytes (sh + 1#64) rest).cellAt x := by
      intro x
      have hag0 := fastMem_agrees_toMemory ps.fs.mem
      have hag1 := FastMem.write8_agrees hag0 sh b
      rw [FastMem.writeBytes_agrees hag0 sh (b :: rest) x,
          FastMem.writeBytes_agrees hag1 (sh + 1#64) rest x]
      rfl
    refine ⟨memAgrees_congr_cellAt hm2 (fun x => by rw [setMem_mem, setMem_mem]; exact hcell_wb x)
        rfl rfl rfl rfl,
      keepsFrozen_trans hkf1 hkf2, guardedPreserved_trans hgp1 hgp2,
      (by intro p hp; obtain ⟨hl, hm⟩ := hgm2 p hp
          refine ⟨hl, fun x hx => ?_⟩
          have h1 := hm x hx
          simp only [setMem_mem, FastMem.perm, hcell_wb x] at h1 ⊢; exact h1)⟩

/-- Concrete `writeBytes` + `clearMemTagRange` at `ra` preserves `MemAgrees`, `KeepsFrozen`,
`GuardedPreserved`, and `GuardedStaticMapped`. -/
theorem resolved_writeBytes_memAgrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {ra : ResolvedAddr} (bs : List (BitVec 8))
    (hv : resolvedAddrValid ps bs.length ra)
    (hcw : ps.fs.mem.canWrite ra.shadowEa bs.length = true)
    (hguard : resolvedOverlapsGuarded ps ra bs.length = false) :
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.writeBytes ra.shadowEa bs),
                memTags := clearMemTagRange ps.memTags ra.shadowEa.toNat bs.length }
    MemAgrees ρ ps' (m.writeBytes (ra.realEa ρ) bs) ∧
    m.KeepsFrozen (m.writeBytes (ra.realEa ρ) bs) ∧
    GuardedPreserved ps.guardedStatic m (m.writeBytes (ra.realEa ρ) bs) ∧
    GuardedStaticMapped ps' := by
  have hwrap : ra.shadowEa.toNat + bs.length ≤ 2 ^ 64 := by
    cases ra with
    | static a =>
      simp only [resolvedAddrValid, USER_VA_LIMIT] at hv
      dsimp only [ResolvedAddr.shadowEa]; omega
    | rel id sz off =>
      rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
      have hwf := hm.mmapsWf.2.1 r hrmem
      have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1
      have hprops := shadowBaseOfId_props hcnt
      have hoff := shadowBaseOfId_add_bv_toNat hcnt
        (show off.toNat ≤ MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
      dsimp only [ResolvedAddr.shadowEa]; rw [hoff]
      unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega
  obtain ⟨hm1, hkf1, hgp1, hgm1⟩ := resolved_writeBytes_loop bs 0 ps m (by omega) hm hgm hv hcw hguard
  simp only [bv64_add_ofNat_zero] at hm1 hkf1 hgp1 hgm1
  have htag_eq : ∀ a : BitVec 64,
      getMemTagAt (clearMemTagRange ps.memTags ra.shadowEa.toNat bs.length) a.toNat =
      getMemTagAt (setMemTagBytesLoop ps.memTags ra.shadowEa.toNat .conc bs.length) a.toNat := by
    intro a
    rw [getMemTagAt_clearMemTagRange ps.memTags hwrap a.isLt,
        getMemTagAt_setMemTagBytesLoop .conc bs.length ps.memTags ra.shadowEa.toNat hwrap a.toNat a.isLt]
  refine ⟨?_, hkf1, hgp1, hgm1⟩
  refine
    { mmapsWf := hm1.mmapsWf, relBounds := hm1.relBounds, relDisjoint := hm1.relDisjoint,
      relDisjointStatic := hm1.relDisjointStatic, staticGapBounds := hm1.staticGapBounds,
      staticGapUnmapped := hm1.staticGapUnmapped, shadowFresh := hm1.shadowFresh,
      shadowPerm := hm1.shadowPerm, userVa := hm1.userVa, noLazyFree := hm1.noLazyFree,
      shadowNoLazyFree := hm1.shadowNoLazyFree,
      staticCells := fun a ha hnot => by
        obtain ⟨hp, han, hb⟩ := hm1.staticCells a ha hnot
        refine ⟨hp, han, fun hmp => ?_⟩
        dsimp only [PartialFastState.getMemTag] at hb ⊢
        rw [htag_eq a]; exact hb hmp
      mmapCells := fun r hrmem hact off hoff => by
        obtain ⟨hp, han, hb⟩ := hm1.mmapCells r hrmem hact off hoff
        refine ⟨hp, han, ?_⟩
        dsimp only [PartialFastState.getMemTag] at hb ⊢
        rw [htag_eq]; exact hb }

private def writeBytesLoopFm (base : BitVec 64) (val : BitVec 64) (fm : FastMem) (k : Nat) :
    Nat → FastMem
  | 0 => fm
  | r + 1 =>
    writeBytesLoopFm base val (fm.write8 (base + BitVec.ofNat 64 k) (val.extractLsb' (8 * k) 8))
      (k + 1) r

private def writeBytesLoopM (base : BitVec 64) (val : BitVec 64) (m : Memory) (k : Nat) :
    Nat → Memory
  | 0 => m
  | r + 1 =>
    writeBytesLoopM base val (m.write8 (base + BitVec.ofNat 64 k) (val.extractLsb' (8 * k) 8))
      (k + 1) r

private theorem resolved_writeSized_loop {ρ : Nat → BitVec 64} {ra : ResolvedAddr} {sz : MemWidth}
    {shVal reVal : BitVec 64} {bs : ByteTag8}
    (hbs_base : ∀ j < sz.bytes, ∀ lenM : Nat,
      lenM = lenM → True)
    : ∀ (rem k : Nat) (ps0 : PartialFastState) (m0 : Memory),
      k + rem = sz.bytes →
      MemAgrees ρ ps0 m0 →
      GuardedStaticMapped ps0 →
      resolvedAddrValid ps0 sz.bytes ra →
      ps0.fs.mem.canWrite ra.shadowEa sz.bytes = true →
      resolvedOverlapsGuarded ps0 ra sz.bytes = false →
      (∀ j < sz.bytes, ByteTag.Agrees ρ ps0.mmaps.length
        (shVal.extractLsb' (8 * j) 8) (reVal.extractLsb' (8 * j) 8) (bs.get j)) →
      let psF : PartialFastState :=
        { ps0 with fs := ps0.fs.setMem (writeBytesLoopFm ra.shadowEa shVal ps0.fs.mem k rem),
                   memTags := writeMemByteTag8Loop ps0.memTags ra.shadowEa bs k rem }
      MemAgrees ρ psF (writeBytesLoopM (ra.realEa ρ) reVal m0 k rem) ∧
      m0.KeepsFrozen (writeBytesLoopM (ra.realEa ρ) reVal m0 k rem) ∧
      GuardedPreserved ps0.guardedStatic m0 (writeBytesLoopM (ra.realEa ρ) reVal m0 k rem) ∧
      GuardedStaticMapped psF
  | 0, k, ps0, m0, _, hm0, hgm0, _, _, _, _ => by
    dsimp only [writeBytesLoopFm, writeBytesLoopM, writeMemByteTag8Loop]
    refine ⟨memAgrees_congr_cellAt hm0 (fun _ => by rw [setMem_mem]) rfl rfl rfl rfl,
      keepsFrozen_refl m0, guardedPreserved_refl _ m0,
      guardedStaticMapped_congr_perm rfl (fun _ _ h => by simp only [setMem_mem]; exact h) hgm0⟩
  | r + 1, k, ps0, m0, hsum, hm0, hgm0, hv0, hcw0, hguard0, hbs0 => by
    have hwk := (canWrite_fastMem_byte (by omega : k < sz.bytes) hcw0).1
    obtain ⟨hm1, hkf1, hgp1, hgm1⟩ := resolved_write8_memAgrees hm0 hgm0 hv0
      (by omega : k < sz.bytes) hwk hguard0 (hbs0 k (by omega))
    set ps1 : PartialFastState :=
      { ps0 with fs := ps0.fs.setMem (ps0.fs.mem.write8 (ra.shadowEa + BitVec.ofNat 64 k) (shVal.extractLsb' (8 * k) 8)),
                 memTags := setMemTagAt ps0.memTags (ra.shadowEa + BitVec.ofNat 64 k).toNat (bs.get k) }
    have hcw1 : ps1.fs.mem.canWrite ra.shadowEa sz.bytes = true := by
      dsimp only [ps1]; rw [setMem_mem]
      have hag0 := fastMem_agrees_toMemory ps0.fs.mem
      have hag1 := FastMem.write8_agrees hag0 (ra.shadowEa + BitVec.ofNat 64 k) (shVal.extractLsb' (8 * k) 8)
      rw [FastMem.canWrite_eq hag1, canWrite_congr_perm (perm_write8_eq _ _ _), ← FastMem.canWrite_eq hag0]
      exact hcw0
    obtain ⟨hm2, hkf2, hgp2, hgm2⟩ := resolved_writeSized_loop hbs_base r (k + 1) ps1 _
      (by omega) hm1 hgm1 hv0 hcw1 hguard0 hbs0
    dsimp only [writeBytesLoopFm, writeBytesLoopM, writeMemByteTag8Loop]
    simp only [withForcedBinTree_eq]
    have hset2 : ∀ fm2 : FastMem, (ps0.fs.setMem (ps0.fs.mem.write8 (ra.shadowEa + BitVec.ofNat 64 k)
        (shVal.extractLsb' (8 * k) 8))).setMem fm2 = ps0.fs.setMem fm2 := by
      intro fm2; rcases ps0.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl
    simp only [ps1, setMem_mem, hset2] at hm2 hgm2
    exact ⟨hm2, keepsFrozen_trans hkf1 hkf2, guardedPreserved_trans hgp1 hgp2, hgm2⟩

/-- Sized GP store (`writeSized` + `writeMemByteTag8`) at `ra` preserves `MemAgrees`, `KeepsFrozen`,
`GuardedPreserved`, and `GuardedStaticMapped`. -/
theorem resolved_writeSized_memAgrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {ra : ResolvedAddr} (sz : MemWidth)
    (hv : resolvedAddrValid ps sz.bytes ra)
    (hcw : ps.fs.mem.canWrite ra.shadowEa sz.bytes = true)
    (hguard : resolvedOverlapsGuarded ps ra sz.bytes = false)
    {shVal reVal : BitVec 64} {bs : ByteTag8}
    (hbs : ∀ j < sz.bytes, ByteTag.Agrees ρ ps.mmaps.length
      (shVal.extractLsb' (8 * j) 8) (reVal.extractLsb' (8 * j) 8) (bs.get j)) :
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.writeSized sz ra.shadowEa shVal),
                memTags := writeMemByteTag8 ps.memTags ra.shadowEa sz.bytes bs }
    MemAgrees ρ ps' (m.writeSized sz (ra.realEa ρ) reVal) ∧
    m.KeepsFrozen (m.writeSized sz (ra.realEa ρ) reVal) ∧
    GuardedPreserved ps.guardedStatic m (m.writeSized sz (ra.realEa ρ) reVal) ∧
    GuardedStaticMapped ps' := by
  have hwrap : ra.shadowEa.toNat + sz.bytes ≤ 2 ^ 64 := by
    cases ra with
    | static a =>
      simp only [resolvedAddrValid, USER_VA_LIMIT] at hv
      dsimp only [ResolvedAddr.shadowEa]; omega
    | rel id sz' off =>
      rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
      have hwf := hm.mmapsWf.2.1 r hrmem
      have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 hm.mmapsWf.1
      have hprops := shadowBaseOfId_props hcnt
      have hoff := shadowBaseOfId_add_bv_toNat hcnt
        (show off.toNat ≤ MAX_MMAP_SIZE by unfold MAX_MMAP_SIZE at *; omega)
      dsimp only [ResolvedAddr.shadowEa]; rw [hoff]
      unfold MAX_MMAP_SIZE SHADOW_MMAP_STRIDE at *; omega
  obtain ⟨hmL, hkfL, hgpL, hgmL⟩ := resolved_writeSized_loop (fun _ _ _ _ => trivial)
    sz.bytes 0 ps m (by omega) hm hgm hv hcw hguard hbs
  have htag_eq : ∀ a : BitVec 64,
      getMemTagAt (writeMemByteTag8 ps.memTags ra.shadowEa sz.bytes bs) a.toNat =
      getMemTagAt (writeMemByteTag8Loop ps.memTags ra.shadowEa bs 0 sz.bytes) a.toNat := by
    intro a
    have hsz8 : sz.bytes ≤ 8 := by cases sz <;> decide
    rw [getMemTagAt_writeMemByteTag8 ps.memTags ra.shadowEa hsz8 hwrap bs a,
        getMemTagAt_writeMemByteTag8Loop ra.shadowEa bs sz.bytes 0 ps.memTags (by omega) (by omega) a]
    simp only [Nat.add_zero]
  have hmem_eq : m.writeSized sz (ra.realEa ρ) reVal =
      writeBytesLoopM (ra.realEa ρ) reVal m 0 sz.bytes := by
    have htr8 : reVal.truncate 8 = reVal.extractLsb' 0 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and, Nat.zero_add]
    have htr_sub : ∀ (n : Nat) (k : Nat), k + 8 ≤ n → (reVal.truncate n).extractLsb' k 8 = reVal.extractLsb' k 8 := by
      intro n k hkn; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      have hlt : k + i < n := by omega
      simp only [hlt, decide_true, Bool.true_and]
    cases sz with
    | B8 =>
      dsimp only [MemWidth.bytes, writeBytesLoopM]
      simp only [Mem.writeSized, htr8, bv64_add_ofNat_zero]
    | H16 =>
      dsimp only [MemWidth.bytes, writeBytesLoopM]
      simp only [Mem.writeSized, Mem.write16, htr_sub 16 0 (by omega), htr_sub 16 8 (by omega),
        bv64_add_ofNat_zero]
    | W32 =>
      dsimp only [MemWidth.bytes, writeBytesLoopM]
      simp only [Mem.writeSized, Mem.write32, htr_sub 32 0 (by omega), htr_sub 32 8 (by omega),
        htr_sub 32 16 (by omega), htr_sub 32 24 (by omega), bv64_add_ofNat_zero]
    | X64 =>
      dsimp only [MemWidth.bytes, writeBytesLoopM]
      simp only [Mem.writeSized, Mem.write64, bv64_add_ofNat_zero]
  have hfm_sh_eq : ∀ a : BitVec 64,
      (ps.fs.mem.writeSized sz ra.shadowEa shVal).cellAt a =
      (writeBytesLoopFm ra.shadowEa shVal ps.fs.mem 0 sz.bytes).cellAt a := by
    intro a
    have hag0 := fastMem_agrees_toMemory ps.fs.mem
    rw [FastMem.writeSized_agrees hag0 sz ra.shadowEa shVal a]
    have htr8 : shVal.truncate 8 = shVal.extractLsb' 0 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and, Nat.zero_add]
    have htr_sub : ∀ (n : Nat) (k : Nat), k + 8 ≤ n → (shVal.truncate n).extractLsb' k 8 = shVal.extractLsb' k 8 := by
      intro n k hkn; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      have hlt : k + i < n := by omega
      simp only [hlt, decide_true, Bool.true_and]
    cases sz with
    | B8 =>
      dsimp only [MemWidth.bytes, writeBytesLoopFm]
      rw [FastMem.write8_agrees hag0 _ _ a]
      simp only [Mem.writeSized, htr8, bv64_add_ofNat_zero]
    | H16 =>
      dsimp only [MemWidth.bytes, writeBytesLoopFm]
      have h1 := FastMem.write8_agrees hag0 (ra.shadowEa + BitVec.ofNat 64 0) (shVal.extractLsb' 0 8)
      have h2 := FastMem.write8_agrees h1 (ra.shadowEa + BitVec.ofNat 64 1) (shVal.extractLsb' 8 8)
      rw [h2 a]
      simp only [Mem.writeSized, Mem.write16, htr_sub 16 0 (by omega), htr_sub 16 8 (by omega),
        bv64_add_ofNat_zero]
    | W32 =>
      dsimp only [MemWidth.bytes, writeBytesLoopFm]
      have h1 := FastMem.write8_agrees hag0 (ra.shadowEa + BitVec.ofNat 64 0) (shVal.extractLsb' 0 8)
      have h2 := FastMem.write8_agrees h1 (ra.shadowEa + BitVec.ofNat 64 1) (shVal.extractLsb' 8 8)
      have h3 := FastMem.write8_agrees h2 (ra.shadowEa + BitVec.ofNat 64 2) (shVal.extractLsb' 16 8)
      have h4 := FastMem.write8_agrees h3 (ra.shadowEa + BitVec.ofNat 64 3) (shVal.extractLsb' 24 8)
      rw [h4 a]
      simp only [Mem.writeSized, Mem.write32, htr_sub 32 0 (by omega), htr_sub 32 8 (by omega),
        htr_sub 32 16 (by omega), htr_sub 32 24 (by omega), bv64_add_ofNat_zero]
    | X64 =>
      dsimp only [MemWidth.bytes, writeBytesLoopFm]
      have h1 := FastMem.write8_agrees hag0 (ra.shadowEa + BitVec.ofNat 64 0) (shVal.extractLsb' 0 8)
      have h2 := FastMem.write8_agrees h1 (ra.shadowEa + BitVec.ofNat 64 1) (shVal.extractLsb' 8 8)
      have h3 := FastMem.write8_agrees h2 (ra.shadowEa + BitVec.ofNat 64 2) (shVal.extractLsb' 16 8)
      have h4 := FastMem.write8_agrees h3 (ra.shadowEa + BitVec.ofNat 64 3) (shVal.extractLsb' 24 8)
      have h5 := FastMem.write8_agrees h4 (ra.shadowEa + BitVec.ofNat 64 4) (shVal.extractLsb' 32 8)
      have h6 := FastMem.write8_agrees h5 (ra.shadowEa + BitVec.ofNat 64 5) (shVal.extractLsb' 40 8)
      have h7 := FastMem.write8_agrees h6 (ra.shadowEa + BitVec.ofNat 64 6) (shVal.extractLsb' 48 8)
      have h8 := FastMem.write8_agrees h7 (ra.shadowEa + BitVec.ofNat 64 7) (shVal.extractLsb' 56 8)
      rw [h8 a]
      simp only [Mem.writeSized, Mem.write64, bv64_add_ofNat_zero]
  rw [hmem_eq]
  set psMid : PartialFastState :=
    { ps with fs := ps.fs.setMem (ps.fs.mem.writeSized sz ra.shadowEa shVal),
              memTags := writeMemByteTag8Loop ps.memTags ra.shadowEa bs 0 sz.bytes }
  have hm_c : MemAgrees ρ psMid (writeBytesLoopM (ra.realEa ρ) reVal m 0 sz.bytes) :=
    memAgrees_congr_cellAt hmL
      (fun a => by dsimp only [psMid]; rw [setMem_mem, setMem_mem]; exact hfm_sh_eq a) rfl rfl rfl rfl
  refine ⟨?_, hkfL, hgpL, ?_⟩
  · exact
      { mmapsWf := hm_c.mmapsWf, relBounds := hm_c.relBounds, relDisjoint := hm_c.relDisjoint,
        relDisjointStatic := hm_c.relDisjointStatic, staticGapBounds := hm_c.staticGapBounds,
        staticGapUnmapped := hm_c.staticGapUnmapped, shadowFresh := hm_c.shadowFresh,
        shadowPerm := hm_c.shadowPerm, userVa := hm_c.userVa, noLazyFree := hm_c.noLazyFree,
        shadowNoLazyFree := hm_c.shadowNoLazyFree,
        staticCells := fun a ha hnot => by
          obtain ⟨hp, han, hb⟩ := hm_c.staticCells a ha hnot
          refine ⟨hp, han, fun hmp => ?_⟩
          dsimp only [PartialFastState.getMemTag] at hb ⊢
          rw [htag_eq a]; exact hb hmp
        mmapCells := fun r hrmem hact off hoff => by
          obtain ⟨hp, han, hb⟩ := hm_c.mmapCells r hrmem hact off hoff
          refine ⟨hp, han, ?_⟩
          dsimp only [PartialFastState.getMemTag] at hb ⊢
          rw [htag_eq]; exact hb }
  · intro p hp; obtain ⟨hl, hm⟩ := hgmL p hp
    refine ⟨hl, fun a ha => ?_⟩
    have h1 := hm a ha
    simp only [setMem_mem, FastMem.perm, hfm_sh_eq a] at h1 ⊢; exact h1

/-- Sized SIMD store (`writeSimdSized` + `writeMemVRegTag`) at `ra` preserves `MemAgrees`,
`KeepsFrozen`, `GuardedPreserved`, and `GuardedStaticMapped`. -/
theorem resolved_writeSimdSized_memAgrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {ra : ResolvedAddr} (sz : SimdMemSize)
    (hv : resolvedAddrValid ps sz.bytes ra)
    (hcw : ps.fs.mem.canWrite ra.shadowEa sz.bytes = true)
    (hguard : resolvedOverlapsGuarded ps ra sz.bytes = false)
    {shVal reVal : BitVec 128} {vt : VRegTag}
    (hvt : VRegTag.Agrees ρ ps.mmaps.length shVal reVal vt) :
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.writeSimdSized sz ra.shadowEa shVal),
                memTags := writeMemVRegTag ps.memTags ra.shadowEa sz.bytes vt }
    MemAgrees ρ ps' (m.writeSimdSized sz (ra.realEa ρ) reVal) ∧
    m.KeepsFrozen (m.writeSimdSized sz (ra.realEa ρ) reVal) ∧
    GuardedPreserved ps.guardedStatic m (m.writeSimdSized sz (ra.realEa ρ) reVal) ∧
    GuardedStaticMapped ps' := by
  have hlo8 : ∀ j < 8, ByteTag.Agrees ρ ps.mmaps.length
      ((shVal.truncate 64).extractLsb' (8 * j) 8)
      ((reVal.truncate 64).extractLsb' (8 * j) 8) (vt.lo8.get j) := by
    intro j hj
    have hex : ∀ v : BitVec 128, (v.truncate 64).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8 := by
      intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      have h1 : 8 * j + i < 64 := by omega
      simp only [h1, decide_true, Bool.true_and]
    rw [hex shVal, hex reVal]
    have hbt := vregTag_byteTag_agrees hvt j (by omega)
    have hlo_eq : vt.lo8.get j = vt.byteTag j := by
      cases vt with
      | conc | unknown | hiUnknown =>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      | bytes lo hi => simp only [VRegTag.lo8, VRegTag.byteTag, hj, ↓reduceIte]
    rwa [hlo_eq]
  have hhi8 : ∀ j < 8, ByteTag.Agrees ρ ps.mmaps.length
      ((shVal.extractLsb' 64 64).extractLsb' (8 * j) 8)
      ((reVal.extractLsb' 64 64).extractLsb' (8 * j) 8) (vt.hi8.get j) := by
    intro j hj
    have hex : ∀ v : BitVec 128, (v.extractLsb' 64 64).extractLsb' (8 * j) 8 = v.extractLsb' (8 * (j + 8)) 8 := by
      intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      have h1 : 8 * j + i < 64 := by omega
      simp only [h1, decide_true, Bool.true_and]
      congr 1; omega
    rw [hex shVal, hex reVal]
    have hbt := vregTag_byteTag_agrees hvt (j + 8) (by omega)
    have hhi_eq : vt.hi8.get j = vt.byteTag (j + 8) := by
      cases vt with
      | conc | unknown | hiUnknown =>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      | bytes lo hi =>
        unfold VRegTag.hi8 VRegTag.byteTag
        have hge : ¬ (j + 8 < 8) := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel]
        rfl
    rwa [hhi_eq]
  have htr : ∀ {k : Nat} (hk : k ≤ 64) (v : BitVec 128), v.truncate k = (v.truncate 64).truncate k := by
    intro k hk v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have h1 : i < 64 := by omega
    simp only [h1, decide_true, Bool.true_and]
  cases sz with
  | B8 =>
    have h1 := resolved_writeSized_memAgrees hm hgm .B8 hv hcw hguard
      (shVal := shVal.truncate 64) (reVal := reVal.truncate 64) (bs := vt.lo8)
      (fun j hj => hlo8 j (by simp only [MemWidth.bytes] at hj; omega))
    simpa only [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeMemVRegTag, SimdMemSize.bytes, MemWidth.bytes,
      ite_true_of (by omega : 1 ≤ 8), htr (by omega : 8 ≤ 64)] using h1
  | H16 =>
    have h1 := resolved_writeSized_memAgrees hm hgm .H16 hv hcw hguard
      (shVal := shVal.truncate 64) (reVal := reVal.truncate 64) (bs := vt.lo8)
      (fun j hj => hlo8 j (by simp only [MemWidth.bytes] at hj; omega))
    simpa only [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeMemVRegTag, SimdMemSize.bytes, MemWidth.bytes,
      ite_true_of (by omega : 2 ≤ 8), htr (by omega : 16 ≤ 64)] using h1
  | S32 =>
    have h1 := resolved_writeSized_memAgrees hm hgm .W32 hv hcw hguard
      (shVal := shVal.truncate 64) (reVal := reVal.truncate 64) (bs := vt.lo8)
      (fun j hj => hlo8 j (by simp only [MemWidth.bytes] at hj; omega))
    simpa only [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeMemVRegTag, SimdMemSize.bytes, MemWidth.bytes,
      ite_true_of (by omega : 4 ≤ 8), htr (by omega : 32 ≤ 64)] using h1
  | D64 =>
    have h1 := resolved_writeSized_memAgrees hm hgm .X64 hv hcw hguard
      (shVal := shVal.truncate 64) (reVal := reVal.truncate 64) (bs := vt.lo8)
      (fun j hj => hlo8 j (by simp only [MemWidth.bytes] at hj; omega))
    simpa only [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeMemVRegTag, SimdMemSize.bytes, MemWidth.bytes,
      ite_true_of (by omega : 8 ≤ 8)] using h1
  | Q128 =>
    have hcw_split : ps.fs.mem.canWrite ra.shadowEa 8 = true ∧
        ps.fs.mem.canWrite (ra.shadowEa + 8#64) 8 = true := by
      have hag0 := fastMem_agrees_toMemory ps.fs.mem
      rw [FastMem.canWrite_eq hag0] at hcw ⊢
      rw [FastMem.canWrite_eq hag0]
      exact canWrite_split (n1 := 8) (n2 := 8) hcw
    have hv_lo : resolvedAddrValid ps 8 ra := by
      cases ra with
      | static _ => simp only [resolvedAddrValid, SimdMemSize.bytes] at hv ⊢; omega
      | rel _ _ _ =>
        rcases hv with ⟨r, hr1, hr2, hr3, hr4, hr5⟩
        exact ⟨r, hr1, hr2, hr3, hr4, by simp [SimdMemSize.bytes] at hr5; omega⟩
    have hguard_lo : resolvedOverlapsGuarded ps ra 8 = false := by
      cases ra with
      | static a =>
        unfold resolvedOverlapsGuarded at hguard ⊢
        cases hgs : ps.guardedStatic with
        | nil => rfl
        | cons hd tl =>
          rw [hgs] at hguard
          unfold overlapsGuarded at hguard ⊢
          rw [List.any_eq_false] at hguard ⊢
          intro p hp; have h1 := hguard p hp
          simp only [decide_eq_true_eq, SimdMemSize.bytes] at h1 ⊢; omega
      | rel _ _ _ => rfl
    obtain ⟨hm1, hkf1, hgp1, hgm1⟩ := resolved_writeSized_memAgrees hm hgm .X64 hv_lo hcw_split.1 hguard_lo
      (shVal := shVal.truncate 64) (reVal := reVal.truncate 64) (bs := vt.lo8) (fun j hj => hlo8 j hj)
    set ps1 : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.writeSized .X64 ra.shadowEa (shVal.truncate 64)),
                memTags := writeMemByteTag8 ps.memTags ra.shadowEa 8 vt.lo8 }
    let raHi : ResolvedAddr :=
      match ra with
      | .static a => .static (a + 8#64)
      | .rel id sz off => .rel id sz (off + 8#64)
    have hraHi_sh : raHi.shadowEa = ra.shadowEa + 8#64 := by
      cases ra with
      | static _ => rfl
      | rel _ _ _ => dsimp only [raHi, ResolvedAddr.shadowEa]; rw [BitVec.add_assoc]
    have hraHi_re : raHi.realEa ρ = ra.realEa ρ + 8#64 := by
      cases ra with
      | static _ => rfl
      | rel _ _ _ => dsimp only [raHi, ResolvedAddr.realEa]; rw [BitVec.add_assoc]
    have hv_hi : resolvedAddrValid ps1 8 raHi := by
      cases ra with
      | static a =>
        simp only [resolvedAddrValid, SimdMemSize.bytes] at hv ⊢
        dsimp only [raHi, resolvedAddrValid]
        unfold USER_VA_LIMIT at hv ⊢
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      | rel id sz off =>
        rcases hv with ⟨r, hr1, rfl, rfl, hr4, hr5⟩
        have hwf := hm.mmapsWf.2.1 r hr1
        unfold MAX_MMAP_SIZE at hwf; simp only [SimdMemSize.bytes] at hr5
        refine ⟨r, hr1, rfl, rfl, hr4, ?_⟩
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
    have hcw_hi : ps1.fs.mem.canWrite raHi.shadowEa 8 = true := by
      rw [hraHi_sh]; dsimp only [ps1]; rw [setMem_mem]
      have hag0 := fastMem_agrees_toMemory ps.fs.mem
      have hag1 := FastMem.writeSized_agrees hag0 .X64 ra.shadowEa (shVal.truncate 64)
      rw [FastMem.canWrite_eq hag1, canWrite_congr_perm (perm_writeSized_eq _ _ _ _),
          ← FastMem.canWrite_eq hag0]
      exact hcw_split.2
    have hguard_hi : resolvedOverlapsGuarded ps1 raHi 8 = false := by
      cases ra with
      | static a =>
        unfold resolvedOverlapsGuarded at hguard ⊢
        dsimp only [ps1, raHi]
        cases hgs : ps.guardedStatic with
        | nil => rfl
        | cons hd tl =>
          rw [hgs] at hguard
          unfold overlapsGuarded at hguard ⊢
          rw [List.any_eq_false] at hguard ⊢
          intro p hp; have h1 := hguard p hp
          simp only [decide_eq_true_eq, SimdMemSize.bytes] at h1 ⊢
          simp only [resolvedAddrValid, SimdMemSize.bytes, USER_VA_LIMIT] at hv
          have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
          rw [ha8]; omega
      | rel _ _ _ => rfl
    obtain ⟨hm2, hkf2, hgp2, hgm2⟩ := resolved_writeSized_memAgrees hm1 hgm1 .X64 hv_hi hcw_hi hguard_hi
      (shVal := shVal.extractLsb' 64 64) (reVal := reVal.extractLsb' 64 64) (bs := vt.hi8) (fun j hj => hhi8 j hj)
    rw [hraHi_sh] at hm2 hgm2
    rw [hraHi_re] at hm2 hkf2 hgp2
    have hset2 : ∀ fm2 : FastMem, (ps.fs.setMem (ps.fs.mem.writeSized .X64 ra.shadowEa (shVal.truncate 64))).setMem fm2 =
        ps.fs.setMem fm2 := by
      intro fm2; rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl
    have hmt_eq : writeMemVRegTag ps.memTags ra.shadowEa SimdMemSize.Q128.bytes vt =
        writeMemByteTag8 (writeMemByteTag8 ps.memTags ra.shadowEa 8 vt.lo8) (ra.shadowEa + 8#64) 8 vt.hi8 := rfl
    have hfm_eq : ps.fs.mem.writeSimdSized .Q128 ra.shadowEa shVal =
        (ps.fs.mem.writeSized .X64 ra.shadowEa (shVal.truncate 64)).writeSized .X64
          (ra.shadowEa + 8#64) (shVal.extractLsb' 64 64) := rfl
    have hm_eq : m.writeSimdSized .Q128 (ra.realEa ρ) reVal =
        (m.writeSized .X64 (ra.realEa ρ) (reVal.truncate 64)).writeSized .X64
          (ra.realEa ρ + 8#64) (reVal.extractLsb' 64 64) := rfl
    rw [hmt_eq, hfm_eq, hm_eq]
    simpa only [ps1, setMem_mem, hset2, MemWidth.bytes] using
      (⟨hm2, keepsFrozen_trans hkf1 hkf2, guardedPreserved_trans hgp1 hgp2, hgm2⟩ : _ ∧ _ ∧ _ ∧ _)

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem

