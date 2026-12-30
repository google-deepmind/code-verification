/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Effects.SubroutineCt
public import ProofLib.Arm64.Effects.SubroutineCtDeclass
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Arm64.Core.Model

/-!
# Oracle-Coupled `EnvModel.linuxAlloc` & `EnvModel.linuxAllocRand` Constant-Time Bridge (`ProofLib.Effects.SubroutineCtAlloc`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: Bridges `ProofLib.Effects` (`ReachesEff`), direct history-indexed separation logic
  (`ReachesEffHistInv`), and oracle-coupled Linux VM syscalls (`SYS_mmap`, moving `SYS_mremap`,
  `SYS_munmap` under `EnvModel.linuxAlloc`, plus strictly demonic `SYS_getrandom` under
  `EnvModel.linuxAllocRand`) into `Specs.Dsl.Ct` (`subroutine_ct_with`, `ComputesCT`,
  `ComputesCTDeclass`) across all three `LeakageModel`s (`.armFeatDit`, `.armFeatDitPlusFmov`,
  `.classicCt`):
  1. **Public VM metadata & query determinism (`AllocVmPub`)**: tracks the exact 7 fields read by
     `AllocQuery.ofState` (`perm`, `isAnon`, `physMemAvail`, `rlimits`, `totalVm`, `dataVm`,
     `isStackByte`), proves every non-`SVC #0` instruction preserves `AllocVmPub`, and projects
     `AllocQuery.ofState tr s` purely from `AllocVmPub` and the `model.stepEffects`-accumulated
     CT history `ct`.
  2. **Public allocator oracle resolution**: resolves valid `AllocOracle` outcomes for non-fixed
     anonymous `SYS_mmap` (`PROT_RW` / `PROT_NONE`) and moving `SYS_mremap` (`MREMAP_MAYMOVE`,
     both move-success and `-ENOMEM` / `EFAULT_RET` refusals), plus deterministic `SYS_munmap`
     under `EnvModel.linuxAlloc` and strictly demonic `SYS_getrandom` under
     `EnvModel.linuxAllocRand`.
  3. **Explicit VM-metadata-coupled framing invariant (`AllocVmFrameInv`) & `GroundHeap` range
     framing**: couples `AllocVmPub`, `ctTrace? tr = some ct` (under `model.stepEffects`),
     `KeepsFrozen`, `UserVaMappedMem`, `SigStateInvState`, `tpidrEl0`, `exclFails`, `dit`, and
     disjoint caller frame `h_fr`.
  4. **Composable `AllocCtExec` / `AllocCtExecRand` & direct `ReachesEffHistInv` adequacy**: lifts
     existing `ProofLib.Effects.ReachesEff` blocks, direct `ReachesEffHistInv` proofs, and
     allocator/random syscalls into `ModelStepReaches model EnvModel.linuxAlloc oracle` and
     `ModelStepReaches model EnvModel.linuxAllocRand oracle`, `subroutine_ct_with`, `ComputesCT`,
     and `ComputesCTDeclass`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep AtomSep.DslBridge Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Public VM Metadata (`AllocVmPub`), Preservation, & Query Determinism -/

/-- The 7 public virtual-memory metadata fields read by `AllocQuery.ofState` across compared runs
    of allocating Linux subroutines (never memory byte contents or `isLazyFree`). -/
structure AllocVmPub where
  perm         : BitVec 64 → Option Perm
  isAnon       : BitVec 64 → Bool
  physMemAvail : Nat
  rlimits      : ResourceLimits
  totalVm      : Nat
  dataVm       : Nat
  isStackByte  : BitVec 64 → Bool

/-- Extract `AllocVmPub` from a `(Memory, LinuxOsState)` pair. -/
@[expose] def AllocVmPub.ofMemOs (m : Memory) (os : LinuxOsState) : AllocVmPub where
  perm         := fun a => m.perm a
  isAnon       := fun a => m.isAnon a
  physMemAvail := os.physMemAvail
  rlimits      := os.rlimits
  totalVm      := os.totalVm
  dataVm       := os.dataVm
  isStackByte  := os.isStackByte

/-- Extract `AllocVmPub` from a Linux machine state. -/
@[expose] def AllocVmPub.ofState (s : State) : AllocVmPub :=
  AllocVmPub.ofMemOs s.mem s.os

/-- Project `LinuxVmPub` (the public entry state of `EnvModel.linuxAlloc`) onto `AllocVmPub`. -/
@[expose] def AllocVmPub.ofLinuxVmPub (v : LinuxVmPub) : AllocVmPub where
  perm         := v.perm
  isAnon       := v.isAnon
  physMemAvail := v.physMemAvail
  rlimits      := v.rlimits
  totalVm      := v.totalVm
  dataVm       := v.dataVm
  isStackByte  := v.isStackByte

theorem AllocVmPub.ofState_eq_ofLinuxVmPub (s : State) :
    AllocVmPub.ofState s = AllocVmPub.ofLinuxVmPub (LinuxVmPub.ofState s) := rfl

/-- Canonical zero-byte `Memory` carrying exact `perm` and `isAnon` metadata from `vm`. -/
@[expose] def AllocVmPub.toMem (vm : AllocVmPub) : Memory :=
  ⟨fun a =>
    Option.casesOn (vm.perm a) none fun p =>
      some (some (p, { lazyFree := false, anon := vm.isAnon a }), 0#8)⟩

/-- Canonical `LinuxOsState` carrying exact `physMemAvail`, `rlimits`, `totalVm`, `dataVm`, and
    `isStackByte` metadata from `vm`. -/
@[expose] def AllocVmPub.toOs (vm : AllocVmPub) : LinuxOsState :=
  { (default : LinuxOsState) with
    physMemAvail := vm.physMemAvail
    rlimits      := vm.rlimits
    totalVm      := vm.totalVm
    dataVm       := vm.dataVm
    isStackByte  := vm.isStackByte }

/-- Build an `AllocQuery` purely from public CT history `hist`, public VM metadata `vm`, and
    public syscall arguments `nr, a0..a5` (matching `AllocQuery.ofState` argument masking). -/
@[expose] def AllocVmPub.mkQuery (hist : List Effect) (vm : AllocVmPub)
    (nr a0 a1 a2 a3 a4 a5 : BitVec 64) : AllocQuery where
  hist         := hist
  perm         := vm.perm
  isAnon       := vm.isAnon
  physMemAvail := vm.physMemAvail
  rlimits      := vm.rlimits
  totalVm      := vm.totalVm
  dataVm       := vm.dataVm
  isStackByte  := vm.isStackByte
  nr           := nr
  a0           := a0
  a1           := a1
  a2           := a2
  a3           := a3
  a4           :=
    if (nr == SYS_MMAP && (a3 &&& 0x20#64) == 0#64) ||
       (nr == SYS_MREMAP && (a3 &&& 2#64) != 0#64) then a4 else 0#64
  a5           := if nr == SYS_MMAP then a5 else 0#64

/-- Public `RLIMIT_AS` check over `AllocVmPub`. -/
@[expose] def AllocVmPub.rlimitAsExceeded (vm : AllocVmPub) (addBytes : Nat) : Bool :=
  vm.toOs.rlimitAsExceeded addBytes

/-- Public `RLIMIT_DATA` check over `AllocVmPub`. -/
@[expose] def AllocVmPub.rlimitDataExceeded (vm : AllocVmPub) (addBytes : Nat) : Bool :=
  vm.toOs.rlimitDataExceeded addBytes

/-- Deterministic `AllocVmPub` update for a succeeding non-fixed anonymous `SYS_mmap` at `base`. -/
@[expose] def AllocVmPub.afterMmapAnon (vm : AllocVmPub) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) : AllocVmPub :=
  let r := AsmCore.execMmapAt vm.toMem vm.toOs base size prot
  AllocVmPub.ofMemOs r.mem r.os

/-- Deterministic `AllocVmPub` update for a succeeding moving `SYS_mremap` from
    `[oldBase, oldBase + oldAligned)` onto `[newBase, newBase + newAligned)`. -/
@[expose] def AllocVmPub.afterMremapMove (vm : AllocVmPub)
    (oldBase : BitVec 64) (oldAligned : Nat) (newBase : BitVec 64) (newAligned : Nat) :
    AllocVmPub :=
  let isStackVma := vm.isStackByte oldBase
  let newTotal :=
    if decide (oldAligned ≤ newAligned) then vm.totalVm + (newAligned - oldAligned)
    else vm.totalVm - (oldAligned - newAligned)
  let newData :=
    if decide (oldAligned ≤ newAligned) then
      vm.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
    else
      vm.dataVm - vm.toMem.countDataRw vm.isStackByte
        (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
  let mem' := vm.toMem.remapRw oldBase oldAligned newBase newAligned
  let os' := ((vm.toOs.setPhysMemAvail (vm.physMemAvail + oldAligned - newAligned)).setVmAccounting
    newTotal newData).remapStackRange oldBase oldAligned newBase newAligned isStackVma
  AllocVmPub.ofMemOs mem' os'

/-- Deterministic `AllocVmPub` update for a succeeding `SYS_munmap` on `[addr, addr + size)`. -/
@[expose] def AllocVmPub.afterMunmap (vm : AllocVmPub) (addr : BitVec 64) (size : Nat) :
    AllocVmPub :=
  let unmappedTotal := vm.toMem.countPerm (·.mapped) addr size
  let unmappedData := vm.toMem.countDataRw vm.isStackByte addr size
  let reclaimed := vm.toMem.countRw addr size
  let os' := ((vm.toOs.setPhysMemAvail (vm.physMemAvail + reclaimed)).setVmAccounting
    (vm.totalVm - unmappedTotal) (vm.dataVm - unmappedData)).clearStackRange addr size
  AllocVmPub.ofMemOs (vm.toMem.unmapNonFrozen addr size) os'

/-- Whenever `ctTrace? tr = some ct` (for `tr` accumulated with `model.stepEffects`) and
    `AllocVmPub.ofState s = vm`, `AllocQuery.ofState tr s` is purely public (`vm.mkQuery`). -/
theorem allocQuery_ofState_eq_mkQuery {tr ct : List Effect} {s : State} {vm : AllocVmPub}
    (hct : ctTrace? tr = some ct) (hvm : AllocVmPub.ofState s = vm) :
    AllocQuery.ofState tr s =
      vm.mkQuery ct (s.readReg64 .x8) (s.readReg64 .x0) (s.readReg64 .x1)
        (s.readReg64 .x2) (s.readReg64 .x3) (s.readReg64 .x4) (s.readReg64 .x5) := by
  subst hvm
  simp only [AllocQuery.ofState, AllocVmPub.mkQuery, AllocVmPub.ofState, AllocVmPub.ofMemOs,
    ctHistory_of_ctTrace? hct]

theorem AllocVmPub.toMem_perm (vm : AllocVmPub) (a : BitVec 64) :
    vm.toMem.perm a = vm.perm a := by
  simp only [AllocVmPub.toMem, Mem.perm]
  cases vm.perm a <;> rfl

theorem AllocVmPub.toMem_isAnon_of_state {s : State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (a : BitVec 64) :
    vm.toMem.isAnon a = s.mem.isAnon a := by
  subst hvm
  simp only [AllocVmPub.toMem, AllocVmPub.ofState, AllocVmPub.ofMemOs, AsmCore.Mem.isAnon, Mem.perm]
  cases s.mem.cells a with
  | none => rfl
  | some p =>
    rcases p with ⟨op, b⟩
    cases op with
    | none => rfl
    | some pv => rfl

theorem AllocVmPub.toMem_perm_of_state {s : State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (a : BitVec 64) :
    vm.toMem.perm a = s.mem.perm a := by
  rw [vm.toMem_perm, ← hvm]; rfl

theorem AllocVmPub.rlimitAsExceeded_of_state {s : State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (addBytes : Nat) :
    s.os.rlimitAsExceeded addBytes = vm.rlimitAsExceeded addBytes := by
  subst hvm; rfl

theorem AllocVmPub.rlimitDataExceeded_of_state {s : State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) (addBytes : Nat) :
    s.os.rlimitDataExceeded addBytes = vm.rlimitDataExceeded addBytes := by
  subst hvm; rfl

private theorem allPerm_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m1.allPerm p addr n = m2.allPerm p addr n
  | 0 => rfl
  | n + 1 => by
    simp only [Mem.allPerm, hp addr]
    exact congrArg _ (allPerm_congr_perm hp p (addr + 1#64) n)

private theorem allAnon_congr {m1 m2 : Memory} (ha : ∀ a, m1.isAnon a = m2.isAnon a)
    (addr : BitVec 64) :
    ∀ n, m1.allAnon addr n = m2.allAnon addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.allAnon, ha addr]
    exact congrArg _ (allAnon_congr ha (addr + 1#64) n)

private theorem canMap_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) (n : Nat) : m1.canMap addr n = m2.canMap addr n :=
  allPerm_congr_perm hp _ addr n

private theorem countPerm_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m1.countPerm p addr n = m2.countPerm p addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.countPerm, hp addr]
    exact congrArg _ (countPerm_congr_perm hp p (addr + 1#64) n)

private theorem countDataRw_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (isStk : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m1.countDataRw isStk addr n = m2.countDataRw isStk addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.countDataRw, hp addr]
    exact congrArg _ (countDataRw_congr_perm hp isStk (addr + 1#64) n)

private theorem countRw_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) (n : Nat) : m1.countRw addr n = m2.countRw addr n :=
  countPerm_congr_perm hp _ addr n

theorem validMmapAddr_congr_perm {m1 m2 : Memory}
    (hp : ∀ a, m1.perm a = m2.perm a) {base : BitVec 64} {size : Nat} :
    ValidMmapAddr m1 base size ↔ ValidMmapAddr m2 base size := by
  simp only [ValidMmapAddr, AsmCore.ValidMmapAddr, canMap_congr_perm hp]

theorem validMmapAddr_toMem_iff {s : State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) {base : BitVec 64} {size : Nat} :
    ValidMmapAddr vm.toMem base size ↔ ValidMmapAddr s.mem base size :=
  validMmapAddr_congr_perm (AllocVmPub.toMem_perm_of_state hvm)

private theorem unmapNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.unmapNonFrozen base len).perm a =
      if (a - base).toNat < len && !(m.perm a).frozen then none else m.perm a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = none := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = m.cells a := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Mem.perm, hcell]

private theorem unmapNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.unmapNonFrozen base len).isAnon a =
      if (a - base).toNat < len && !(m.perm a).frozen then false else m.isAnon a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = none := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.unmapNonFrozen base len).cells a = m.cells a := by
      dsimp only [Mem.unmapNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem mapZero_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).perm a =
      if (a - base).toNat < len && !(m.perm a).mapped then some Perm.rw else m.perm a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
      dsimp only [Mem.mapZero]; simp only [h, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = m.cells a := by
      dsimp only [Mem.mapZero]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Mem.perm, hcell]

private theorem mapZero_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.mapZero base len).isAnon a =
      if (a - base).toNat < len && !(m.perm a).mapped then true else m.isAnon a := by
  by_cases h : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
      dsimp only [Mem.mapZero]; simp only [h, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell, VmMeta.defaultMeta]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.mapZero base len).cells a = m.cells a := by
      dsimp only [Mem.mapZero]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem setPermNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).perm a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then some p else m.perm a := by
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [h, ↓reduceIte]
    have hcell : (m.setPermNonFrozen base len p).cells a =
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hcell : (m.setPermNonFrozen base len p).cells a = m.cells a := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Mem.perm, hcell]

private theorem setPermNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) :
    (m.setPermNonFrozen base len p).isAnon a = m.isAnon a := by
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hcell : (m.setPermNonFrozen base len p).cells a =
        some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a) := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]
  · have hcell : (m.setPermNonFrozen base len p).cells a = m.cells a := by
      dsimp only [Mem.setPermNonFrozen]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem remapRw_perm (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (a : BitVec 64) :
    (m.remapRw oldBase oldSize newBase newSize).perm a =
      if (m.perm a).frozen then m.perm a
      else if (a - newBase).toNat < newSize then some Perm.rw
      else if (a - oldBase).toNat < oldSize then none
      else m.perm a := by
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf, ↓reduceIte]
    have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
      dsimp only [Mem.remapRw]; simp only [hf, ↓reduceIte]
    simp only [Mem.perm, hcell]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : (a - newBase).toNat < newSize
    · simp only [hn, ↓reduceIte]
      have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a =
          some (some (Perm.rw,
            if (a - newBase).toNat < oldSize then
              { lazyFree := m.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
                anon := m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }
            else {}),
            if (a - newBase).toNat < oldSize then
              m.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
            else 0#8) := by
        dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ↓reduceIte]
      simp only [Mem.perm, hcell]
    · simp only [hn, ↓reduceIte]
      by_cases ho : (a - oldBase).toNat < oldSize
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [Mem.perm, hcell]
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [Mem.perm, hcell]

private theorem remapRw_isAnon (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) (a : BitVec 64) :
    (m.remapRw oldBase oldSize newBase newSize).isAnon a =
      if (m.perm a).frozen then m.isAnon a
      else if (a - newBase).toNat < newSize then
        if (a - newBase).toNat < oldSize then
          m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
        else true
      else if (a - oldBase).toNat < oldSize then false
      else m.isAnon a := by
  by_cases hf : (m.perm a).frozen = true
  · simp only [hf, ↓reduceIte]
    have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
      dsimp only [Mem.remapRw]; simp only [hf, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : (a - newBase).toNat < newSize
    · simp only [hn, ↓reduceIte]
      by_cases hi : (a - newBase).toNat < oldSize
      · simp only [hi, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a =
            some (some (Perm.rw,
              { lazyFree := m.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
                anon := m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }),
              m.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)) := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, hi, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]
      · simp only [hi, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a =
            some (some (Perm.rw, {}), 0#8) := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, hi, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]
    · simp only [hn, ↓reduceIte]
      by_cases ho : (a - oldBase).toNat < oldSize
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]
      · simp only [ho, ↓reduceIte]
        have hcell : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          dsimp only [Mem.remapRw]; simp only [hf, Bool.false_eq_true, hn, ho, ↓reduceIte]
        simp only [AsmCore.Mem.isAnon, hcell]

theorem validMmapAddr_unmap_toMem_iff {s : State} {vm : AllocVmPub}
    (hvm : AllocVmPub.ofState s = vm) {oldBase : BitVec 64} {oldSize : Nat}
    {base : BitVec 64} {size : Nat} :
    ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldSize) base size ↔
      ValidMmapAddr (s.mem.unmapNonFrozen oldBase oldSize) base size :=
  validMmapAddr_congr_perm fun a => by
    simp only [unmapNonFrozen_perm, AllocVmPub.toMem_perm_of_state hvm]

/-! ### Preservation of `perm`, `isAnon`, and `os` Across Every Non-`SVC #0` Instruction -/

private def MemPresVm (m m' : Memory) : Prop :=
  (∀ a, m'.perm a = m.perm a) ∧ (∀ a, m'.isAnon a = m.isAnon a)

private theorem memPresVm_refl (m : Memory) : MemPresVm m m := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem memPresVm_trans {m1 m2 m3 : Memory}
    (h1 : MemPresVm m1 m2) (h2 : MemPresVm m2 m3) : MemPresVm m1 m3 :=
  ⟨fun a => (h2.1 a).trans (h1.1 a), fun a => (h2.2 a).trans (h1.2 a)⟩

private theorem write8_isAnon_eq (m : Memory) (addr : BitVec 64) (v : BitVec 8) (a : BitVec 64) :
    (m.write8 addr v).isAnon a = m.isAnon a := by
  by_cases ha : a = addr
  · subst ha
    simp only [AsmCore.Mem.isAnon, Mem.write8, ↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some p =>
      rcases p with ⟨op, b⟩
      cases op with
      | none => rfl
      | some pv => rfl
  · have hcell : (m.write8 addr v).cells a = m.cells a := by
      dsimp only [Mem.write8]; simp only [ha, ↓reduceIte]
    simp only [AsmCore.Mem.isAnon, hcell]

private theorem write8_memPresVm (m : Memory) (addr : BitVec 64) (v : BitVec 8) :
    MemPresVm m (m.write8 addr v) :=
  ⟨AtomSep.LinuxMem.write8_perm m addr v, write8_isAnon_eq m addr v⟩

private theorem writeBytes_perm_eq (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) :
    (m.writeBytes addr bs).perm a = m.perm a := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [Mem.writeBytes]
    exact (ih (m.write8 addr b) (addr + 1#64)).trans (AtomSep.LinuxMem.write8_perm m addr b a)

private theorem writeBytes_isAnon_eq (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) :
    (m.writeBytes addr bs).isAnon a = m.isAnon a := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    simpa [Mem.writeBytes] using (ih (m.write8 addr b) (addr + 1#64)).trans (write8_isAnon_eq m addr b a)

private theorem write16_memPresVm (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    MemPresVm m (m.write16 addr v) := by
  unfold Mem.write16
  exact memPresVm_trans (write8_memPresVm _ _ _) (write8_memPresVm _ _ _)

private theorem write32_memPresVm (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    MemPresVm m (m.write32 addr v) := by
  unfold Mem.write32
  exact memPresVm_trans (write8_memPresVm _ _ _)
    (memPresVm_trans (write8_memPresVm _ _ _)
      (memPresVm_trans (write8_memPresVm _ _ _) (write8_memPresVm _ _ _)))

private theorem write64_memPresVm (m : Memory) (addr : BitVec 64) (v : BitVec 64) :
    MemPresVm m (m.write64 addr v) := by
  unfold Mem.write64
  exact memPresVm_trans (write8_memPresVm _ _ _)
    (memPresVm_trans (write8_memPresVm _ _ _)
      (memPresVm_trans (write8_memPresVm _ _ _)
        (memPresVm_trans (write8_memPresVm _ _ _)
          (memPresVm_trans (write8_memPresVm _ _ _)
            (memPresVm_trans (write8_memPresVm _ _ _)
              (memPresVm_trans (write8_memPresVm _ _ _) (write8_memPresVm _ _ _)))))))

private theorem write128_memPresVm (m : Memory) (addr : BitVec 64) (v : BitVec 128) :
    MemPresVm m (m.write128 addr v) := by
  unfold Mem.write128
  exact memPresVm_trans (write64_memPresVm _ _ _) (write64_memPresVm _ _ _)

private theorem writeSized_memPresVm (m : Memory) (sz : MemWidth) (addr : BitVec 64) (v : BitVec 64) :
    MemPresVm m (m.writeSized sz addr v) := by
  cases sz
  · exact write8_memPresVm _ _ _
  · exact write16_memPresVm _ _ _
  · exact write32_memPresVm _ _ _
  · exact write64_memPresVm _ _ _

private theorem writeSimdSized_memPresVm (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (v : BitVec 128) :
    MemPresVm m (m.writeSimdSized sz addr v) := by
  cases sz
  · exact write8_memPresVm _ _ _
  · exact write16_memPresVm _ _ _
  · exact write32_memPresVm _ _ _
  · exact write64_memPresVm _ _ _
  · exact write128_memPresVm _ _ _

private theorem writeMemElem_memPresVm (m : Memory) (msz : SveElemSize) (addr : BitVec 64)
    (v : BitVec 64) :
    MemPresVm m (Sve.writeMemElem m msz addr v) := by
  cases msz
  · exact write8_memPresVm _ _ _
  · exact write16_memPresVm _ _ _
  · exact write32_memPresVm _ _ _
  · exact write64_memPresVm _ _ _

private theorem simdStoreRegs_memPresVm (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (m : Memory),
      MemPresVm m (simdStoreRegs sz rd n v ea m)
  | 0, _, _, m => memPresVm_refl m
  | n + 1, v, ea, m =>
    memPresVm_trans (writeSimdSized_memPresVm m sz ea (rd v))
      (simdStoreRegs_memPresVm sz rd n (v + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _)

private theorem writeMemZ_go_memPresVm (val : BitVec 2048) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (cur : Memory),
      MemPresVm cur (Sve.writeMemZ.go val rem i curAddr cur)
  | 0, _, _, cur => memPresVm_refl cur
  | k + 1, i, curAddr, cur =>
    memPresVm_trans (write8_memPresVm cur curAddr _)
      (writeMemZ_go_memPresVm val k (i + 1) (curAddr + 1#64) _)

private theorem writeMemP_go_memPresVm (val : BitVec 256) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (cur : Memory),
      MemPresVm cur (Sve.writeMemP.go val rem i curAddr cur)
  | 0, _, _, cur => memPresVm_refl cur
  | k + 1, i, curAddr, cur =>
    memPresVm_trans (write8_memPresVm cur curAddr _)
      (writeMemP_go_memPresVm val k (i + 1) (curAddr + 1#64) _)

private theorem sve_execSt1_go_memPresVm (es msz : SveElemSize) (s : State) (pgVal : BitVec 256)
    (srcVal : BitVec 2048) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (cur m' : Memory),
      Sve.execSt1.go es msz s pgVal srcVal step rem e curAddr cur = some m' →
      MemPresVm cur m'
  | 0, _, _, cur, m', h => by unfold Sve.execSt1.go at h; cases h; exact memPresVm_refl cur
  | k + 1, e, curAddr, cur, m', h => by
    unfold Sve.execSt1.go at h
    split at h
    · dsimp only at h
      split at h
      · cases h
      · exact memPresVm_trans (writeMemElem_memPresVm cur msz (s.untagDataAddr curAddr) _)
          (sve_execSt1_go_memPresVm es msz s pgVal srcVal step k (e + 1) _ _ m' h)
    · exact sve_execSt1_go_memPresVm es msz s pgVal srcVal step k (e + 1) _ _ m' h

private theorem sve_execStN_goReg_memPresVm (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem r e : Nat) (curAddr : BitVec 64) (cur m' : Memory) (nextAddr : BitVec 64),
      Sve.execStN.goReg es zt s pgVal step rem r e curAddr cur = some (m', nextAddr) →
      MemPresVm cur m'
  | 0, _, _, _, cur, m', _, h => by unfold Sve.execStN.goReg at h; cases h; exact memPresVm_refl cur
  | k + 1, r, e, curAddr, cur, m', nextAddr, h => by
    unfold Sve.execStN.goReg at h
    split at h
    · dsimp only at h
      split at h
      · cases h
      · exact memPresVm_trans (writeMemElem_memPresVm cur es (s.untagDataAddr curAddr) _)
          (sve_execStN_goReg_memPresVm es zt s pgVal step k (r + 1) e _ _ m' nextAddr h)
    · exact sve_execStN_goReg_memPresVm es zt s pgVal step k (r + 1) e _ _ m' nextAddr h

private theorem sve_execStN_goLane_memPresVm (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (cur m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr cur = some m' →
      MemPresVm cur m'
  | 0, _, _, cur, m', h => by unfold Sve.execStN.goLane at h; cases h; exact memPresVm_refl cur
  | k + 1, e, curAddr, cur, m', h => by
    unfold Sve.execStN.goLane at h
    cases hr : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr cur with
    | none => rw [hr] at h; cases h
    | some pair =>
      rcases pair with ⟨m1, nextAddr⟩
      rw [hr] at h
      exact memPresVm_trans
        (sve_execStN_goReg_memPresVm es zt s pgVal step nreg 0 e curAddr cur m1 nextAddr hr)
        (sve_execStN_goLane_memPresVm nreg es zt s pgVal step k (e + 1) nextAddr m1 m' h)

private theorem sve_goScatterSV_memPresVm (s : State) (msz : SveElemSize) (offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (cur m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e cur =
        .ok m' →
      MemPresVm cur m'
  | 0, _, cur, m', h => by unfold Sve.execMemOrCtrl?.goScatterSV at h; cases h; exact memPresVm_refl cur
  | k + 1, e, cur, m', h => by
    dsimp only [Sve.execMemOrCtrl?.goScatterSV] at h
    split at h
    · let addr : BitVec 64 := s.untagDataAddr (base +
        ((if offIs64 then Sve.getZLane64 zmVal e es.bits
          else if offSigned then ((Sve.getZLane64 zmVal e es.bits).truncate 32).signExtend 64
          else ((Sve.getZLane64 zmVal e es.bits).truncate 32).zeroExtend 64) <<< scale))
      change (if !cur.canWrite addr msz.bytes then .error "permission fault"
        else Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1)
          (Sve.writeMemElem cur msz addr (Sve.getZLane64 ztVal e es.bits))) = .ok m' at h
      cases hcw : cur.canWrite addr msz.bytes with
      | false => simp [hcw] at h
      | true =>
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact memPresVm_trans (writeMemElem_memPresVm cur msz addr _)
          (sve_goScatterSV_memPresVm s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _ m' h)
    · exact sve_goScatterSV_memPresVm s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) cur m' h

private theorem sve_goScatterVI_memPresVm (s : State) (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (cur m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff rem e cur = .ok m' →
      MemPresVm cur m'
  | 0, _, cur, m', h => by unfold Sve.execMemOrCtrl?.goScatterVI at h; cases h; exact memPresVm_refl cur
  | k + 1, e, cur, m', h => by
    dsimp only [Sve.execMemOrCtrl?.goScatterVI] at h
    split at h
    · let addr : BitVec 64 := s.untagDataAddr (
        (if is64 then Sve.getZLane64 znVal e 64
         else ((Sve.getZLane64 znVal e 32).truncate 32).zeroExtend 64) + immOff)
      change (if !cur.canWrite addr msz.bytes then .error "permission fault"
        else Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff k (e + 1)
          (Sve.writeMemElem cur msz addr (Sve.getZLane64 ztVal e es.bits))) = .ok m' at h
      cases hcw : cur.canWrite addr msz.bytes with
      | false => simp [hcw] at h
      | true =>
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact memPresVm_trans (writeMemElem_memPresVm cur msz addr _)
          (sve_goScatterVI_memPresVm s is64 msz es pgVal znVal ztVal immOff k (e + 1) _ m' h)
    · exact sve_goScatterVI_memPresVm s is64 msz es pgVal znVal ztVal immOff k (e + 1) cur m' h

private def PresVm (s s' : State) : Prop :=
  MemPresVm s.mem s'.mem ∧ s'.os = s.os

private theorem presVm_refl (s : State) : PresVm s s := ⟨memPresVm_refl s.mem, rfl⟩
private theorem presVm_of_mem_os {s s' : State} (hm : s'.mem = s.mem) (ho : s'.os = s.os) :
    PresVm s s' := ⟨hm ▸ memPresVm_refl s.mem, ho⟩
private theorem presVm_setMem {s s' : State} {m' : Memory}
    (h : PresVm s s') (hm : MemPresVm s'.mem m') : PresVm s (s'.setMem m') :=
  ⟨memPresVm_trans h.1 hm, h.2⟩
private theorem presVm_storeMem {s s' : State} {m' : Memory}
    (h : PresVm s s') (hm : MemPresVm s'.mem m') : PresVm s (s'.storeMem m') :=
  ⟨memPresVm_trans h.1 hm, h.2⟩
private theorem presVm_advancePC {s s' : State} (h : PresVm s s') : PresVm s s'.advancePC := h
private theorem presVm_setPC {s s' : State} {pc : BitVec 64} (h : PresVm s s') : PresVm s (s'.setPC pc) := h
private theorem presVm_setStatus {s s' : State} {st : ExecStatus} (h : PresVm s s') : PresVm s (s'.setStatus st) := h
private theorem presVm_setPState {s s' : State} {ps : PState} (h : PresVm s s') : PresVm s (s'.setPState ps) := h
private theorem presVm_setFpsr {s s' : State} {f : BitVec 32} (h : PresVm s s') : PresVm s (s'.setFpsr f) := h
private theorem presVm_setFpcr {s s' : State} {f : BitVec 32} (h : PresVm s s') : PresVm s (s'.setFpcr f) := h
private theorem presVm_orFpsr {s s' : State} {f : BitVec 32} (h : PresVm s s') : PresVm s (s'.orFpsr f) := h
private theorem presVm_setDit {s s' : State} {d : Bool} (h : PresVm s s') : PresVm s (s'.setDit d) := h
private theorem presVm_stepExclOracle {s s' : State} (h : PresVm s s') : PresVm s s'.stepExclOracle := by
  unfold CpuState.stepExclOracle; cases s'.exclFails <;> exact h
private theorem presVm_writeReg64 {s s' : State} {r : Reg} {v : BitVec 64} (h : PresVm s s') :
    PresVm s (s'.writeReg64 r v) := by cases r <;> exact h
private theorem presVm_writeReg32 {s s' : State} {r : Reg} {v : BitVec 32} (h : PresVm s s') :
    PresVm s (s'.writeReg32 r v) := by cases r <;> exact h
private theorem memPresVm_write8 {m0 m1 : Memory} {addr : BitVec 64} {v : BitVec 8}
    (h : MemPresVm m0 m1) : MemPresVm m0 (m1.write8 addr v) :=
  memPresVm_trans h (write8_memPresVm m1 addr v)
private theorem memPresVm_write16 {m0 m1 : Memory} {addr : BitVec 64} {v : BitVec 16}
    (h : MemPresVm m0 m1) : MemPresVm m0 (m1.write16 addr v) :=
  memPresVm_trans h (write16_memPresVm m1 addr v)
private theorem memPresVm_write32 {m0 m1 : Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : MemPresVm m0 m1) : MemPresVm m0 (m1.write32 addr v) :=
  memPresVm_trans h (write32_memPresVm m1 addr v)
private theorem memPresVm_write64 {m0 m1 : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : MemPresVm m0 m1) : MemPresVm m0 (m1.write64 addr v) :=
  memPresVm_trans h (write64_memPresVm m1 addr v)
private theorem memPresVm_write128 {m0 m1 : Memory} {addr : BitVec 64} {v : BitVec 128}
    (h : MemPresVm m0 m1) : MemPresVm m0 (m1.write128 addr v) :=
  memPresVm_trans h (write128_memPresVm m1 addr v)
private theorem memPresVm_writeSized {m0 m1 : Memory} {sz : MemWidth} {addr v : BitVec 64}
    (h : MemPresVm m0 m1) : MemPresVm m0 (m1.writeSized sz addr v) :=
  memPresVm_trans h (writeSized_memPresVm m1 sz addr v)
private theorem memPresVm_writeSimdSized {m0 m1 : Memory} {sz : SimdMemSize} {addr : BitVec 64}
    {v : BitVec 128} (h : MemPresVm m0 m1) : MemPresVm m0 (m1.writeSimdSized sz addr v) :=
  memPresVm_trans h (writeSimdSized_memPresVm m1 sz addr v)
private theorem memPresVm_simdStoreRegs {m0 m1 : Memory} {sz : SimdMemSize}
    {rd : BitVec 5 → BitVec 128} {n : Nat} {v : BitVec 5} {ea : BitVec 64}
    (h : MemPresVm m0 m1) : MemPresVm m0 (simdStoreRegs sz rd n v ea m1) :=
  memPresVm_trans h (simdStoreRegs_memPresVm sz rd n v ea m1)

private theorem memPresVm_simdStoreRegsUntag {m0 : Memory} {untag : BitVec 64 → BitVec 64}
    {sz : SimdMemSize} {rd : BitVec 5 → BitVec 128} :
    ∀ {n : Nat} {v : BitVec 5} {ea : BitVec 64} {m1 : Memory},
      MemPresVm m0 m1 → MemPresVm m0 (simdStoreRegsUntag untag sz rd n v ea m1)
  | 0, _, _, _, h => h
  | n + 1, v, ea, _, h =>
    memPresVm_simdStoreRegsUntag (n := n) (v := v + 1#5) (ea := ea + BitVec.ofNat 64 sz.bytes)
      (memPresVm_writeSimdSized h)

private theorem memPresVm_stepExclOracle (s : State) : MemPresVm s.stepExclOracle.mem s.mem := by
  unfold CpuState.stepExclOracle; cases s.exclFails <;> exact memPresVm_refl s.mem

private theorem presVm_writeReg {s s' : State} {w : RegWidth} {r : Reg} {v : BitVec 64} (h : PresVm s s') :
    PresVm s (s'.writeReg w r v) := by
  cases w with
  | W32 => exact presVm_writeReg32 h
  | W64 => exact presVm_writeReg64 h
private theorem presVm_writeVReg128 {s s' : State} {r : VReg} {v : BitVec 128} (h : PresVm s s') :
    PresVm s (s'.writeVReg128 r v) := h
private theorem presVm_writeVReg64 {s s' : State} {r : VReg} {v : BitVec 64} (h : PresVm s s') :
    PresVm s (s'.writeVReg64 r v) := h
private theorem presVm_writeVReg32 {s s' : State} {r : VReg} {v : BitVec 32} (h : PresVm s s') :
    PresVm s (s'.writeVReg32 r v) := h
private theorem presVm_writeZReg {s s' : State} {r : BitVec 5} {v : BitVec 2048} (h : PresVm s s') :
    PresVm s (s'.writeZReg r v) := h
private theorem presVm_writePReg {s s' : State} {r : BitVec 4} {v : BitVec 256} (h : PresVm s s') :
    PresVm s (s'.writePReg r v) := h
private theorem presVm_writeFfr {s s' : State} {v : BitVec 256} (h : PresVm s s') :
    PresVm s (s'.writeFfr v) := h
private theorem presVm_applySimdResult {s s' : State} {r : VReg} {res : Except String (BitVec 128)}
    (h : PresVm s s') : PresVm s (applySimdResult s' r res) := by cases res <;> exact h
private theorem presVm_applySimdSatResult {s s' : State} {r : VReg}
    {res : Except String (BitVec 128)} {satFlags : Option (BitVec 32)}
    (h : PresVm s s') : PresVm s (applySimdSatResult s' r res satFlags) := by
  cases res <;> cases satFlags <;> exact h
private theorem presVm_ite {c : Prop} [Decidable c] {s s1 s2 : State}
    (h1 : PresVm s s1) (h2 : PresVm s s2) : PresVm s (if c then s1 else s2) := by
  split <;> assumption
private theorem presVm_cond {b : Bool} {s s1 s2 : State}
    (h1 : PresVm s s1) (h2 : PresVm s s2) : PresVm s (cond b s1 s2) := by
  cases b <;> assumption

private theorem presVm_simdLoadRegs (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (s : State),
      PresVm s (simdLoadRegs sz m n v ea s)
  | 0, _, _, s => presVm_refl s
  | n + 1, v, ea, s => by
    unfold simdLoadRegs
    cases sz <;> exact presVm_simdLoadRegs _ m n (v + 1#5) (ea + BitVec.ofNat 64 _) _

private theorem presVm_simdLoadRegsUntag (untag : BitVec 64 → BitVec 64)
    (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (s : State),
      PresVm s (simdLoadRegsUntag untag sz m n v ea s)
  | 0, _, _, s => presVm_refl s
  | n + 1, v, ea, s => by
    unfold simdLoadRegsUntag
    cases sz <;> exact presVm_simdLoadRegsUntag untag _ m n (v + 1#5) (ea + BitVec.ofNat 64 _) _

private theorem sve_execLdN_goRegs_presVm (zt : BitVec 5) (loadOne : Nat → Option (BitVec 2048)) :
    ∀ rem r (cur s' : State), Sve.execLdN.goRegs zt loadOne rem r cur = some s' →
      PresVm cur s'
  | 0, _, cur, s', h => by unfold Sve.execLdN.goRegs at h; cases h; exact presVm_refl cur
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOne r with
    | none => simp [hl] at h
    | some z =>
      simp only [hl] at h
      exact sve_execLdN_goRegs_presVm zt loadOne k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) z) s' h

private theorem sve_execLd1_presVm {kind : SveLoadKind} {es msz : SveElemSize} {signed : Bool}
    {pg : BitVec 3} {zt : BitVec 5} {addr : BitVec 64} {s : State} :
    PresVm s (Sve.execLd1 kind es msz signed pg zt addr s) := by
  cases kind <;> dsimp only [Sve.execLd1, Sve.execLd1Normal] <;> (try split) <;> exact presVm_refl s

private theorem sve_execLd1rq_presVm {es : SveElemSize} {pg : BitVec 3} {zt : BitVec 5}
    {addr : BitVec 64} {s : State} :
    PresVm s (Sve.execLd1rq es pg zt addr s) := by
  dsimp only [Sve.execLd1rq]; split <;> exact presVm_refl s

private theorem presVm_opt_ite {c : Prop} [Decidable c] {a b : Option State} {s s' : State}
    (h1 : a = some s' → PresVm s s') (h2 : b = some s' → PresVm s s')
    (h : (if c then a else b) = some s') : PresVm s s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact h1 h
  · simp only [hc, ↓reduceIte] at h; exact h2 h

private theorem presVm_opt_prod {α β : Type} {p : α × β} {f : α → β → Option State} {s s' : State}
    (hf : ∀ a b, f a b = some s' → PresVm s s') (h : Prod.casesOn p f = some s') : PresVm s s' := by
  cases p; exact hf _ _ h

private theorem presVm_opt_some {s s1 s' : State} (hp : PresVm s s1) (h : some s1 = some s') :
    PresVm s s' := by
  cases h; exact hp

private theorem sve_execArith?_presVm (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : PresVm s s' := by
  cases op with
  | sraImm es accOp zn zd sh =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases accOp <;> (
      dsimp only [] at h
      first
      | exact presVm_opt_ite (fun h' => by cases h'; exact presVm_refl s)
          (fun h' => by cases h'; exact presVm_refl s) h
      | (cases h; exact presVm_refl s))
  | clastVec es isAfter pg zm zdn =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases hlast : Sve.Arith.lastActiveLane (s.readPReg (pg.zeroExtend 4)) (es.lanes s.sve.vlBytes) es.bytes with
    | none => rw [hlast] at h; cases h; exact presVm_refl s
    | some _ => rw [hlast] at h; cases h; exact presVm_refl s
  | unpkVec _ _ _ _ | sve2Adalp _ _ _ _ _ | sve2ShiftNarrow _ _ _ _ _
  | sve2AddSubNarrow _ _ _ _ _ | sve2ExtractNarrow _ _ _ _ =>
    delta Sve.execArith? at h; dsimp only [] at h
    exact presVm_opt_ite (fun h' => by cases h'; exact presVm_refl s)
      (fun h' => by cases h'; exact presVm_refl s) h
  | _ =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases h
    try (first
      | exact presVm_refl s
      | exact presVm_advancePC (presVm_writeReg64 (presVm_refl s)))

private theorem sve_execFp?_presVm (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : PresVm s s' := by
  delta Sve.execFp? at h
  refine presVm_opt_ite (presVm_opt_some (presVm_setStatus (presVm_refl s))) ?_ h
  intro h
  cases op with
  | fpUnaryPred es uop pg zn zd =>
    cases uop with
    | fabs | fneg | fsqrt =>
      cases es <;> (
        dsimp only [] at h
        try delta Sve.execFp?.match_1 at h
        first
        | exact presVm_opt_prod (fun _ _ h' => by cases h'; exact presVm_refl s) h
        | (cases h; exact presVm_refl s))
    | fcvt srcSz dstSz =>
      cases srcSz <;> cases dstSz <;> (
        dsimp only [] at h
        try delta Sve.execFp?.match_1 at h
        first
        | exact presVm_opt_prod (fun _ _ h' => by cases h'; exact presVm_refl s) h
        | (cases h; exact presVm_refl s))
    | intToFp _ intSz fpSz | fpToInt _ fpSz intSz =>
      cases intSz <;> cases fpSz <;> (
        dsimp only [] at h
        try delta Sve.execFp?.match_1 at h
        first
        | exact presVm_opt_prod (fun _ _ h' => by cases h'; exact presVm_refl s) h
        | (cases h; exact presVm_refl s))
  | fpBinUnpred es _ _ _ _ | fpBinPred es _ _ _ _ | fpBinImmPred es _ _ _ _
  | fpMlaPred es _ _ _ _ _ | fpMlaIdx es _ _ _ _ _
  | fpCmpVec es _ _ _ _ _ | fpCmpZero es _ _ _ _
  | fpDupImm es _ _ | fpCpyImm es _ _ _ | fpReduce es _ _ _ _ =>
    cases es <;> (
      dsimp only [] at h
      try delta Sve.execFp?.match_1 at h
      try delta Sve.execFp?.match_15 at h
      try delta Sve.execFp?.match_17 at h
      try delta Sve.execFp?.match_19 at h
      try delta Sve.execFp?.match_21 at h
      first
      | exact presVm_opt_prod (fun _ _ h' => by cases h'; exact presVm_refl s) h
      | (cases h; exact presVm_refl s))
  | _ => cases h

private theorem sve_execSt1_presVm (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PresVm s (Sve.execSt1 es msz pg zt addr s) := by
  delta Sve.execSt1; dsimp only []
  cases hgo : Sve.execSt1.go es msz s (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact presVm_refl s
  | some m' =>
    exact presVm_advancePC (presVm_setMem (presVm_refl s)
      (sve_execSt1_go_memPresVm es msz s _ _ _ _ 0 _ s.mem m' hgo))

private theorem sve_execStN_presVm (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PresVm s (Sve.execStN nreg es pg zt addr s) := by
  delta Sve.execStN; dsimp only []
  cases hgo : Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 es.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact presVm_refl s
  | some m' =>
    exact presVm_advancePC (presVm_setMem (presVm_refl s)
      (sve_execStN_goLane_memPresVm nreg es zt s _ _ _ 0 _ s.mem m' hgo))

private theorem sve_execLdN_presVm (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PresVm s (Sve.execLdN nreg es pg zt addr s) := by
  delta Sve.execLdN; dsimp only []
  cases hgo : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => exact presVm_refl s
  | some st => exact presVm_advancePC (sve_execLdN_goRegs_presVm _ _ _ 0 s st hgo)

private theorem sve_execMemOrCtrl?_presVm (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : PresVm s s' := by
  cases op
  case strZ zt rn imm9 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · split at h
      · cases h; exact presVm_refl s
      · cases h
        exact presVm_advancePC (presVm_setMem (presVm_refl s) (writeMemZ_go_memPresVm _ _ 0 _ s.mem))
  case strP pt rn imm9 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · split at h
      · cases h; exact presVm_refl s
      · cases h
        exact presVm_advancePC (presVm_setMem (presVm_refl s) (writeMemP_go_memPresVm _ _ 0 _ s.mem))
  case st1Imm _ es msz pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execSt1_presVm es msz pg zt _ s
  case st1Reg _ es msz pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execSt1_presVm es msz pg zt _ s
  case stNImm nreg es pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execStN_presVm nreg es pg zt _ s
  case stNReg nreg es pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execStN_presVm nreg es pg zt _ s
  case st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · split at h
      · cases h; exact presVm_refl s
      · next m' hgo =>
        cases h; exact presVm_advancePC (presVm_setMem (presVm_refl s)
          (sve_goScatterSV_memPresVm s msz offSigned offIs64 _ _ _ _ _ _ _ 0 s.mem m' hgo))
  case st1ScatterVecImm is64 msz pg zn zt imm5 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · next m' hgo =>
      cases h; exact presVm_advancePC (presVm_setMem (presVm_refl s)
        (sve_goScatterVI_memPresVm s is64 msz _ _ _ _ _ _ 0 s.mem m' hgo))
  case ldNImm nreg es pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execLdN_presVm nreg es pg zt _ s
  case ldNReg nreg es pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execLdN_presVm nreg es pg zt _ s
  case ld1Imm kind es msz signed pg rn zt imm4 =>
    cases kind <;> (delta Sve.execMemOrCtrl? at h; dsimp only [] at h) <;>
      (repeat' (first | split at h | cases h)) <;>
      first | exact presVm_refl s | exact sve_execLd1_presVm
  case ld1Reg kind es msz signed pg rn rm zt =>
    cases kind <;> (delta Sve.execMemOrCtrl? at h; dsimp only [] at h) <;>
      (repeat' (first | split at h | cases h)) <;>
      first | exact presVm_refl s | exact sve_execLd1_presVm
  case ld1rqImm es pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execLd1rq_presVm
  case ld1rqReg es pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact presVm_refl s
    · cases h; exact sve_execLd1rq_presVm
  all_goals
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    repeat' (first | split at h | cases h)
    all_goals
      repeat' (first
        | with_reducible exact presVm_refl s
        | with_reducible refine presVm_advancePC ?_
        | with_reducible refine presVm_setStatus ?_
        | with_reducible refine presVm_setPState ?_
        | with_reducible refine presVm_writeReg64 ?_
        | with_reducible refine presVm_writeZReg ?_
        | with_reducible refine presVm_writePReg ?_
        | with_reducible refine presVm_writeFfr ?_)

private theorem execSveInst_presVm (op : SveInstr) (s : State) :
    PresVm s (execSveInst op s) := by
  unfold execSveInst
  refine presVm_ite (presVm_setStatus (presVm_refl s)) ?_
  refine presVm_ite (presVm_setStatus (presVm_refl s)) ?_
  cases hmc : Sve.execMemOrCtrl? op s with
  | some s' => exact sve_execMemOrCtrl?_presVm op s s' hmc
  | none =>
    cases ha : Sve.execArith? op s with
    | some s' => exact sve_execArith?_presVm op s s' ha
    | none =>
      cases hf : Sve.execFp? op s with
      | some s' => exact sve_execFp?_presVm op s s' hf
      | none => exact presVm_refl s

private theorem execLdr_presVm (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg)
    (addr : AddrMode) (s : State) : PresVm s (execLdr w sz signed rt addr s) := by
  delta execLdr; dsimp only []
  repeat' (first
    | with_reducible exact presVm_refl s
    | with_reducible refine presVm_advancePC ?_
    | with_reducible refine presVm_setStatus ?_
    | with_reducible refine presVm_writeReg ?_
    | with_reducible refine presVm_writeReg64 ?_
    | with_reducible refine presVm_ite ?_ ?_
    | split)

private theorem execLdrLit_presVm (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg)
    (offset : BitVec 64) (s : State) : PresVm s (execLdrLit w sz signed rt offset s) := by
  delta execLdrLit; dsimp only []
  repeat' (first
    | with_reducible exact presVm_refl s
    | with_reducible refine presVm_advancePC ?_
    | with_reducible refine presVm_setStatus ?_
    | with_reducible refine presVm_writeReg ?_
    | with_reducible refine presVm_ite ?_ ?_
    | split)

private theorem execStr_presVm (sz : MemWidth) (rt : Reg) (addr : AddrMode) (s : State) :
    PresVm s (execStr sz rt addr s) := by
  delta execStr; dsimp only []
  repeat' (first
    | with_reducible exact presVm_refl s
    | with_reducible refine presVm_advancePC ?_
    | with_reducible refine presVm_setStatus ?_
    | with_reducible refine presVm_writeReg64 ?_
    | with_reducible refine presVm_setMem ?_ ?_
    | with_reducible refine presVm_storeMem ?_ ?_
    | with_reducible refine memPresVm_writeSized ?_
    | with_reducible exact memPresVm_refl _
    | with_reducible refine presVm_ite ?_ ?_
    | split)

private theorem execLdp_presVm (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg)
    (addr : AddrMode) (s : State) : PresVm s (execLdp w signed rt1 rt2 addr s) := by
  delta execLdp; dsimp only []
  repeat' (first
    | with_reducible exact presVm_refl s
    | with_reducible refine presVm_advancePC ?_
    | with_reducible refine presVm_setStatus ?_
    | with_reducible refine presVm_writeReg ?_
    | with_reducible refine presVm_writeReg64 ?_
    | with_reducible refine presVm_ite ?_ ?_
    | split)

private theorem execStp_presVm (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    PresVm s (execStp w rt1 rt2 addr s) := by
  delta execStp; dsimp only []
  repeat' (first
    | with_reducible exact presVm_refl s
    | with_reducible refine presVm_advancePC ?_
    | with_reducible refine presVm_setStatus ?_
    | with_reducible refine presVm_writeReg64 ?_
    | with_reducible refine presVm_setMem ?_ ?_
    | with_reducible refine presVm_storeMem ?_ ?_
    | with_reducible refine memPresVm_writeSized ?_
    | with_reducible refine memPresVm_write32 ?_
    | with_reducible refine memPresVm_write64 ?_
    | with_reducible exact memPresVm_refl _
    | with_reducible refine presVm_ite ?_ ?_
    | split)

private theorem execInstPure_presVm (inst : Instr) (s : State) :
    PresVm s (execInstPure inst s) := by
  cases inst
  case sve op => exact execSveInst_presVm op s
  case ldr w sz signed rt addr => exact execLdr_presVm w sz signed rt addr s
  case ldrLit w signed rt offset =>
    exact execLdrLit_presVm w (if signed then .W32 else (w : MemWidth)) signed rt offset s
  case ldp w signed rt1 rt2 addr => exact execLdp_presVm w signed rt1 rt2 addr s
  case ldnp sz rn rt1 rt2 offset =>
    exact execLdp_presVm (match sz with | .X64 => .W64 | _ => .W32) false rt1 rt2 (.Offset rn offset) s
  case str sz rt addr => exact execStr_presVm sz rt addr s
  case stp w rt1 rt2 addr => exact execStp_presVm w rt1 rt2 addr s
  case stnp sz rn rt1 rt2 offset =>
    exact execStp_presVm (match sz with | .X64 => .W64 | _ => .W32) rt1 rt2 (.Offset rn offset) s
  case barrier crm op2 =>
    delta execInstPure; dsimp only []
    refine presVm_ite (presVm_of_mem_os rfl rfl)
      (presVm_ite (presVm_of_mem_os rfl rfl) (presVm_ite (presVm_of_mem_os rfl rfl) (presVm_refl s)))
  case dcCvau rt =>
    delta execInstPure; dsimp only []
    exact presVm_ite (presVm_setStatus (presVm_refl s)) (presVm_of_mem_os rfl rfl)
  case icIvau rt =>
    delta execInstPure; dsimp only []
    exact presVm_ite (presVm_setStatus (presVm_refl s)) (presVm_of_mem_os rfl rfl)
  case addSubImm w op rd rn imm12 shift12 =>
    delta execInstPure execAddSubImm; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_writeReg (presVm_refl s)))
            | exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case addSubExt w op rd rn rm ext amount =>
    delta execInstPure execAddSubExt; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_writeReg (presVm_refl s)))
            | exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case addSubShift w op rd rn rm shift amount =>
    delta execInstPure execAddSubShift; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_writeReg (presVm_refl s)))
            | exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case addSubCarry w op rd rn rm =>
    delta execInstPure execAddSubCarry; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_writeReg (presVm_refl s)))
            | exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case logicalImm w op rd rn mask =>
    delta execInstPure execLogicalImm; dsimp only []
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_writeReg (presVm_refl s)))
            | exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case logicalShift w op rd rn rm shift amount =>
    delta execInstPure execLogicalShift; dsimp only []
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_writeReg (presVm_refl s)))
            | exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case moveWide w op rd imm16 hw =>
    exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case bitfield w op rd rn immr imms =>
    exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case condSelect w op rd rn rm cond =>
    exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case dataProc1 w op rd rn =>
    exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case dataProc2 w op rd rn rm =>
    exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case dataProc3 w op rd rn rm ra =>
    exact presVm_advancePC (presVm_writeReg (presVm_refl s))
  case condCompareReg w isSub rn rm nzcv cond =>
    delta execInstPure execCondCompare; dsimp only []
    refine presVm_ite ?_ (presVm_advancePC (presVm_setPState (presVm_refl s)))
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_refl s))
            | exact presVm_advancePC (presVm_refl s)
  case condCompareImm w isSub rn imm5 nzcv cond =>
    delta execInstPure execCondCompare; dsimp only []
    refine presVm_ite ?_ (presVm_advancePC (presVm_setPState (presVm_refl s)))
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;>
      first | exact presVm_advancePC (presVm_setPState (presVm_refl s))
            | exact presVm_advancePC (presVm_refl s)
  case simdThreeSame q u size rm opcode rn rd =>
    delta execInstPure; dsimp only []
    refine presVm_ite ?_ ?_
    · cases u <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
        first | omega | exact presVm_refl s | exact presVm_applySimdSatResult (presVm_refl s)
    · repeat' (first
        | with_reducible refine presVm_ite ?_ ?_
        | with_reducible refine presVm_applySimdSatResult (presVm_refl s)
        | with_reducible refine presVm_advancePC (presVm_writeVReg128 (presVm_refl s)))
  case simdElem op =>
    delta execInstPure; dsimp only []
    split
    · exact presVm_setStatus (presVm_refl s)
    · exact presVm_ite (presVm_setStatus (presVm_refl s)) (presVm_applySimdSatResult (presVm_refl s))
  case simdScalar op =>
    delta execInstPure; dsimp only []
    exact presVm_ite (presVm_setStatus (presVm_refl s)) (presVm_applySimdSatResult (presVm_refl s))
  all_goals
    delta execInstPure; dsimp only []
    repeat' (first
      | with_reducible exact presVm_refl s
      | with_reducible exact presVm_simdLoadRegs _ _ _ _ _ s
      | with_reducible exact presVm_simdLoadRegsUntag _ _ _ _ _ _ s
      | with_reducible refine presVm_advancePC ?_
      | with_reducible refine presVm_setPC ?_
      | with_reducible refine presVm_setStatus ?_
      | with_reducible refine presVm_setPState ?_
      | with_reducible refine presVm_setFpsr ?_
      | with_reducible refine presVm_setFpcr ?_
      | with_reducible refine presVm_orFpsr ?_
      | with_reducible refine presVm_setDit ?_
      | with_reducible refine presVm_stepExclOracle ?_
      | with_reducible refine presVm_writeReg ?_
      | with_reducible refine presVm_writeReg64 ?_
      | with_reducible refine presVm_writeReg32 ?_
      | with_reducible refine presVm_writeVReg128 ?_
      | with_reducible refine presVm_writeVReg64 ?_
      | with_reducible refine presVm_writeVReg32 ?_
      | with_reducible refine presVm_applySimdResult ?_
      | with_reducible refine presVm_applySimdSatResult ?_
      | with_reducible refine presVm_ite ?_ ?_
      | with_reducible refine presVm_cond ?_ ?_
      | with_reducible refine presVm_setMem ?_ ?_
      | with_reducible refine presVm_storeMem ?_ ?_
      | with_reducible exact memPresVm_refl _
      | with_reducible exact memPresVm_stepExclOracle s
      | with_reducible refine memPresVm_write8 ?_
      | with_reducible refine memPresVm_write16 ?_
      | with_reducible refine memPresVm_write32 ?_
      | with_reducible refine memPresVm_write64 ?_
      | with_reducible refine memPresVm_write128 ?_
      | with_reducible refine memPresVm_writeSized ?_
      | with_reducible refine memPresVm_writeSimdSized ?_
      | with_reducible refine memPresVm_simdStoreRegs ?_
      | with_reducible refine memPresVm_simdStoreRegsUntag ?_
      | with_reducible exact presVm_of_mem_os rfl rfl
      | split)

/-- Every non-`SVC #0` AArch64 instruction preserves `AllocVmPub` identically (`perm`, `isAnon`,
    and all `LinuxOsState` fields are unchanged). -/
theorem execInstPure_allocVmPub (inst : Instr) (s : State) :
    AllocVmPub.ofState (execInstPure inst s) = AllocVmPub.ofState s := by
  obtain ⟨⟨hp, ha⟩, ho⟩ := execInstPure_presVm inst s
  unfold AllocVmPub.ofState AllocVmPub.ofMemOs
  simp only [ho]
  congr 1
  · exact funext hp
  · exact funext ha

/-- Every non-`SVC #0` instruction preserves `os` identically (hence `SigStateInvState`). -/
theorem execInstPure_os_eq (inst : Instr) (s : State) :
    (execInstPure inst s).os = s.os :=
  (execInstPure_presVm inst s).2

/-- Every non-`SVC #0` instruction preserves `UserVaMappedMem`. -/
theorem execInstPure_userVaMappedMem (inst : Instr) {s : State}
    (hva : UserVaMappedMem s.mem) :
    UserVaMappedMem (execInstPure inst s).mem := fun a hm => by
  have hp := (execInstPure_presVm inst s).1.1 a
  rw [hp] at hm
  exact hva a hm

/-- Every non-`SVC #0` instruction preserves `SigStateInvState`. -/
theorem execInstPure_sigStateInvState (inst : Instr) {s : State}
    (hsig : SigStateInvState s) :
    SigStateInvState (execInstPure inst s) := by
  have ho := execInstPure_os_eq inst s
  simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, ho] using hsig

/-- `Mem.writeBytes` preserves `AllocVmPub` identically (used by `SYS_getrandom`). -/
theorem writeBytes_allocVmPub (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (bs : List (BitVec 8)) :
    AllocVmPub.ofMemOs (m.writeBytes addr bs) os = AllocVmPub.ofMemOs m os := by
  unfold AllocVmPub.ofMemOs
  congr 1
  · exact funext (writeBytes_perm_eq m addr bs)
  · exact funext (writeBytes_isAnon_eq m addr bs)

/-! ## 2. `AllocVmPub` Congruence & Syscall Step Specifications -/

private theorem wrapSvcState_eq_of_keepsFrozen' {s sRaw : State}
    (hf : KeepsFrozen s.mem sRaw.mem) (htp : sRaw.tpidrEl0 = s.tpidrEl0 := by rfl)
    (hic : sRaw.icache = s.icache := by rfl)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    wrapSvcState s sRaw = { sRaw with exclMon := none } := by
  unfold wrapSvcState
  cases sRaw
  dsimp only [] at htp hic hcpu ⊢
  congr 1
  · apply Mem.ext
    funext a
    by_cases hfr : (s.mem.perm a).frozen = true
    · simp only [hfr, ↓reduceIte]
      exact (hf a hfr).symm
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
  · exact htp.symm
  · exact hcpu.symm
  · funext a
    rw [hic]
    cases (s.mem.perm a).frozen <;> cases s.icache a <;> rfl

private theorem mapZero_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.mapZero base len) := by
  intro a hfr
  have hmap : (m.perm a).mapped = true := by
    cases hp : m.perm a with
    | none => rw [hp] at hfr; cases hfr
    | some p => rfl
  unfold Mem.mapZero
  simp [hmap]

private theorem setPermNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) :
    KeepsFrozen m (m.setPermNonFrozen base len p) := by
  intro a hfr
  unfold Mem.setPermNonFrozen
  simp [hfr]

private theorem unmapNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.unmapNonFrozen base len) := by
  intro a hfr
  unfold Mem.unmapNonFrozen
  simp [hfr]

private theorem remapRw_keepsFrozen (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    KeepsFrozen m (m.remapRw oldBase oldSize newBase newSize) := by
  intro a hfr
  unfold Mem.remapRw
  simp [hfr]

private theorem writeBytes_keepsFrozen_of_canWrite {m : Memory} {addr : BitVec 64}
    {bs : List (BitVec 8)} (hcw : m.canWrite addr bs.length = true) :
    KeepsFrozen m (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact keepsFrozen_refl m
  | cons b rest ih =>
    simp only [List.length_cons, Mem.canWrite, Mem.allPerm, Bool.and_eq_true, Bool.not_eq_true'] at hcw
    have hnf : (m.perm addr).frozen = false := by
      cases hp : m.perm addr with
      | none => rfl
      | some p => rw [hp] at hcw; simp [Option.frozen, Perm.frozen, hcw.1.1]
    have hk1 : KeepsFrozen m (m.write8 addr b) := AtomSep.LinuxMem.write8_keepsFrozen b hnf
    have hcw' : (m.write8 addr b).canWrite (addr + 1#64) rest.length = true := by
      have hp : ∀ x, (m.write8 addr b).perm x = m.perm x := AtomSep.LinuxMem.write8_perm m addr b
      unfold Mem.canWrite
      rw [allPerm_congr_perm hp]
      exact hcw.2
    exact keepsFrozen_trans hk1 (ih hcw')

private theorem bv64_toNat_lt_of_sub_lt {base a : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT) (hlt : (a - base).toNat < len) :
    a.toNat < USER_VA_LIMIT := by
  have hba : base.toNat + (a - base).toNat < 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  have ha_eq : a.toNat = base.toNat + (a - base).toNat := by
    have h := congrArg BitVec.toNat (show a = base + (a - base) by bv_omega)
    rwa [BitVec.toNat_add, Nat.mod_eq_of_lt hba] at h
  omega

private theorem mapZero_userVaMapped {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : UserVaMappedMem m) (hlim : base.toNat + len ≤ USER_VA_LIMIT) :
    UserVaMappedMem (m.mapZero base len) := fun a hm => by
  rw [mapZero_perm] at hm
  split at hm
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact bv64_toNat_lt_of_sub_lt hlim hc.1
  · exact hva a hm

private theorem setPermNonFrozen_userVaMapped {m : Memory} {base : BitVec 64} {len : Nat} {p : Perm}
    (hva : UserVaMappedMem m) :
    UserVaMappedMem (m.setPermNonFrozen base len p) := fun a hm => by
  rw [setPermNonFrozen_perm] at hm
  split at hm
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact hva a hc.1.2
  · exact hva a hm

private theorem unmapNonFrozen_userVaMapped {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : UserVaMappedMem m) :
    UserVaMappedMem (m.unmapNonFrozen base len) := fun a hm => by
  rw [unmapNonFrozen_perm] at hm
  split at hm
  · cases hm
  · exact hva a hm

private theorem remapRw_userVaMapped {m : Memory} {oldBase newBase : BitVec 64}
    {oldSize newSize : Nat}
    (hva : UserVaMappedMem m) (hlim : newBase.toNat + newSize ≤ USER_VA_LIMIT) :
    UserVaMappedMem (m.remapRw oldBase oldSize newBase newSize) := fun a hm => by
  rw [remapRw_perm] at hm
  split at hm
  · exact hva a hm
  · split at hm
    · next hlt => exact bv64_toNat_lt_of_sub_lt hlim hlt
    · split at hm
      · cases hm
      · exact hva a hm

private theorem writeBytes_userVaMapped {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hva : UserVaMappedMem m) :
    UserVaMappedMem (m.writeBytes addr bs) := fun a hm => by
  rw [writeBytes_perm_eq] at hm
  exact hva a hm

private theorem fetchMem_of_fetchState_some_alloc {prog : Program} {s : State} {inst : Instr}
    (h : prog.fetchState s = some inst) : prog.fetchMem s.mem s.pc = some inst := by
  unfold CpuProgram.fetchState at h
  split at h
  · cases h
  · exact h

private theorem stepEffects_svc0_eq {s s' : State}
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16)) :
    Arm64.stepEffects Program.pureMem s s' = .pc s.pc :: linuxSvcEffects s s' := by
  have hbase : instEffectsBase s s' (.system false 0#16) = linuxSvcEffects s s' := rfl
  have hcov : isDitCovered (.system false 0#16) = true := rfl
  have hnd : nonDitDataVals s s' (.system false 0#16) (linuxSvcEffects s s') = [] := rfl
  have hie : instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
    delta instEffects; dsimp only []
    rw [hbase, hcov, Bool.and_true]
    cases s.dit with
    | false => rw [hnd]; rfl
    | true => rfl
  delta Arm64.stepEffects
  rw [hfetch]; dsimp only []
  rw [hie]

private def withX8 (s : State) (v : BitVec 64) : State :=
  { s with regs := { regs := fun i => match i == 8#5 with | true => v | false => s.regs.regs i } }

private theorem withX8_eq_self {s : State} {v : BitVec 64}
    (hx8 : s.readReg64 Reg.x8 = v) : withX8 s v = s := by
  cases s with
  | mk regs sp pc pstate vregs fpcr fpsr tpidr dit icache excl sve mem status os =>
    cases regs with
    | mk rf =>
      unfold withX8
      congr 2
      funext i
      cases h : (i == 8#5)
      · rfl
      · have hi : i = 8#5 := eq_of_beq h
        subst hi
        exact hx8.symm

private def withStatus (s : State) (st : ExecStatus) : State :=
  { s with status := st }

private theorem withStatus_eq_self {s : State} {st : ExecStatus}
    (hst : s.status = st) : withStatus s st = s := by
  cases s; cases hst; rfl

private theorem linuxSvcEffects_running_munmap {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_MUNMAP) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      [.svcObs SYS_MUNMAP [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_mremap {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_MREMAP) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      let a3 := s.readReg64 Reg.x3
      let a4' := if (a3 &&& 2#64) != 0#64 then s.readReg64 Reg.x4 else 0#64
      [.svcObs SYS_MREMAP [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2,
        a3, a4', s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_mmap {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_MMAP) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      let a3 := s.readReg64 Reg.x3
      let a4' := if (a3 &&& 0x20#64) == 0#64 then s.readReg64 Reg.x4 else 0#64
      [.svcObs SYS_MMAP [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2,
        a3, a4', s.readReg64 Reg.x5, s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_getrandom {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_GETRANDOM) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      let ret := s'.readReg64 Reg.x0
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite (s.readReg64 Reg.x0) ret.toNat] else []
      .svcObs SYS_GETRANDOM [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
        memEv ++ [.syscall (.getrandom (s.readReg64 Reg.x1).toNat (s.readReg32 Reg.x2) ret)] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem model_stepEffects_svc_of_no_nonDit (model : LeakageModel) {s s' : State}
    {effs : List Effect}
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hraw : Arm64.stepEffects Program.pureMem s s' = effs)
    (hno : effs.filter isNotNonDit = effs := by rfl) :
    model.stepEffects Program.pureMem s s' = effs := by
  cases model with
  | armFeatDit _ => exact hraw
  | armFeatDitPlusFmov _ =>
    simp only [LeakageModel.stepEffects, isBitwiseFmovAt, hfetch, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hraw]
  | classicCt =>
    simp only [LeakageModel.stepEffects, hraw, hno]

private theorem allocTable_find_mmap :
    Syscall.allocTable.find? (fun p => p.1 == SYS_MMAP) = some (SYS_MMAP, Arm64.execMmapRel) := rfl

private theorem allocTable_find_mremap :
    Syscall.allocTable.find? (fun p => p.1 == SYS_MREMAP) = some (SYS_MREMAP, Arm64.execMremapRel) := rfl

private theorem allocTable_find_munmap :
    Syscall.allocTable.find? (fun p => p.1 == SYS_MUNMAP) =
      some (SYS_MUNMAP, SvcRel.ofFn Arm64.execMunmap) := rfl

private theorem allocRandTable_find_getrandom :
    Syscall.allocRandTable.find? (fun p => p.1 == SYS_GETRANDOM) =
      some (SYS_GETRANDOM, Arm64.execGetrandomRel) := rfl

private theorem syscall_alloc_mmap_iff {s sRaw : State}
    (hnr : s.readReg64 .x8 = SYS_MMAP) :
    Syscall.alloc s sRaw ↔
      AsmCore.execMmapRel arm64Abi (arm64Args s) s.mem s.os
        (fun r => sRaw = Arm64.applySyscallResult s r) := by
  unfold Syscall.alloc Syscall.dispatch
  rw [hnr, allocTable_find_mmap]
  rfl

private theorem syscall_alloc_mremap_iff {s sRaw : State}
    (hnr : s.readReg64 .x8 = SYS_MREMAP) :
    Syscall.alloc s sRaw ↔
      AsmCore.execMremapRel arm64Abi (arm64Args s) s.mem s.os
        (fun r => sRaw = Arm64.applySyscallResult s r) := by
  unfold Syscall.alloc Syscall.dispatch
  rw [hnr, allocTable_find_mremap]
  rfl

private theorem syscall_alloc_munmap_iff {s sRaw : State}
    (hnr : s.readReg64 .x8 = SYS_MUNMAP) :
    Syscall.alloc s sRaw ↔
      sRaw = Arm64.applySyscallResult s (AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os) := by
  unfold Syscall.alloc Syscall.dispatch
  rw [hnr, allocTable_find_munmap]
  rfl

private theorem syscall_allocRand_getrandom_iff {s sRaw : State}
    (hnr : s.readReg64 .x8 = SYS_GETRANDOM) :
    Syscall.allocRand s sRaw ↔
      AsmCore.execGetrandomRel arm64Abi (arm64Args s) s.mem s.os
        (fun r => sRaw = Arm64.applySyscallResult s r) := by
  unfold Syscall.allocRand Syscall.dispatch
  rw [hnr, allocRandTable_find_getrandom]
  rfl

private theorem step_pureWithSvc_of_svc_handler {rel : Syscall.SyscallRel} {s sRaw : State}
    (hrun : s.status = .Running)
    (hfetch : (Program.pureWithSvc rel).fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none)
    (hrel : rel s sRaw) :
    ∃ s', Step (Program.pureWithSvc rel) s s' :=
  ⟨_, Step.exec_svc hrun hfetch hmov ⟨sRaw, s.sve, hrel, rfl, hmov, rfl⟩⟩

private theorem dispatch_alloc_iff_allocRand {s sRaw : State}
    (hne : s.readReg64 Reg.x8 ≠ SYS_GETRANDOM) :
    Syscall.alloc s sRaw ↔ Syscall.allocRand s sRaw := by
  unfold Syscall.alloc Syscall.allocRand Syscall.dispatch Syscall.allocRandTable Syscall.randomTable
    liftTable AsmCore.Syscall.randomTable
  rw [List.find?_append]
  cases Syscall.allocTable.find? (fun p => p.1 == s.readReg64 Reg.x8) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil,
      arm64RandomNrs]
    have hbf : (SYS_GETRANDOM == s.readReg64 Reg.x8) = false := beq_false_of_ne hne.symm
    rw [hbf]

private theorem step_alloc_iff_allocRand {s s' : State}
    (hne : Program.alloc.fetchState s = some (.system false 0#16) →
      s.readReg64 Reg.x8 ≠ SYS_GETRANDOM) :
    Step Program.alloc s s' ↔ Step Program.allocRand s s' := by
  constructor
  · intro h
    cases h with
    | exec hr hf hns hex => exact .exec hr hf hns hex
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
    | exec_svc hr hf hmp hsvc =>
      rcases hsvc with ⟨sRaw, sve', hall, hsve, hmp', rfl⟩
      exact .exec_svc hr hf hmp ⟨sRaw, sve', (dispatch_alloc_iff_allocRand (hne hf)).mp hall, hsve, hmp', rfl⟩
    | exec_svc_movprfx hr hf hmp => exact .exec_svc_movprfx hr hf hmp
  · intro h
    cases h with
    | exec hr hf hns hex => exact .exec hr hf hns hex
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
    | exec_svc hr hf hmp hsvc =>
      rcases hsvc with ⟨sRaw, sve', har, hsve, hmp', rfl⟩
      exact .exec_svc hr hf hmp ⟨sRaw, sve', (dispatch_alloc_iff_allocRand (hne hf)).mpr har, hsve, hmp', rfl⟩
    | exec_svc_movprfx hr hf hmp => exact .exec_svc_movprfx hr hf hmp

/-- Lift any `ModelStepReaches model EnvModel.linuxAlloc` derivation whose terminal predicate
    `done` excludes `.Exception` into `ModelStepReaches model EnvModel.linuxAllocRand`: any
    `SYS_getrandom` executed under `Program.alloc` would trap with `.Exception`, contradicting
    `done`, so every step taken along the derivation behaves identically under `Program.allocRand`. -/
theorem ModelStepReaches.linuxAlloc_to_linuxAllocRand
    {model : LeakageModel} {oracle : AllocOracle} {done : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (hnoEx : ∀ sf tr' msg, done sf tr' → sf.status ≠ .Exception msg)
    (h : ModelStepReaches model EnvModel.linuxAlloc oracle done s tr) :
    ModelStepReaches model EnvModel.linuxAllocRand oracle done s tr := by
  induction h with
  | here hd => exact .here hd
  | @step u tr hrun hprog hnext ih =>
    by_cases hgr : Program.alloc.fetchState u = some (.system false 0#16) ∧
        u.readReg64 Reg.x8 = SYS_GETRANDOM
    · exfalso
      obtain ⟨hfetch, hnr⟩ := hgr
      have htrap_rel : Syscall.alloc u (u.setStatus (.Exception "unmodeled syscall (svc)")) := by
        unfold Syscall.alloc Syscall.dispatch
        rw [hnr]
        have hnone : Syscall.allocTable.find? (fun p => p.1 == SYS_GETRANDOM) = none := rfl
        rw [hnone]
      have hnotAlloc : isAllocSvc Program.alloc u = false := by
        simp only [isAllocSvc, hfetch, hnr]
        have hfalse : (SYS_GETRANDOM == SYS_MMAP || SYS_GETRANDOM == SYS_MREMAP) = false := by decide
        rw [hfalse, Bool.and_false]
      cases hmp : u.sve.pendingMovprfx with
      | none =>
        have hstep_trap : Step Program.alloc u
            { wrapSvcState u (u.setStatus (.Exception "unmodeled syscall (svc)")) with sve := u.sve } :=
          .exec_svc hrun hfetch hmp ⟨_, u.sve, htrap_rel, rfl, hmp, rfl⟩
        have henv_trap : EnvModel.linuxAlloc.step oracle tr u
            { wrapSvcState u (u.setStatus (.Exception "unmodeled syscall (svc)")) with sve := u.sve } :=
          ⟨hstep_trap, fun ha => by rw [hnotAlloc] at ha; cases ha⟩
        cases hnext _ henv_trap with
        | here hd => exact hnoEx _ _ "unmodeled syscall (svc)" hd rfl
        | step hrun' _ _ => cases hrun'
      | some mp =>
        have hstep_trap : Step Program.alloc u
            (u.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) :=
          .exec_svc_movprfx hrun hfetch (by simp [hmp])
        have henv_trap : EnvModel.linuxAlloc.step oracle tr u
            (u.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) :=
          ⟨hstep_trap, fun ha => by rw [hnotAlloc] at ha; cases ha⟩
        cases hnext _ henv_trap with
        | here hd => exact hnoEx _ _ "CONSTRAINED UNPREDICTABLE MOVPRFX" hd rfl
        | step hrun' _ _ => cases hrun'
    · have hne : Program.alloc.fetchState u = some (.system false 0#16) →
          u.readReg64 Reg.x8 ≠ SYS_GETRANDOM := fun hf heq => hgr ⟨hf, heq⟩
      have hstep_iff : ∀ v, EnvModel.linuxAlloc.step oracle tr u v ↔
          EnvModel.linuxAllocRand.step oracle tr u v := fun v => by
        constructor
        · rintro ⟨hs, hm⟩; exact ⟨(step_alloc_iff_allocRand hne).mp hs, hm⟩
        · rintro ⟨hs, hm⟩; exact ⟨(step_alloc_iff_allocRand hne).mpr hs, hm⟩
      obtain ⟨u1, hu1⟩ := hprog
      refine .step hrun ⟨u1, (hstep_iff u1).mp hu1⟩ fun v hv => ?_
      exact ih v ((hstep_iff v).mpr hv)

private theorem machineRegs_ofState_applySyscall_retVal_sve (s : State) (m' : Memory)
    (os' : LinuxOsState) (ret : BitVec 64) (sve' : SveState) :
    MachineRegs.ofState { { Arm64.applySyscallResult s (SyscallResult.retVal m' os' ret) with exclMon := none } with sve := sve' } =
      { MachineRegs.ofState s with x0 := ret } := by
  have h : MachineRegs.ofState { { Arm64.applySyscallResult s (SyscallResult.retVal m' os' ret) with exclMon := none } with sve := sve' } =
      MachineRegs.ofState (s.writeReg64 .x0 ret) := rfl
  rw [h, MachineRegs.ofState_writeReg64]
  rfl

private theorem readReg64_x0_applySyscall_retVal_sve (s : State) (m' : Memory)
    (os' : LinuxOsState) (ret : BitVec 64) (sve' : SveState) :
    ({ { Arm64.applySyscallResult s (SyscallResult.retVal m' os' ret) with exclMon := none } with sve := sve' }).readReg64 .x0 = ret :=
  congrArg MachineRegs.x0 (machineRegs_ofState_applySyscall_retVal_sve s m' os' ret sve')

private theorem pageAlignUp_pos_of_pos {n : Nat} (h : 0 < n) : 0 < AsmCore.pageAlignUp n := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

/-- Public base address chosen by `oracle` for a non-fixed anonymous `SYS_mmap` query. -/
@[expose] def allocMmapBase (oracle : AllocOracle) (vm : AllocVmPub) (ct : List Effect)
    (a0 a1 prot flags : BitVec 64) : BitVec 64 :=
  AllocOutcome.casesOn (oracle (vm.mkQuery ct SYS_MMAP a0 a1 prot flags 0#64 0#64))
    (fun b => b) 0#64 0#64

/-- Public return value chosen by `oracle` for a `SYS_mremap(..., MREMAP_MAYMOVE)` query. -/
@[expose] def allocMremapRet (oracle : AllocOracle) (vm : AllocVmPub) (ct : List Effect)
    (oldBase oldLen newLen : BitVec 64) : BitVec 64 :=
  AllocOutcome.casesOn (oracle (vm.mkQuery ct SYS_MREMAP oldBase oldLen newLen MREMAP_MAYMOVE 0#64 0#64))
    (fun r => r) 0#64 0#64

/-- Public preconditions ensuring a non-fixed anonymous `SYS_mmap` (`PROT_RW` or `PROT_NONE`)
    cannot fail with `-ENOMEM`, `-EINVAL`, `.OutOfMemory`, or `.Exception`. -/
@[expose] def MmapAnonReady (vm : AllocVmPub) (len : BitVec 64) (prot flags : BitVec 64) : Prop :=
  0 < len.toNat ∧
  (prot = MMAP_PROT_RW ∨ prot = MMAP_PROT_NONE) ∧
  (flags = MMAP_FLAGS_PRIVATE_ANON ∨ flags = MMAP_FLAGS_PRIVATE_ANON_STACK) ∧
  let size := AsmCore.pageAlignUp len.toNat
  vm.rlimitAsExceeded size = false ∧
  (prot = MMAP_PROT_RW → vm.rlimitDataExceeded size = false ∧ size ≤ vm.physMemAvail) ∧
  (∃ b : BitVec 64, ValidMmapAddr vm.toMem b size)

private theorem execMmapAt_rw_eq {m : Memory} {os : LinuxOsState} {base : BitVec 64} {size : Nat}
    (hpos : 0 < size) (has : os.rlimitAsExceeded size = false)
    (hdata : os.rlimitDataExceeded size = false) (hphys : size ≤ os.physMemAvail) :
    AsmCore.execMmapAt m os base size MMAP_PROT_RW =
      SyscallResult.retVal (m.mapZero base size)
        (((os.setPhysMemAvail (os.physMemAvail - size)).setVmAccounting
          (os.totalVm + size) (os.dataVm + size)).clearStackRange base size)
        base := by
  unfold AsmCore.execMmapAt
  have hp_ne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hp_ne_ro : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
  simp [hp_ne, hp_ne_ro, hpos, has, hdata, hphys]

private theorem execMmapAt_protNone_eq {m : Memory} {os : LinuxOsState} {base : BitVec 64} {size : Nat}
    (hpos : 0 < size) (has : os.rlimitAsExceeded size = false) :
    AsmCore.execMmapAt m os base size MMAP_PROT_NONE =
      SyscallResult.retVal ((m.mapZero base size).setPermNonFrozen base size Perm.protNone)
        ((os.setVmAccounting (os.totalVm + size) os.dataVm).clearStackRange base size)
        base := by
  unfold AsmCore.execMmapAt
  simp [hpos, has]

private theorem execMmapAt_allocVmPub {s : State} {vm : AllocVmPub} {base : BitVec 64} {size : Nat}
    {prot : BitVec 64}
    (hvm : AllocVmPub.ofState s = vm) (hpos : 0 < size)
    (hprot : prot = MMAP_PROT_RW ∨ prot = MMAP_PROT_NONE)
    (has : vm.rlimitAsExceeded size = false)
    (hrw : prot = MMAP_PROT_RW → vm.rlimitDataExceeded size = false ∧ size ≤ vm.physMemAvail) :
    let r := AsmCore.execMmapAt s.mem s.os base size prot
    AllocVmPub.ofMemOs r.mem r.os = vm.afterMmapAnon base size prot := by
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hvm]; exact has
  have has_v : vm.toOs.rlimitAsExceeded size = false := has
  have hphys_eq : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hvm
  rcases hprot with rfl | rfl
  · obtain ⟨hdata, hphys⟩ := hrw rfl
    have hdata_s : s.os.rlimitDataExceeded size = false := by
      rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
    have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
    simp only [AllocVmPub.afterMmapAnon,
      execMmapAt_rw_eq hpos has_s hdata_s hphys_s,
      execMmapAt_rw_eq hpos has_v hdata hphys]
    have hperm_eq : (s.mem.mapZero base size).perm = (vm.toMem.mapZero base size).perm := by
      funext a; simp only [mapZero_perm, AllocVmPub.toMem_perm_of_state hvm]
    have hanon_eq : (s.mem.mapZero base size).isAnon = (vm.toMem.mapZero base size).isAnon := by
      funext a; simp only [mapZero_isAnon, AllocVmPub.toMem_perm_of_state hvm,
        AllocVmPub.toMem_isAnon_of_state hvm]
    unfold AllocVmPub.ofMemOs LinuxOsState.setPhysMemAvail LinuxOsState.setVmAccounting
      AsmCore.LinuxOsState.clearStackRange AllocVmPub.toOs
    dsimp only [SyscallResult.retVal]
    rw [hperm_eq, hanon_eq]
    subst hvm; rfl
  · simp only [AllocVmPub.afterMmapAnon,
      execMmapAt_protNone_eq hpos has_s,
      execMmapAt_protNone_eq hpos has_v]
    have hperm_eq : ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone).perm =
        ((vm.toMem.mapZero base size).setPermNonFrozen base size Perm.protNone).perm := by
      funext a; simp only [setPermNonFrozen_perm, mapZero_perm, AllocVmPub.toMem_perm_of_state hvm]
    have hanon_eq : ((s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone).isAnon =
        ((vm.toMem.mapZero base size).setPermNonFrozen base size Perm.protNone).isAnon := by
      funext a; simp only [setPermNonFrozen_isAnon, mapZero_isAnon,
        AllocVmPub.toMem_perm_of_state hvm, AllocVmPub.toMem_isAnon_of_state hvm]
    unfold AllocVmPub.ofMemOs LinuxOsState.setVmAccounting
      AsmCore.LinuxOsState.clearStackRange AllocVmPub.toOs
    dsimp only [SyscallResult.retVal]
    rw [hperm_eq, hanon_eq]
    subst hvm; rfl

/-- Oracle resolution and step specification for a non-fixed anonymous `SYS_mmap` (`222`,
    `PROT_RW` or `PROT_NONE`): under any valid `AllocOracle`, `oracle` deterministically selects
    a public `base := allocMmapBase oracle vm ct a0 a1 prot flags` with
    `ValidMmapAddr vm.toMem base size`, and every `EnvModel.linuxAlloc` transition
    uniquely realizes `execMmapAt s.mem s.os base size prot`. -/
theorem allocOracle_mmap_anon_spec (model : LeakageModel) {oracle : AllocOracle}
    (horacle : oracle.Valid) {s : State} {tr ct : List Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hct : ctTrace? tr = some ct)
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .x8 = SYS_MMAP)
    (hoff0 : s.readReg64 .x5 = 0#64)
    (hready : MmapAnonReady vm (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x3))
    (hmov : s.sve.pendingMovprfx = none := by rfl) :
    let a0 := s.readReg64 .x0
    let a1 := s.readReg64 .x1
    let prot := s.readReg64 .x2
    let flags := s.readReg64 .x3
    let size := AsmCore.pageAlignUp a1.toNat
    let base := allocMmapBase oracle vm ct a0 a1 prot flags
    let r := AsmCore.execMmapAt s.mem s.os base size prot
    oracle (AllocQuery.ofState tr s) = .ret base ∧
    ValidMmapAddr vm.toMem base size ∧
    (∃ s', EnvModel.linuxAlloc.step oracle tr s s') ∧
    (∀ s', EnvModel.linuxAlloc.step oracle tr s s' →
      s'.mem = r.mem ∧
      s'.os = r.os ∧
      s'.status = .Running ∧
      s'.pc = s.pc + 4#64 ∧
      MachineRegs.ofState s' = { MachineRegs.ofState s with x0 := base } ∧
      s'.dit = s.dit ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.exclFails = s.exclFails ∧
      AllocVmPub.ofState s' = vm.afterMmapAnon base size prot ∧
      KeepsFrozen s.mem s'.mem ∧
      model.stepEffects Program.pureMem s s' =
        [.pc s.pc, .svcObs SYS_MMAP [a0, a1, prot, flags, 0#64, 0#64, base]]) := by
  intro a0 a1 prot flags size base r
  obtain ⟨hlen_pos, hprot, hflags, has, hrw, ⟨bEx, hbEx⟩⟩ := hready
  have hphys_eq : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hvm
  have hsize_pos : 0 < size := pageAlignUp_pos_of_pos hlen_pos
  have hflags_anon : ((flags &&& 0x20#64) == 0#64) = false := by
    dsimp only [flags]
    rcases hflags with h | h <;> rw [h] <;> decide
  have hq_eq : AllocQuery.ofState tr s = vm.mkQuery ct SYS_MMAP a0 a1 prot flags 0#64 0#64 := by
    rw [allocQuery_ofState_eq_mkQuery hct hvm, hnr, hoff0]
    have hne_mr : (SYS_MMAP == SYS_MREMAP) = false := by decide
    simp only [AllocVmPub.mkQuery, a0, a1, prot, flags, hflags_anon, hne_mr, Bool.and_false,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hfetch_a : Program.alloc.fetchState s = some (.system false 0#16) := hfetch
  have halloc : isAllocSvc Program.alloc s = true := by
    simp [isAllocSvc, hfetch_a, hnr, hmov]
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hvm]; exact has
  have hstep_char : ∀ s', Step Program.alloc s s' →
      ∃ b sve', ValidMmapAddr s.mem b size ∧
        s' = { { Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os b size prot) with exclMon := none } with sve := sve' } ∧
        s'.status = .Running ∧ s'.readReg64 .x0 = b := by
    intro s' hs'
    cases hs' with
    | exec _ hfetch' hnsvc _ => rw [hfetch_a] at hfetch'; cases hfetch'; exact absurd rfl hnsvc
    | halt_unmapped _ hfetch' => rw [hfetch_a] at hfetch'; cases hfetch'
    | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
    | exec_svc _ hfetch' _ hsvc =>
      rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
      have hrel := (syscall_alloc_mmap_iff hnr).mp hstd
      unfold AsmCore.execMmapRel at hrel
      dsimp only [arm64Args, arm64Abi] at hrel
      have hc1 : ((s.readReg64 .x2 != MMAP_PROT_RW && s.readReg64 .x2 != MMAP_PROT_NONE &&
            s.readReg64 .x2 != MMAP_PROT_READ) ||
          !AsmCore.mmapFlagsSupported (s.readReg64 .x3) ||
          s.readReg64 .x5 != 0#64) = false := by
        rw [hoff0]
        rcases hprot with h1 | h1 <;> rcases hflags with h2 | h2 <;> rw [h1, h2] <;> decide
      have hlen_ne : ((s.readReg64 .x1).toNat == 0) = false := beq_false_of_ne (by omega)
      have hlen_le_nat : (s.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE := by
        have h1 : (s.readReg64 .x1).toNat ≤ AsmCore.pageAlignUp (s.readReg64 .x1).toNat := by
          unfold AsmCore.pageAlignUp PAGE_SIZE; omega
        have h2 : AsmCore.pageAlignUp (s.readReg64 .x1).toNat ≤ USER_VA_LIMIT := by
          have := hbEx.2.2.2.2.1; omega
        have h3 : USER_VA_LIMIT ≤ 2 ^ 64 - PAGE_SIZE := by decide
        omega
      have hnr_ne : ((s.readReg64 .x3 &&& MAP_FIXED_NOREPLACE) != 0#64) = false := by
        rcases hflags with h | h <;> rw [h] <;> decide
      have hfix_ne : ((s.readReg64 .x3 &&& MAP_FIXED) != 0#64) = false := by
        rcases hflags with h | h <;> rw [h] <;> decide
      have hvalim_eq : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
      simp only [hc1, hlen_ne, hlen_le_nat, decide_true, Bool.not_true, hnr_ne, hfix_ne,
        hvalim_eq, Bool.false_eq_true, ↓reduceIte] at hrel
      rcases hrel with ⟨b, hb, hsRaw⟩ | ⟨hno, _⟩
      · have hkf : KeepsFrozen s.mem (AsmCore.execMmapAt s.mem s.os b size prot).mem := by
          dsimp only [prot]
          rcases hprot with hp | hp
          · obtain ⟨hdata, hphys⟩ := hrw hp
            have hdata_s : s.os.rlimitDataExceeded size = false := by
              rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
            have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
            rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]
            exact mapZero_keepsFrozen s.mem b size
          · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]
            exact keepsFrozen_trans (mapZero_keepsFrozen s.mem b size)
              (setPermNonFrozen_keepsFrozen _ b size Perm.protNone)
        have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
          wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw]; exact hkf) (by rw [hsRaw]) (by rw [hsRaw])
            (by rw [hsRaw])
        have hres_run_ret : (AsmCore.execMmapAt s.mem s.os b size prot).status = .Running ∧
            (AsmCore.execMmapAt s.mem s.os b size prot).ret = b ∧
            (AsmCore.execMmapAt s.mem s.os b size prot).writeRet = true := by
          dsimp only [prot]
          rcases hprot with hp | hp
          · obtain ⟨hdata, hphys⟩ := hrw hp
            have hdata_s : s.os.rlimitDataExceeded size = false := by
              rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
            have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
            rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; exact ⟨rfl, rfl, rfl⟩
          · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]; exact ⟨rfl, rfl, rfl⟩
        refine ⟨b, sve', hb, by rw [hwrap, hsRaw], ?_, ?_⟩
        · rw [hwrap, hsRaw]; dsimp only [Arm64.applySyscallResult]; rw [hres_run_ret.1]; exact hrun
        · rw [hwrap, hsRaw]
          have hreg_eq : MachineRegs.ofState { { Arm64.applySyscallResult s (AsmCore.execMmapAt s.mem s.os b size prot) with exclMon := none } with sve := sve' } =
              MachineRegs.ofState (s.writeReg64 .x0 b) := by
            dsimp only [Arm64.applySyscallResult]
            rw [hres_run_ret.2.2, hres_run_ret.2.1]
            rfl
          exact congrArg MachineRegs.x0 (hreg_eq.trans (MachineRegs.ofState_writeReg64 ..))
      · exact False.elim (hno ⟨bEx, (validMmapAddr_toMem_iff hvm).mp hbEx⟩)
  obtain ⟨sW, hsW_step, hsW_match⟩ := horacle tr s hrun halloc
  obtain ⟨bW, sveW, hbW, hsW_eq, hsW_run, hsW_x0⟩ := hstep_char sW hsW_step
  have hor_ret : oracle (AllocQuery.ofState tr s) = .ret bW := by
    cases ho : oracle (AllocQuery.ofState tr s) with
    | ret x0 =>
      rw [ho] at hsW_match
      exact congrArg AllocOutcome.ret (hsW_x0.symm.trans hsW_match.2).symm
    | oom => rw [ho] at hsW_match; dsimp only [AllocOutcome.Matches] at hsW_match; rw [hsW_run] at hsW_match; cases hsW_match
    | trap => rw [ho] at hsW_match; dsimp only [AllocOutcome.Matches] at hsW_match; rcases hsW_match with ⟨_, h⟩; rw [hsW_run] at h; cases h
  have hbase_eq : base = bW := by
    dsimp only [base, allocMmapBase]
    rw [← hq_eq, hor_ret]
  have hb_valid_vm : ValidMmapAddr vm.toMem base size := by
    rw [hbase_eq]; exact (validMmapAddr_toMem_iff hvm).mpr hbW
  have hbase_ret : oracle (AllocQuery.ofState tr s) = .ret base := hbase_eq ▸ hor_ret
  refine ⟨hbase_ret, hb_valid_vm, ⟨sW, hsW_step, fun _ => hsW_match⟩, fun s' ⟨hs'_step, hs'_match⟩ => ?_⟩
  obtain ⟨b', sve', hb', hs'_eq, hs'_run, hs'_x0⟩ := hstep_char s' hs'_step
  have hmatch' := hs'_match halloc
  rw [hbase_ret] at hmatch'
  have hb'_eq : b' = base := hs'_x0.symm.trans hmatch'.2
  subst hb'_eq
  have hres_run_ret : r.status = .Running ∧ r.ret = base := by
    dsimp only [r, prot]
    rcases hprot with hp | hp
    · obtain ⟨hdata, hphys⟩ := hrw hp
      have hdata_s : s.os.rlimitDataExceeded size = false := by
        rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
      have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
      rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; exact ⟨rfl, rfl⟩
    · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]; exact ⟨rfl, rfl⟩
  have hkf : KeepsFrozen s.mem r.mem := by
    dsimp only [r, prot]
    rcases hprot with hp | hp
    · obtain ⟨hdata, hphys⟩ := hrw hp
      have hdata_s : s.os.rlimitDataExceeded size = false := by
        rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
      have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
      rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]
      exact mapZero_keepsFrozen s.mem base size
    · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]
      exact keepsFrozen_trans (mapZero_keepsFrozen s.mem base size)
        (setPermNonFrozen_keepsFrozen _ base size Perm.protNone)
  have hres_write : r.writeRet = true ∧ r.advancePc = true := by
    dsimp only [r, prot]
    rcases hprot with hp | hp
    · obtain ⟨hdata, hphys⟩ := hrw hp
      have hdata_s : s.os.rlimitDataExceeded size = false := by
        rw [AllocVmPub.rlimitDataExceeded_of_state hvm]; exact hdata
      have hphys_s : size ≤ s.os.physMemAvail := hphys_eq.symm ▸ hphys
      rw [hp, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; exact ⟨rfl, rfl⟩
    · rw [hp, execMmapAt_protNone_eq hsize_pos has_s]; exact ⟨rfl, rfl⟩
  refine ⟨by rw [hs'_eq], by rw [hs'_eq], hs'_run, ?_, ?_, by rw [hs'_eq], by rw [hs'_eq],
    by rw [hs'_eq], ?_, by rw [hs'_eq]; exact hkf, ?_⟩
  · rw [hs'_eq]; dsimp only [Arm64.applySyscallResult]; rw [hres_write.2]; rfl
  · have hreg_eq : MachineRegs.ofState s' = MachineRegs.ofState (s.writeReg64 .x0 base) := by
      rw [hs'_eq]; dsimp only [Arm64.applySyscallResult]
      rw [hres_write.1, hres_run_ret.2]; rfl
    rw [hreg_eq, MachineRegs.ofState_writeReg64]; rfl
  · rw [hs'_eq]
    exact execMmapAt_allocVmPub hvm hsize_pos hprot has hrw
  · refine model_stepEffects_svc_of_no_nonDit model hfetch ?_
    rw [stepEffects_svc0_eq hfetch, linuxSvcEffects_running_mmap hnr hs'_run]
    dsimp only
    rw [hs'_x0, hoff0]
    simp only [a0, a1, prot, flags, hflags_anon, Bool.false_eq_true, ↓reduceIte]

/-- Public preconditions ensuring `SYS_mremap(oldBase, oldLen, newLen, MREMAP_MAYMOVE)` cannot
    trap, `-EINVAL`, or `.OutOfMemory`: every oracle outcome is `.ret ret` where either
    `ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned`
    (move/resize success) or `ret ∈ {-ENOMEM, EFAULT_RET}` (refusal leaving memory untouched). -/
@[expose] def MremapMaymoveReady (vm : AllocVmPub) (oldBase oldLen newLen : BitVec 64) : Prop :=
  let oldAligned := AsmCore.pageAlignUp oldLen.toNat
  let newAligned := AsmCore.pageAlignUp newLen.toNat
  oldBase.toNat % PAGE_SIZE = 0 ∧
  0 < oldLen.toNat ∧ oldLen.toNat ≤ 2 ^ 64 - PAGE_SIZE ∧
  0 < newLen.toNat ∧ newLen.toNat ≤ USER_VA_LIMIT ∧
  oldBase.toNat + oldAligned ≤ USER_VA_LIMIT ∧
  vm.toMem.allPerm (· == some Perm.rw) oldBase oldAligned = true ∧
  vm.toMem.allAnon oldBase oldAligned = true ∧
  (oldAligned < newAligned →
    vm.rlimitAsExceeded (newAligned - oldAligned) = false ∧
    (!vm.isStackByte oldBase → vm.rlimitDataExceeded (newAligned - oldAligned) = false)) ∧
  newAligned ≤ vm.physMemAvail + oldAligned

private theorem arm64_untag_of_lt_userVa {a : BitVec 64} (h : a.toNat < USER_VA_LIMIT) :
    arm64Abi.untagAddr a = a := by
  have hlt : a.toNat < 2 ^ 56 := by
    have : USER_VA_LIMIT < 2 ^ 56 := by decide
    omega
  unfold arm64Abi untaggedAddr
  dsimp only []
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem enomem_ge_userVa : USER_VA_LIMIT ≤ (-ENOMEM : BitVec 64).toNat := by decide
private theorem efault_ge_userVa : USER_VA_LIMIT ≤ (EFAULT_RET : BitVec 64).toNat := by decide

private theorem mremapMove_allocVmPub {s : State} {vm : AllocVmPub}
    {oldBase newBase : BitVec 64} {oldAligned newAligned : Nat}
    (hvm : AllocVmPub.ofState s = vm) :
    let isStackVma := s.os.isStackByte oldBase
    let newTotal :=
      if decide (oldAligned ≤ newAligned) then s.os.totalVm + (newAligned - oldAligned)
      else s.os.totalVm - (oldAligned - newAligned)
    let newData :=
      if decide (oldAligned ≤ newAligned) then
        s.os.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
      else
        s.os.dataVm - s.mem.countDataRw s.os.isStackByte
          (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
    let mem' := s.mem.remapRw oldBase oldAligned newBase newAligned
    let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
      newTotal newData).remapStackRange oldBase oldAligned newBase newAligned isStackVma
    AllocVmPub.ofMemOs mem' os' = vm.afterMremapMove oldBase oldAligned newBase newAligned := by
  dsimp only [AllocVmPub.afterMremapMove, AllocVmPub.ofMemOs,
    LinuxOsState.setPhysMemAvail, LinuxOsState.setVmAccounting, AsmCore.LinuxOsState.remapStackRange,
    AllocVmPub.toOs]
  have hcnt :
      vm.toMem.countDataRw vm.isStackByte (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned) =
      s.mem.countDataRw s.os.isStackByte (oldBase + BitVec.ofNat 64 newAligned) (oldAligned - newAligned) := by
    have hstk : vm.isStackByte = s.os.isStackByte := by rw [← hvm]; rfl
    rw [hstk]
    exact countDataRw_congr_perm (AllocVmPub.toMem_perm_of_state hvm) _ _ _
  rw [hcnt]
  have h1 : AllocVmPub.ofState s = vm := hvm
  subst h1
  congr 1
  · funext a
    simp only [remapRw_perm, AllocVmPub.toMem_perm_of_state rfl]
  · funext a
    simp only [remapRw_isAnon, AllocVmPub.toMem_perm_of_state rfl,
      AllocVmPub.toMem_isAnon_of_state rfl]

/-- Oracle resolution and step specification for moving `SYS_mremap` (`216`, `MREMAP_MAYMOVE`):
    under any valid `AllocOracle`, `oracle` deterministically selects a public
    `ret := allocMremapRet oracle vm ct oldBase oldLen newLen` which is EITHER:
    - a valid relocated address `ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned`
      (strictly `< USER_VA_LIMIT`, moving all bytes and updating `AllocVmPub` to `afterMremapMove`), OR
    - a refusal `ret = -ENOMEM ∨ ret = EFAULT_RET` (leaving memory, `os`, and `AllocVmPub` untouched). -/
theorem allocOracle_mremap_maymove_spec (model : LeakageModel) {oracle : AllocOracle}
    (horacle : oracle.Valid) {s : State} {tr ct : List Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hct : ctTrace? tr = some ct)
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .x8 = SYS_MREMAP)
    (hflags : s.readReg64 .x3 = MREMAP_MAYMOVE)
    (hready : MremapMaymoveReady vm (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2))
    (hmov : s.sve.pendingMovprfx = none := by rfl) :
    let oldBase := s.readReg64 .x0
    let oldLen := s.readReg64 .x1
    let newLen := s.readReg64 .x2
    let oldAligned := AsmCore.pageAlignUp oldLen.toNat
    let newAligned := AsmCore.pageAlignUp newLen.toNat
    let ret := allocMremapRet oracle vm ct oldBase oldLen newLen
    oracle (AllocQuery.ofState tr s) = .ret ret ∧
    (ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned ∨
      ret = -ENOMEM ∨ ret = EFAULT_RET) ∧
    (∃ s', EnvModel.linuxAlloc.step oracle tr s s') ∧
    (∀ s', EnvModel.linuxAlloc.step oracle tr s s' →
      s'.status = .Running ∧
      s'.pc = s.pc + 4#64 ∧
      MachineRegs.ofState s' = { MachineRegs.ofState s with x0 := ret } ∧
      s'.dit = s.dit ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.exclFails = s.exclFails ∧
      KeepsFrozen s.mem s'.mem ∧
      model.stepEffects Program.pureMem s s' =
        [.pc s.pc, .svcObs SYS_MREMAP [oldBase, oldLen, newLen, MREMAP_MAYMOVE, 0#64, ret]] ∧
      (ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned →
        s'.mem = s.mem.remapRw oldBase oldAligned ret newAligned ∧
        AllocVmPub.ofState s' = vm.afterMremapMove oldBase oldAligned ret newAligned ∧
        s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending ∧
        s'.os.rlimits = s.os.rlimits) ∧
      ((ret = -ENOMEM ∨ ret = EFAULT_RET) →
        s'.mem = s.mem ∧ s'.os = s.os ∧ AllocVmPub.ofState s' = vm)) := by
  intro oldBase oldLen newLen oldAligned newAligned ret
  obtain ⟨hpg, hold_pos, hold_le, hnew_pos, hnew_le, hold_lim, hallRw_v, hallAnon_v, hrlim, hphys⟩ := hready
  have hold_al_pos : 0 < oldAligned := pageAlignUp_pos_of_pos hold_pos
  have hnew_al_pos : 0 < newAligned := pageAlignUp_pos_of_pos hnew_pos
  have huntag : arm64Abi.untagAddr oldBase = oldBase :=
    arm64_untag_of_lt_userVa (by dsimp only [oldBase, oldLen, oldAligned] at hold_al_pos ⊢; omega)
  have hq_eq : AllocQuery.ofState tr s =
      vm.mkQuery ct SYS_MREMAP oldBase oldLen newLen MREMAP_MAYMOVE 0#64 0#64 := by
    rw [allocQuery_ofState_eq_mkQuery hct hvm, hnr, hflags]
    simp only [AllocVmPub.mkQuery, oldBase, oldLen, newLen]
    have h1 : (SYS_MREMAP == SYS_MMAP) = false := by decide
    have h2 : ((MREMAP_MAYMOVE &&& 2#64) != 0#64) = false := by decide
    simp [h1, h2]
  have hfetch_a : Program.alloc.fetchState s = some (.system false 0#16) := hfetch
  have halloc : isAllocSvc Program.alloc s = true := by
    simp [isAllocSvc, hfetch_a, hnr, hmov]
  have hallRw_s : s.mem.allPerm (· == some Perm.rw) oldBase oldAligned = true := by
    rw [← allPerm_congr_perm (AllocVmPub.toMem_perm_of_state hvm)]; exact hallRw_v
  have hallAnon_s : s.mem.allAnon oldBase oldAligned = true := by
    rw [← allAnon_congr (AllocVmPub.toMem_isAnon_of_state hvm)]; exact hallAnon_v
  have hallNf_s : s.mem.allPerm (fun p => !p.frozen) oldBase oldAligned = true := by
    have haux : ∀ (addr : BitVec 64) (n : Nat),
        s.mem.allPerm (· == some Perm.rw) addr n = true →
        s.mem.allPerm (fun p => !p.frozen) addr n = true := by
      intro addr n; induction n generalizing addr with
      | zero => intro _; rfl
      | succ k ih =>
        simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩
        exact ⟨by rw [h1]; rfl, ih _ h2⟩
    exact haux oldBase oldAligned hallRw_s
  have hnotCanMap : s.mem.canMap oldBase oldAligned = false := by
    cases h0 : oldAligned with
    | zero => omega
    | succ k =>
      rw [h0] at hallRw_s
      simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at hallRw_s
      simp [Mem.canMap, Mem.allPerm, hallRw_s.1]
  have hrlim_s : (decide (oldAligned < newAligned) &&
      (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
        (!s.os.isStackByte oldBase && s.os.rlimitDataExceeded (newAligned - oldAligned)))) = false := by
    by_cases hlt : oldAligned < newAligned
    · obtain ⟨has, hdata⟩ := hrlim hlt
      have has_s : s.os.rlimitAsExceeded (newAligned - oldAligned) = false := by
        rw [AllocVmPub.rlimitAsExceeded_of_state hvm]; exact has
      have hstk : s.os.isStackByte oldBase = vm.isStackByte oldBase := by rw [← hvm]; rfl
      cases hsb : vm.isStackByte oldBase with
      | true => simp [hlt, has_s, hstk, hsb]
      | false =>
        have hd_s : s.os.rlimitDataExceeded (newAligned - oldAligned) = false := by
          rw [AllocVmPub.rlimitDataExceeded_of_state hvm]
          exact hdata (by dsimp only [oldBase] at hsb; simp [hsb])
        simp [hlt, has_s, hstk, hsb, hd_s]
    · simp [hlt]
  have hphys_eq : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hvm
  have hphys_s : newAligned ≤ s.os.physMemAvail + oldAligned := hphys_eq.symm ▸ hphys
  have hstep_char : ∀ s', Step Program.alloc s s' →
      ∃ ret',
        s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧
        MachineRegs.ofState s' = { MachineRegs.ofState s with x0 := ret' } ∧
        s'.readReg64 .x0 = ret' ∧
        s'.dit = s.dit ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails ∧
        KeepsFrozen s.mem s'.mem ∧
        ((ValidMmapAddr (s.mem.unmapNonFrozen oldBase oldAligned) ret' newAligned ∧
          s'.mem = s.mem.remapRw oldBase oldAligned ret' newAligned ∧
          AllocVmPub.ofState s' = vm.afterMremapMove oldBase oldAligned ret' newAligned ∧
          s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending ∧
          s'.os.rlimits = s.os.rlimits) ∨
         ((ret' = -ENOMEM ∨ ret' = EFAULT_RET) ∧
          s'.mem = s.mem ∧ s'.os = s.os ∧ AllocVmPub.ofState s' = vm)) := by
    intro s' hs'
    cases hs' with
    | exec _ hfetch' hnsvc _ => rw [hfetch_a] at hfetch'; cases hfetch'; exact absurd rfl hnsvc
    | halt_unmapped _ hfetch' => rw [hfetch_a] at hfetch'; cases hfetch'
    | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
    | exec_svc _ hfetch' _ hsvc =>
      rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
      have hrel := (syscall_alloc_mremap_iff hnr).mp hstd
      unfold AsmCore.execMremapRel at hrel
      dsimp only [arm64Args, arm64Abi] at hrel
      change (if (s.readReg64 .x3 != 0#64 && s.readReg64 .x3 != MREMAP_MAYMOVE) then _ else _) at hrel
      have hf1 : (s.readReg64 .x3 != 0#64 && s.readReg64 .x3 != MREMAP_MAYMOVE) = false := by
        rw [hflags]; decide
      have hf2 : (s.readReg64 .x3 == 0#64) = false := by rw [hflags]; decide
      have hu : untaggedAddr (s.readReg64 .x0) = s.readReg64 .x0 := huntag
      have hc2 : ((s.readReg64 .x0).toNat % PAGE_SIZE != 0 || (s.readReg64 .x2).toNat == 0 ||
          !decide ((s.readReg64 .x2).toNat ≤ USER_VA_LIMIT)) = false := by
        simp [hpg, Nat.ne_of_gt hnew_pos, hnew_le]
      have hc3 : ((s.readReg64 .x1).toNat == 0 ||
          !decide ((s.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by
        simp [Nat.ne_of_gt hold_pos, hold_le]
      have hlim_c : (!decide ((s.readReg64 .x0).toNat + AsmCore.pageAlignUp (s.readReg64 .x1).toNat ≤ USER_VA_LIMIT)) = false := by
        simp [hold_lim]
      have hvalim_eq : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
      have hallNf_s' : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .x0)
          (AsmCore.pageAlignUp (s.readReg64 .x1).toNat) = true := hallNf_s
      have hnotCanMap' : s.mem.canMap (s.readReg64 .x0)
          (AsmCore.pageAlignUp (s.readReg64 .x1).toNat) = false := hnotCanMap
      have hallRw_s' : s.mem.allPerm (· == some Perm.rw) (s.readReg64 .x0)
          (AsmCore.pageAlignUp (s.readReg64 .x1).toNat) = true := hallRw_s
      have hallAnon_s' : s.mem.allAnon (s.readReg64 .x0)
          (AsmCore.pageAlignUp (s.readReg64 .x1).toNat) = true := hallAnon_s
      have hrlim_s' : (decide (AsmCore.pageAlignUp (s.readReg64 .x1).toNat < AsmCore.pageAlignUp (s.readReg64 .x2).toNat) &&
          (s.os.rlimitAsExceeded (AsmCore.pageAlignUp (s.readReg64 .x2).toNat - AsmCore.pageAlignUp (s.readReg64 .x1).toNat) ||
            (!s.os.isStackByte (s.readReg64 .x0) &&
              s.os.rlimitDataExceeded (AsmCore.pageAlignUp (s.readReg64 .x2).toNat - AsmCore.pageAlignUp (s.readReg64 .x1).toNat)))) = false :=
        hrlim_s
      simp only [hf1, hvalim_eq, hu, hc2, hc3, hlim_c, hallNf_s', hnotCanMap', hallRw_s', hallAnon_s',
        hf2, hrlim_s', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
      rcases hrel with hsRaw | hsRaw | hmain
      · have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
          wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw]; exact keepsFrozen_refl s.mem) (by rw [hsRaw]) (by rw [hsRaw]) (by rw [hsRaw])
        rw [hwrap, hsRaw]
        refine ⟨-ENOMEM, hrun, rfl, machineRegs_ofState_applySyscall_retVal_sve ..,
          readReg64_x0_applySyscall_retVal_sve .., rfl, rfl, rfl, keepsFrozen_refl s.mem,
          Or.inr ⟨Or.inl rfl, rfl, rfl, hvm⟩⟩
      · have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
          wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw]; exact keepsFrozen_refl s.mem) (by rw [hsRaw]) (by rw [hsRaw]) (by rw [hsRaw])
        rw [hwrap, hsRaw]
        refine ⟨EFAULT_RET, hrun, rfl, machineRegs_ofState_applySyscall_retVal_sve ..,
          readReg64_x0_applySyscall_retVal_sve .., rfl, rfl, rfl, keepsFrozen_refl s.mem,
          Or.inr ⟨Or.inr rfl, rfl, rfl, hvm⟩⟩
      · rcases hmain with ⟨newBase, hnb, hsRaw⟩ | ⟨_, hsRaw⟩
        · have hphys_s' : AsmCore.pageAlignUp (s.readReg64 .x2).toNat ≤
              s.os.physMemAvail + AsmCore.pageAlignUp (s.readReg64 .x1).toNat := hphys_s
          simp only [hphys_s', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsRaw
          have hkf : KeepsFrozen s.mem (s.mem.remapRw oldBase oldAligned newBase newAligned) :=
            remapRw_keepsFrozen s.mem oldBase oldAligned newBase newAligned
          have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
            wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw]; exact hkf) (by rw [hsRaw]) (by rw [hsRaw]) (by rw [hsRaw])
          rw [hwrap, hsRaw]
          refine ⟨newBase, hrun, rfl, machineRegs_ofState_applySyscall_retVal_sve ..,
            readReg64_x0_applySyscall_retVal_sve .., rfl, rfl, rfl, hkf,
            Or.inl ⟨hnb, rfl, mremapMove_allocVmPub hvm, rfl, rfl, rfl⟩⟩
        · have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
            wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw]; exact keepsFrozen_refl s.mem) (by rw [hsRaw]) (by rw [hsRaw]) (by rw [hsRaw])
          rw [hwrap, hsRaw]
          refine ⟨-ENOMEM, hrun, rfl, machineRegs_ofState_applySyscall_retVal_sve ..,
            readReg64_x0_applySyscall_retVal_sve .., rfl, rfl, rfl, keepsFrozen_refl s.mem,
            Or.inr ⟨Or.inl rfl, rfl, rfl, hvm⟩⟩
  obtain ⟨sW, hsW_step, hsW_match⟩ := horacle tr s hrun halloc
  obtain ⟨retW, hsW_run, _, _, hsW_x0, _, _, _, _, hsW_cases⟩ := hstep_char sW hsW_step
  have hor_ret : oracle (AllocQuery.ofState tr s) = .ret retW := by
    cases ho : oracle (AllocQuery.ofState tr s) with
    | ret x0 =>
      rw [ho] at hsW_match
      exact congrArg AllocOutcome.ret (hsW_x0.symm.trans hsW_match.2).symm
    | oom => rw [ho] at hsW_match; dsimp only [AllocOutcome.Matches] at hsW_match; rw [hsW_run] at hsW_match; cases hsW_match
    | trap => rw [ho] at hsW_match; dsimp only [AllocOutcome.Matches] at hsW_match; rcases hsW_match with ⟨_, h⟩; rw [hsW_run] at h; cases h
  have hret_eq : ret = retW := by
    dsimp only [ret, allocMremapRet]
    rw [← hq_eq, hor_ret]
  have hret_or : oracle (AllocQuery.ofState tr s) = .ret ret := hret_eq ▸ hor_ret
  have hret_cases :
      ValidMmapAddr (vm.toMem.unmapNonFrozen oldBase oldAligned) ret newAligned ∨
      ret = -ENOMEM ∨ ret = EFAULT_RET := by
    rw [hret_eq]
    rcases hsW_cases with ⟨hv, _⟩ | ⟨he, _⟩
    · exact Or.inl ((validMmapAddr_unmap_toMem_iff hvm).mpr hv)
    · exact Or.inr he
  refine ⟨hret_or, hret_cases, ⟨sW, hsW_step, fun _ => hsW_match⟩, fun s' ⟨hs'_step, hs'_match⟩ => ?_⟩
  obtain ⟨ret', hs'_run, hs'_pc, hs'_regs, hs'_x0, hs'_dit, hs'_tp, hs'_ex, hs'_kf, hs'_cases⟩ :=
    hstep_char s' hs'_step
  have hmatch' := hs'_match halloc
  rw [hret_or] at hmatch'
  have hret'_eq : ret' = ret := hs'_x0.symm.trans hmatch'.2
  subst hret'_eq
  have heff_eq : model.stepEffects Program.pureMem s s' =
      [.pc s.pc, .svcObs SYS_MREMAP [oldBase, oldLen, newLen, MREMAP_MAYMOVE, 0#64, ret]] := by
    refine model_stepEffects_svc_of_no_nonDit model hfetch ?_
    rw [stepEffects_svc0_eq hfetch, linuxSvcEffects_running_mremap hnr hs'_run]
    have h2 : ((MREMAP_MAYMOVE &&& 2#64) != 0#64) = false := by decide
    dsimp only
    rw [hflags, hs'_x0]
    simp only [oldBase, oldLen, newLen, h2, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hs'_run, hs'_pc, hs'_regs, hs'_dit, hs'_tp, hs'_ex, hs'_kf, heff_eq, ?_, ?_⟩
  · intro hv_vm
    rcases hs'_cases with ⟨_, hm', hvm', hsm, hsp, hrl⟩ | ⟨herr, _⟩
    · exact ⟨hm', hvm', hsm, hsp, hrl⟩
    · exfalso
      have hlt : ret.toNat < USER_VA_LIMIT := by
        have := hv_vm.2.2.2.2.1; omega
      rcases herr with h | h <;> rw [h] at hlt
      · exact Nat.not_le_of_lt hlt enomem_ge_userVa
      · exact Nat.not_le_of_lt hlt efault_ge_userVa
  · intro herr
    rcases hs'_cases with ⟨hv_s, _⟩ | ⟨_, hm', ho', hvm'⟩
    · exfalso
      have hlt : ret.toNat < USER_VA_LIMIT := by
        have := hv_s.2.2.2.2.1; omega
      rcases herr with h | h <;> rw [h] at hlt
      · exact Nat.not_le_of_lt hlt enomem_ge_userVa
      · exact Nat.not_le_of_lt hlt efault_ge_userVa
    · exact ⟨hm', ho', hvm'⟩

/-- Deterministic step specification for `SYS_munmap` (`215`) under `EnvModel.linuxAlloc`. -/
theorem munmap_step_spec (model : LeakageModel) (oracle : AllocOracle)
    {s : State} {tr : List Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .x8 = SYS_MUNMAP)
    (hpg : (s.readReg64 .x0).toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < (s.readReg64 .x1).toNat)
    (hlim : (s.readReg64 .x0).toNat + AsmCore.pageAlignUp (s.readReg64 .x1).toNat ≤ USER_VA_LIMIT)
    (hnf : vm.toMem.allPerm (fun p => !p.frozen) (s.readReg64 .x0)
      (AsmCore.pageAlignUp (s.readReg64 .x1).toNat) = true)
    (hmov : s.sve.pendingMovprfx = none := by rfl) :
    let addr := s.readReg64 .x0
    let len := s.readReg64 .x1
    let size := AsmCore.pageAlignUp len.toNat
    (∃ s', EnvModel.linuxAlloc.step oracle tr s s') ∧
    (∀ s', EnvModel.linuxAlloc.step oracle tr s s' →
      s'.status = .Running ∧
      s'.pc = s.pc + 4#64 ∧
      MachineRegs.ofState s' = { MachineRegs.ofState s with x0 := 0#64 } ∧
      s'.dit = s.dit ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.exclFails = s.exclFails ∧
      s'.mem = s.mem.unmapNonFrozen addr size ∧
      AllocVmPub.ofState s' = vm.afterMunmap addr size ∧
      KeepsFrozen s.mem s'.mem ∧
      s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending ∧
      s'.os.rlimits = s.os.rlimits ∧
      model.stepEffects Program.pureMem s s' =
        [.pc s.pc, .svcObs SYS_MUNMAP [addr, len, 0#64]]) := by
  intro addr len size
  have hsize_pos : 0 < size := pageAlignUp_pos_of_pos hlen_pos
  have huntag : untaggedAddr (s.readReg64 .x0) = s.readReg64 .x0 :=
    arm64_untag_of_lt_userVa (by dsimp only [len, size] at hsize_pos; omega)
  have hnf_s : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .x0) (AsmCore.pageAlignUp (s.readReg64 .x1).toNat) = true := by
    rw [← allPerm_congr_perm (AllocVmPub.toMem_perm_of_state hvm)]; exact hnf
  have hfetch_a : Program.alloc.fetchState s = some (.system false 0#16) := hfetch
  have hnotAlloc : isAllocSvc Program.alloc s = false := by
    simp only [isAllocSvc, hfetch_a, hnr]
    have hfalse : (SYS_MUNMAP == SYS_MMAP || SYS_MUNMAP == SYS_MREMAP) = false := by decide
    rw [hfalse, Bool.and_false]
  have hexec : AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os =
      SyscallResult.retVal (s.mem.unmapNonFrozen addr size)
        (((s.os.setPhysMemAvail (s.os.physMemAvail + s.mem.countRw addr size)).setVmAccounting
          (s.os.totalVm - s.mem.countPerm (·.mapped) addr size)
          (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)).clearStackRange addr size)
        0#64 := by
    unfold AsmCore.execMunmap
    dsimp only [arm64Abi, arm64Args, addr, len, size]
    have hvalim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
    have hne : ((s.readReg64 .x1).toNat == 0) = false := beq_false_of_ne (by omega)
    simp only [huntag, hpg, hne, hvalim, hlim, hnf_s, bne_self_eq_false,
      Bool.false_or, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hkf : KeepsFrozen s.mem (s.mem.unmapNonFrozen addr size) :=
    unmapNonFrozen_keepsFrozen s.mem addr size
  have ⟨s0_next, hs0_step⟩ :=
    step_pureWithSvc_of_svc_handler hrun hfetch hmov ((syscall_alloc_munmap_iff hnr).mpr rfl)
  refine ⟨⟨s0_next, hs0_step, fun h => by rw [hnotAlloc] at h; cases h⟩, fun s' ⟨hs'_step, _⟩ => ?_⟩
  cases hs'_step with
  | exec _ hfetch' hnsvc _ => rw [hfetch_a] at hfetch'; cases hfetch'; exact absurd rfl hnsvc
  | halt_unmapped _ hfetch' => rw [hfetch_a] at hfetch'; cases hfetch'
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
  | exec_svc _ hfetch' _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
    have hsRaw : sRaw = Arm64.applySyscallResult s (AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os) :=
      (syscall_alloc_munmap_iff hnr).mp hstd
    have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
      wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw, hexec]; exact hkf) (by rw [hsRaw]) (by rw [hsRaw])
        (by rw [hsRaw])
    rw [hwrap, hsRaw, hexec]
    have hvm' : AllocVmPub.ofState
        { { Arm64.applySyscallResult s (SyscallResult.retVal (s.mem.unmapNonFrozen addr size)
          (((s.os.setPhysMemAvail (s.os.physMemAvail + s.mem.countRw addr size)).setVmAccounting
            (s.os.totalVm - s.mem.countPerm (·.mapped) addr size)
            (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)).clearStackRange addr size) 0#64) with
          exclMon := none } with
          sve := sve' } =
        vm.afterMunmap addr size := by
      have hperm_eq : (s.mem.unmapNonFrozen addr size).perm = (vm.toMem.unmapNonFrozen addr size).perm := by
        funext a; simp only [unmapNonFrozen_perm, AllocVmPub.toMem_perm_of_state hvm]
      have hanon_eq : (s.mem.unmapNonFrozen addr size).isAnon = (vm.toMem.unmapNonFrozen addr size).isAnon := by
        funext a; simp only [unmapNonFrozen_isAnon, AllocVmPub.toMem_perm_of_state hvm,
          AllocVmPub.toMem_isAnon_of_state hvm]
      have h1 := countPerm_congr_perm (AllocVmPub.toMem_perm_of_state hvm) (·.mapped) addr size
      have h2 := countRw_congr_perm (AllocVmPub.toMem_perm_of_state hvm) addr size
      have h3 : vm.toMem.countDataRw vm.isStackByte addr size =
          s.mem.countDataRw s.os.isStackByte addr size := by
        have hstk : vm.isStackByte = s.os.isStackByte := by rw [← hvm]; rfl
        rw [hstk]; exact countDataRw_congr_perm (AllocVmPub.toMem_perm_of_state hvm) _ _ _
      unfold AllocVmPub.ofState AllocVmPub.afterMunmap AllocVmPub.ofMemOs
        LinuxOsState.setPhysMemAvail LinuxOsState.setVmAccounting AsmCore.LinuxOsState.clearStackRange
        AllocVmPub.toOs
      dsimp only [Arm64.applySyscallResult, SyscallResult.retVal]
      rw [h1, h2, h3, hperm_eq, hanon_eq]
      subst hvm; rfl
    refine ⟨hrun, rfl, machineRegs_ofState_applySyscall_retVal_sve ..,
      rfl, rfl, rfl, rfl, hvm', hkf, rfl, rfl, rfl, ?_⟩
    refine model_stepEffects_svc_of_no_nonDit model hfetch ?_
    rw [stepEffects_svc0_eq hfetch]
    have hst' : ({ { Arm64.applySyscallResult s (SyscallResult.retVal (s.mem.unmapNonFrozen addr size)
        (((s.os.setPhysMemAvail (s.os.physMemAvail + s.mem.countRw addr size)).setVmAccounting
          (s.os.totalVm - s.mem.countPerm (fun x => x.mapped) addr size)
          (s.os.dataVm - s.mem.countDataRw s.os.isStackByte addr size)).clearStackRange addr size)
        0#64) with exclMon := none } with sve := sve' }).status = .Running := hrun
    rw [linuxSvcEffects_running_munmap hnr hst']
    simp only [addr, len]
    rfl

/-- Strictly demonic step specification for `SYS_getrandom` (`278`) under `EnvModel.linuxAllocRand`:
    `isAllocSvc = false` so `oracle` NEVER constrains the random bytes; every
    `EnvModel.linuxAllocRand` transition writes some arbitrary `randBytes : List (BitVec 8)` of
    length `count`, preserves `AllocVmPub` identically, and emits a fixed public
    `model.stepEffects` independent of `randBytes`. -/
theorem getrandom_step_spec (model : LeakageModel) (oracle : AllocOracle)
    {s : State} {tr : List Effect} {vm : AllocVmPub}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hvm : AllocVmPub.ofState s = vm)
    (hnr : s.readReg64 .x8 = SYS_GETRANDOM)
    (hflags_mask : (s.readReg64 .x2).truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      (s.readReg64 .x2).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hpos : 0 < (s.readReg64 .x1).toNat)
    (hmax : (s.readReg64 .x1).toNat ≤ MAX_RW_COUNT)
    (hcw : s.mem.canWrite (s.readReg64 .x0) (s.readReg64 .x1).toNat = true)
    (hmov : s.sve.pendingMovprfx = none := by rfl) :
    let buf := s.readReg64 .x0
    let countBv := s.readReg64 .x1
    let flags := s.readReg64 .x2
    (∃ s', EnvModel.linuxAllocRand.step oracle tr s s') ∧
    (∀ s', EnvModel.linuxAllocRand.step oracle tr s s' →
      ∃ randBytes : List (BitVec 8),
        randBytes.length = countBv.toNat ∧
        s'.status = .Running ∧
        s'.pc = s.pc + 4#64 ∧
        MachineRegs.ofState s' = { MachineRegs.ofState s with x0 := countBv } ∧
        s'.dit = s.dit ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.exclFails = s.exclFails ∧
        s'.mem = s.mem.writeBytes buf randBytes ∧
        s'.os = s.os ∧
        AllocVmPub.ofState s' = vm ∧
        KeepsFrozen s.mem s'.mem ∧
        model.stepEffects Program.pureMem s s' =
          [.pc s.pc, .svcObs SYS_GETRANDOM [buf, countBv, flags],
           .memWrite buf countBv.toNat, .syscall (.getrandom countBv.toNat (flags.truncate 32) countBv)]) := by
  intro buf countBv flags
  have hfetch_r : Program.allocRand.fetchState s = some (.system false 0#16) := hfetch
  have hnotAlloc : isAllocSvc Program.allocRand s = false := by
    simp only [isAllocSvc, hfetch_r, hnr]
    have hfalse : (SYS_GETRANDOM == SYS_MMAP || SYS_GETRANDOM == SYS_MREMAP) = false := by decide
    rw [hfalse, Bool.and_false]
  have hf1 : ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false := by
    dsimp only [flags]
    simp only [hflags_mask, beq_false_of_ne hflags_excl, bne_self_eq_false, Bool.false_or]
  have hf2 : ¬ (s.readReg64 .x1).toNat > MAX_RW_COUNT := by omega
  have hf3 : ((s.readReg64 .x1) == 0#64) = false :=
    beq_false_of_ne (fun h => by rw [h] at hpos; simp at hpos)
  have hslt : countBv.slt 0#64 = false := by
    have hlt : 2 * countBv.toNat < 2 ^ 64 := by
      have : MAX_RW_COUNT < 2 ^ 63 := by decide
      dsimp only [countBv]; omega
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt hlt]
    simp [decide_eq_false_iff_not]
  have ⟨s0_next, hs0_step⟩ : ∃ s', Step Program.allocRand s s' :=
    step_pureWithSvc_of_svc_handler
      (sRaw := Arm64.applySyscallResult s
        (SyscallResult.retVal (s.mem.writeBytes buf (List.replicate countBv.toNat 0#8)) s.os countBv))
      hrun hfetch hmov ((syscall_allocRand_getrandom_iff hnr).mpr (by
        unfold AsmCore.execGetrandomRel
        dsimp only [arm64Args]
        change (if ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
            (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) then _ else _)
        simp only [hf1, hf2, hf3, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨List.replicate countBv.toNat 0#8, List.length_replicate, rfl⟩))
  refine ⟨⟨s0_next, hs0_step, fun h => by rw [hnotAlloc] at h; cases h⟩, fun s' ⟨hs'_step, _⟩ => ?_⟩
  cases hs'_step with
  | exec _ hfetch' hnsvc _ => rw [hfetch_r] at hfetch'; cases hfetch'; exact absurd rfl hnsvc
  | halt_unmapped _ hfetch' => rw [hfetch_r] at hfetch'; cases hfetch'
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp
  | exec_svc _ hfetch' _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
    have hrel := (syscall_allocRand_getrandom_iff hnr).mp hstd
    unfold AsmCore.execGetrandomRel at hrel
    dsimp only [arm64Args] at hrel
    change (if ((flags.truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (flags.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) then _ else _) at hrel
    simp only [hf1, hf2, hf3, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
    rcases hrel with ⟨bs, hbs_len, hsRaw⟩
    have hkf : KeepsFrozen s.mem (s.mem.writeBytes buf bs) :=
      writeBytes_keepsFrozen_of_canWrite (by rw [hbs_len]; exact hcw)
    have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
      wrapSvcState_eq_of_keepsFrozen' (by rw [hsRaw]; exact hkf) (by rw [hsRaw]) (by rw [hsRaw])
        (by rw [hsRaw])
    rw [hwrap, hsRaw]
    refine ⟨bs, hbs_len, hrun, rfl, machineRegs_ofState_applySyscall_retVal_sve ..,
      rfl, rfl, rfl, rfl, rfl, ?_, hkf, ?_⟩
    · unfold AllocVmPub.ofState
      dsimp only [Arm64.applySyscallResult, SyscallResult.retVal]
      rw [writeBytes_allocVmPub]; exact hvm
    · refine model_stepEffects_svc_of_no_nonDit model hfetch ?_
      rw [stepEffects_svc0_eq hfetch]
      have hst' : ({ { Arm64.applySyscallResult s
          (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .x0) bs) s.os (s.readReg64 .x1)) with
          exclMon := none } with
          sve := sve' }).status = .Running := hrun
      have hx0' := readReg64_x0_applySyscall_retVal_sve s
        (s.mem.writeBytes (s.readReg64 .x0) bs) s.os (s.readReg64 .x1) sve'
      rw [linuxSvcEffects_running_getrandom hnr hst']
      dsimp only
      rw [hx0']
      dsimp only [buf, countBv, flags] at hslt ⊢
      rw [hslt]
      simp only [hpos, decide_true]
      rfl

/-! ## 3. `GroundHeap` Range Framing Helpers -/

/-- Byte-granular exclusive RW `GroundHeap` over `[base, base + bs.length)` matching
    `GroundHoldsExact.ptsTo_full`. -/
@[expose] def rwGroundHeap (base : BitVec 64) (bs : List (BitVec 8)) : GroundHeap :=
  { phys := fun a =>
      if h : (a - base).toNat < bs.length then some (.rw (bs[(a - base).toNat]'h)) else none }

/-- Exclusive `PROT_NONE` `GroundHeap` over `[base, base + len)` matching
    `GroundHoldsExact.protNoneRange`. -/
@[expose] def protNoneGroundHeap (base : BitVec 64) (len : Nat) : GroundHeap :=
  { phys := fun a => if (a - base).toNat < len then some .protNone else none }

theorem rwGroundHeap_ghostValid (base : BitVec 64) (bs : List (BitVec 8)) :
    (rwGroundHeap base bs).GhostValid :=
  GroundHeap.empty_ghostValid

theorem protNoneGroundHeap_ghostValid (base : BitVec 64) (len : Nat) :
    (protNoneGroundHeap base len).GhostValid :=
  GroundHeap.empty_ghostValid

theorem groundHoldsExactBupd_rwGroundHeap (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExactBupd (rwGroundHeap base bs) (ptsTo base .full bs) :=
  GroundHoldsExactBupd.ptsTo_full base bs hlen

theorem groundHoldsExactBupd_protNoneGroundHeap (base : BitVec 64) (len : Nat)
    (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExactBupd (protNoneGroundHeap base len) (protNoneRange base len) :=
  GroundHoldsExactBupd.protNoneRange base len hlen

private theorem allPerm_at_sub {m : Memory} {p : Option Perm → Bool} {base a : BitVec 64} {len : Nat}
    (hall : m.allPerm p base len = true) (hlt : (a - base).toNat < len) :
    p (m.perm a) = true := by
  have haux : ∀ (b : BitVec 64) (n i : Nat), i < n → m.allPerm p b n = true →
      p (m.perm (b + BitVec.ofNat 64 i)) = true := by
    intro b n; induction n generalizing b with
    | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi ha
      simp only [Mem.allPerm, Bool.and_eq_true] at ha
      cases i with
      | zero => simpa using ha.1
      | succ j =>
        have h1 := ih (b + 1#64) j (by omega) ha.2
        have hadd : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add j 1).symm
        rwa [hadd] at h1
  have h1 := haux base len (a - base).toNat hlt hall
  have heq : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rwa [heq] at h1

private theorem groundHeap_phys_mapped {h : GroundHeap} {m : Memory} {a : BitVec 64} {c : GroundCell}
    (hm : h.Matches m) (hc : h.phys a = some c) : (m.perm a).mapped = true := by
  have h1 := hm.1 a c hc
  cases c with
  | rw b => rw [h1.2.1]; rfl
  | ro b =>
    cases hp : m.perm a with
    | none => rw [hp] at h1; cases h1.2.1
    | some _ => rfl
  | protNone => rw [h1.1]; rfl
  | lazy => rw [h1]; rfl

private theorem gh_sub_union_left (a b : GroundHeap) : a.Sub (a.union b) :=
  ⟨fun _ _ hc => .inl (by simp [GroundHeap.union, hc]),
   fun _ _ ha => by simp [GroundHeap.union, ha],
   fun _ _ _ hf => by simp [GroundHeap.union, hf]⟩

private theorem gh_sub_union_right {a b : GroundHeap} (hab : a.Disjoint b) : b.Sub (a.union b) := by
  refine ⟨fun x c hc => .inl ?_, fun γ m ha => ?_, fun γ k v hf => ?_⟩
  · dsimp only [GroundHeap.union]
    cases ha : a.phys x with
    | none => exact hc
    | some c1 =>
      rcases hab.1 x with h1n | h2n | ⟨b0, h1ro, h2ro⟩
      · rw [ha] at h1n; nomatch h1n
      · rw [hc] at h2n; nomatch h2n
      · rw [ha] at h1ro; rw [hc] at h2ro
        injection h1ro with e1; injection h2ro with e2
        subst e1; subst e2; rfl
  · dsimp only [GroundHeap.union]
    rcases hab.2.1 γ with h1n | h2n
    · rw [h1n, ha]
    · rw [ha] at h2n; nomatch h2n
  · dsimp only [GroundHeap.union]
    rcases hab.2.2.1 γ k with h1n | h2n
    · rw [h1n, hf]
    · rw [hf] at h2n; nomatch h2n

private theorem gh_disjoint_of_union_left {a b c : GroundHeap}
    (h : (a.union b).Disjoint c) : a.Disjoint c :=
  GroundHeap.sub_disjoint_left (gh_sub_union_left a b) h

private theorem gh_disjoint_of_union_right {a b c : GroundHeap}
    (hab : a.Disjoint b) (h : (a.union b).Disjoint c) : b.Disjoint c :=
  GroundHeap.sub_disjoint_left (gh_sub_union_right hab) h

private theorem gh_disjoint_of_right_union_left {a b c : GroundHeap}
    (h : a.Disjoint (b.union c)) : a.Disjoint b :=
  GroundHeap.disjoint_symm (gh_disjoint_of_union_left (GroundHeap.disjoint_symm h))

private theorem gh_disjoint_of_right_union_right {a b c : GroundHeap}
    (hbc : b.Disjoint c) (h : a.Disjoint (b.union c)) : a.Disjoint c :=
  GroundHeap.disjoint_symm (gh_disjoint_of_union_right hbc (GroundHeap.disjoint_symm h))

/-- Any freshly `canMap`-verified range `[base, base + len)` is automatically disjoint from EVERY
    `GroundHeap` matching `m` (both owned heap and arbitrary caller frame `h_fr`). -/
theorem rwGroundHeap_disjoint_of_canMap {m : Memory} {h : GroundHeap} {base : BitVec 64}
    {bs : List (BitVec 8)}
    (hm : h.Matches m) (hcm : m.canMap base bs.length = true) :
    (rwGroundHeap base bs).Disjoint h := by
  refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
  by_cases ha : (a - base).toNat < bs.length
  · right; left
    cases hp : h.phys a with
    | none => rfl
    | some c =>
      have hmap := groundHeap_phys_mapped hm hp
      have hunm : m.perm a = none := by
        have := allPerm_at_sub hcm ha
        simpa using this
      rw [hunm] at hmap; cases hmap
  · left; simp only [rwGroundHeap, ha, ↓reduceDIte]

theorem protNoneGroundHeap_disjoint_of_canMap {m : Memory} {h : GroundHeap} {base : BitVec 64}
    {len : Nat}
    (hm : h.Matches m) (hcm : m.canMap base len = true) :
    (protNoneGroundHeap base len).Disjoint h := by
  refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
  by_cases ha : (a - base).toNat < len
  · right; left
    cases hp : h.phys a with
    | none => rfl
    | some c =>
      have hmap := groundHeap_phys_mapped hm hp
      have hunm : m.perm a = none := by
        have := allPerm_at_sub hcm ha
        simpa using this
      rw [hunm] at hmap; cases hmap
  · left; simp only [protNoneGroundHeap, ha, ↓reduceIte]

theorem rwGroundHeap_union_matches_mapZero {m : Memory} {h : GroundHeap} {base : BitVec 64}
    {size : Nat}
    (hm : h.Matches m) (hcm : m.canMap base size = true) :
    ((rwGroundHeap base (List.replicate size 0#8)).union h).Matches (m.mapZero base size) := by
  have hd : (rwGroundHeap base (List.replicate size 0#8)).Disjoint h :=
    rwGroundHeap_disjoint_of_canMap hm (by rw [List.length_replicate]; exact hcm)
  refine GroundHeap.union_matches hd ?_ ?_
  · refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hlt' : (a - base).toNat < size := by simpa using hlt
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm hlt'
      have hcell : (m.mapZero base size).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
        dsimp only [Mem.mapZero]
        simp only [hlt', hunm, decide_true]; rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [Mem.read8, hcell]
      · simp [Mem.perm, hcell]
      · simp [AsmCore.Mem.isLazyFree, hcell, VmMeta.defaultMeta]
    · cases hc
  · refine ⟨fun a c hc => ?_, hm.2⟩
    have hmap := groundHeap_phys_mapped hm hc
    have hcell : (m.mapZero base size).cells a = m.cells a := by
      dsimp only [Mem.mapZero]
      simp only [hmap, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := hm.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem protNoneGroundHeap_union_matches_mapProtNone {m : Memory} {h : GroundHeap}
    {base : BitVec 64} {size : Nat}
    (hm : h.Matches m) (hcm : m.canMap base size = true) :
    ((protNoneGroundHeap base size).union h).Matches
      ((m.mapZero base size).setPermNonFrozen base size Perm.protNone) := by
  have hd : (protNoneGroundHeap base size).Disjoint h :=
    protNoneGroundHeap_disjoint_of_canMap hm hcm
  refine GroundHeap.union_matches hd ?_ ?_
  · refine ⟨fun a c hc => ?_, protNoneGroundHeap_ghostValid _ _⟩
    dsimp only [protNoneGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm hlt
      have hcell0 : (m.mapZero base size).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
        dsimp only [Mem.mapZero]
        simp only [hlt, hunm, decide_true]; rfl
      have hperm0 : (m.mapZero base size).perm a = some Perm.rw := by simp only [Mem.perm, hcell0]
      have hcell : ((m.mapZero base size).setPermNonFrozen base size Perm.protNone).cells a =
          some (some (Perm.protNone, VmMeta.defaultMeta), 0#8) := by
        dsimp only [Mem.setPermNonFrozen]
        simp only [hlt, hperm0, decide_true, AsmCore.Mem.isLazyFree, AsmCore.Mem.isAnon,
          Mem.read8, hcell0, VmMeta.defaultMeta]; rfl
      refine ⟨?_, ?_⟩
      · simp only [Mem.perm, hcell]
      · simp only [AsmCore.Mem.isLazyFree, hcell, VmMeta.defaultMeta]
    · cases hc
  · refine ⟨fun a c hc => ?_, hm.2⟩
    have hmap := groundHeap_phys_mapped hm hc
    have hnot : ¬ (a - base).toNat < size := fun hlt => by
      have hunm : m.perm a = none := by simpa using allPerm_at_sub hcm hlt
      rw [hunm] at hmap; cases hmap
    have hcell0 : (m.mapZero base size).cells a = m.cells a := by
      dsimp only [Mem.mapZero]
      simp only [hmap, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hcell : ((m.mapZero base size).setPermNonFrozen base size Perm.protNone).cells a = m.cells a := by
      dsimp only [Mem.setPermNonFrozen]
      simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcell0]
    have h1 := hm.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem rwGroundHeap_remapRw_matches {m : Memory} {h_rest : GroundHeap}
    {oldBase newBase : BitVec 64} {oldBs : List (BitVec 8)} {newAligned : Nat}
    (hd_old : (rwGroundHeap oldBase oldBs).Disjoint h_rest)
    (hm : ((rwGroundHeap oldBase oldBs).union h_rest).Matches m)
    (hvalid_new : ValidMmapAddr (m.unmapNonFrozen oldBase oldBs.length) newBase newAligned) :
    let newBs := oldBs.take newAligned ++ List.replicate (newAligned - oldBs.length) 0#8
    (rwGroundHeap newBase newBs).Disjoint h_rest ∧
    ((rwGroundHeap newBase newBs).union h_rest).Matches
      (m.remapRw oldBase oldBs.length newBase newAligned) := by
  intro newBs
  have hnewBs_len : newBs.length = newAligned := by
    dsimp only [newBs]; simp only [List.length_append, List.length_take, List.length_replicate]; omega
  have hcm_new : (m.unmapNonFrozen oldBase oldBs.length).canMap newBase newAligned = true :=
    hvalid_new.2.2.2.2.2
  have hm_old : (rwGroundHeap oldBase oldBs).Matches m := GroundHeap.matches_union_left hd_old hm
  have hm_rest : h_rest.Matches m := GroundHeap.matches_union_right hd_old hm
  have hrest_out_old : ∀ a c, h_rest.phys a = some c → ¬ (a - oldBase).toNat < oldBs.length := by
    intro a c hc hlt
    rcases hd_old.1 a with h1 | h2 | ⟨_, hro, _⟩
    · simp only [rwGroundHeap, hlt, ↓reduceDIte] at h1; cases h1
    · rw [hc] at h2; cases h2
    · simp only [rwGroundHeap, hlt, ↓reduceDIte] at hro; cases hro
  have hrest_out_new : ∀ a c, h_rest.phys a = some c → ¬ (a - newBase).toNat < newAligned := by
    intro a c hc hlt
    have hunm : (m.unmapNonFrozen oldBase oldBs.length).perm a = none := by
      simpa using allPerm_at_sub hcm_new hlt
    rw [unmapNonFrozen_perm] at hunm
    have hnot_old := hrest_out_old a c hc
    simp only [hnot_old, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hunm
    have hmap := groundHeap_phys_mapped hm_rest hc
    rw [hunm] at hmap; cases hmap
  have hd_new : (rwGroundHeap newBase newBs).Disjoint h_rest := by
    refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
    by_cases ha : (a - newBase).toNat < newBs.length
    · right; left
      cases hc : h_rest.phys a with
      | none => rfl
      | some c => exact absurd (hnewBs_len ▸ ha) (hrest_out_new a c hc)
    · left; simp only [rwGroundHeap, ha, ↓reduceDIte]
  refine ⟨hd_new, GroundHeap.union_matches hd_new ?_ ?_⟩
  · refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have hlt_new : (a - newBase).toNat < newAligned := hnewBs_len ▸ hlt
      have hunm : (m.unmapNonFrozen oldBase oldBs.length).perm a = none := by
        simpa using allPerm_at_sub hcm_new hlt_new
      have hnf_a : (m.perm a).frozen = false := by
        rw [unmapNonFrozen_perm] at hunm
        cases hfr : (m.perm a).frozen with
        | false => rfl
        | true =>
          simp only [hfr, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hunm
          rw [hunm] at hfr; cases hfr
      have hcell : (m.remapRw oldBase oldBs.length newBase newAligned).cells a =
          some (some (Perm.rw,
            if (a - newBase).toNat < oldBs.length then
              { lazyFree := m.isLazyFree (oldBase + BitVec.ofNat 64 (a - newBase).toNat),
                anon := m.isAnon (oldBase + BitVec.ofNat 64 (a - newBase).toNat) }
            else {}),
            if (a - newBase).toNat < oldBs.length then
              m.read8 (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
            else 0#8) := by
        dsimp only [Mem.remapRw]
        simp only [hnf_a, hlt_new, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt_old : (a - newBase).toNat < oldBs.length
      · let off := (a - newBase).toNat
        let src := oldBase + BitVec.ofNat 64 off
        have hsub_src : (src - oldBase).toNat = off := by
          have : src - oldBase = BitVec.ofNat 64 off := by dsimp only [src]; bv_omega
          rw [this, BitVec.toNat_ofNat]
          have hlt64 : off < 2 ^ 64 := by
            have : newAligned ≤ USER_VA_LIMIT := by have := hvalid_new.2.2.2.2.1; omega
            have : USER_VA_LIMIT < 2 ^ 64 := by decide
            omega
          exact Nat.mod_eq_of_lt hlt64
        have hsrc_old : (rwGroundHeap oldBase oldBs).phys src = some (.rw (oldBs[off]'hlt_old)) := by
          dsimp only [rwGroundHeap]
          have h1 : (src - oldBase).toNat < oldBs.length := by rw [hsub_src]; exact hlt_old
          simp only [h1, ↓reduceDIte]
          congr 2; simp only [hsub_src]
        have hsrc_m := hm_old.1 src (.rw (oldBs[off]'hlt_old)) hsrc_old
        have hnew_idx : newBs[off]'hlt = oldBs[off]'hlt_old := by
          dsimp only [newBs]
          rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp [List.getElem_take]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Mem.read8, hcell, hlt_old, ↓reduceIte]
          exact hsrc_m.1.trans hnew_idx.symm
        · simp only [Mem.perm, hcell]
        · simp only [AsmCore.Mem.isLazyFree, hcell, hlt_old, ↓reduceIte]
          exact hsrc_m.2.2
      · have hnew_idx : newBs[(a - newBase).toNat]'hlt = 0#8 := by
          dsimp only [newBs]
          have hlen_take : (oldBs.take newAligned).length = oldBs.length := by
            rw [List.length_take]; omega
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_replicate]
        refine ⟨?_, ?_, ?_⟩
        · simp only [Mem.read8, hcell, hlt_old, ↓reduceIte, hnew_idx]
        · simp only [Mem.perm, hcell]
        · simp only [AsmCore.Mem.isLazyFree, hcell, hlt_old, ↓reduceIte]
    · cases hc
  · refine ⟨fun a c hc => ?_, hm_rest.2⟩
    have hnot_old := hrest_out_old a c hc
    have hnot_new := hrest_out_new a c hc
    have hcell : (m.remapRw oldBase oldBs.length newBase newAligned).cells a = m.cells a := by
      dsimp only [Mem.remapRw]
      cases hfr : (m.perm a).frozen with
      | true => simp only [↓reduceIte]
      | false => simp only [Bool.false_eq_true, hnot_new, hnot_old, ↓reduceIte]
    have h1 := hm_rest.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem groundHeap_unmapNonFrozen_matches {m : Memory} {h_free h_rest : GroundHeap}
    {addr : BitVec 64} {size : Nat}
    (hd : h_free.Disjoint h_rest)
    (hm : (h_free.union h_rest).Matches m)
    (hcover : ∀ a, (a - addr).toNat < size →
      h_free.phys a ≠ none ∧ ∀ b, h_free.phys a ≠ some (.ro b)) :
    h_rest.Matches (m.unmapNonFrozen addr size) := by
  have hm_rest : h_rest.Matches m := GroundHeap.matches_union_right hd hm
  refine ⟨fun a c hc => ?_, hm_rest.2⟩
  have hnot : ¬ (a - addr).toNat < size := fun hlt => by
    have ⟨hne, hnro⟩ := hcover a hlt
    rcases hd.1 a with h1 | h2 | ⟨b, hro, _⟩
    · exact hne h1
    · rw [hc] at h2; cases h2
    · exact hnro b hro
  have hcell : (m.unmapNonFrozen addr size).cells a = m.cells a := by
    dsimp only [Mem.unmapNonFrozen]
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have h1 := hm_rest.1 a c hc
  cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

theorem rwGroundHeap_writeBytes_matches {m : Memory} {h_rest : GroundHeap}
    {buf : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hlen : oldBs.length = newBs.length)
    (hlen64 : newBs.length ≤ 2 ^ 64)
    (hd : (rwGroundHeap buf oldBs).Disjoint h_rest)
    (hm : ((rwGroundHeap buf oldBs).union h_rest).Matches m) :
    (rwGroundHeap buf newBs).Disjoint h_rest ∧
    ((rwGroundHeap buf newBs).union h_rest).Matches (m.writeBytes buf newBs) := by
  have hm_old : (rwGroundHeap buf oldBs).Matches m := GroundHeap.matches_union_left hd hm
  have hm_rest : h_rest.Matches m := GroundHeap.matches_union_right hd hm
  have hd_new : (rwGroundHeap buf newBs).Disjoint h_rest := by
    refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩
    rcases hd.1 a with h1 | h2 | ⟨_, hro, _⟩
    · left
      dsimp only [rwGroundHeap] at h1 ⊢
      split at h1
      · cases h1
      · next hnot =>
        have hnot' : ¬ (a - buf).toNat < newBs.length := by omega
        simp only [hnot', ↓reduceDIte]
    · exact Or.inr (Or.inl h2)
    · dsimp only [rwGroundHeap] at hro
      split at hro <;> cases hro
  have hwrite_in : ∀ (k : Nat) (b0 : BitVec 64) (bs : List (BitVec 8)) (mem0 : Memory),
      bs.length ≤ 2 ^ 64 →
      (∀ i < bs.length, mem0.perm (b0 + BitVec.ofNat 64 i) = some Perm.rw) →
      (hk : k < bs.length) →
      (mem0.writeBytes b0 bs).read8 (b0 + BitVec.ofNat 64 k) = bs[k]'hk ∧
      (mem0.writeBytes b0 bs).perm (b0 + BitVec.ofNat 64 k) = some Perm.rw ∧
      (mem0.writeBytes b0 bs).isLazyFree (b0 + BitVec.ofNat 64 k) = false := by
    intro k b0 bs; induction bs generalizing k b0 with
    | nil => intro _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
    | cons b rest ih =>
      intro mem0 hle hperm hk
      unfold Mem.writeBytes
      cases k with
      | zero =>
        have hnot_rest : ∀ (m1 : Memory) (b1 : BitVec 64) (rs : List (BitVec 8)),
            rs.length < 2 ^ 64 →
            ∀ x, ¬ (x - b1).toNat < rs.length → (m1.writeBytes b1 rs).cells x = m1.cells x := by
          intro m1 b1 rs; induction rs generalizing m1 b1 with
          | nil => intro _ _ _; rfl
          | cons r rs' ihr =>
            intro hrs x hnx
            unfold Mem.writeBytes
            have hne : x ≠ b1 := by
              intro h; subst h; simp at hnx
            have hnx' : ¬ (x - (b1 + 1#64)).toNat < rs'.length := by
              intro hlt
              have h1 : (x - b1).toNat = (x - (b1 + 1#64)).toNat + 1 := by
                have hdiff : x - b1 = (x - (b1 + 1#64)) + 1#64 := by bv_omega
                rw [hdiff, BitVec.toNat_add]
                simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at hrs; omega)
              simp only [List.length_cons] at hnx; omega
            rw [ihr (m1.write8 b1 r) (b1 + 1#64) (by simp only [List.length_cons] at hrs; omega) x hnx']
            dsimp only [Mem.write8]
            simp only [hne, ↓reduceIte]
        have hnot0 : ¬ (b0 - (b0 + 1#64)).toNat < rest.length := by
          have : b0 - (b0 + 1#64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by bv_omega
          rw [this, BitVec.toNat_ofNat]; simp only [List.length_cons] at hle; omega
        have hcells := hnot_rest (mem0.write8 b0 b) (b0 + 1#64) rest (by simp only [List.length_cons] at hle; omega) b0 hnot0
        have hp0 : mem0.perm b0 = some Perm.rw := by simpa using hperm 0 (by simp)
        have h0_cell : (mem0.write8 b0 b).cells b0 = some (some (Perm.rw, { lazyFree := false, anon := mem0.isAnon b0 }), b) := by
          dsimp only [Mem.write8]; simp only [↓reduceIte]
          unfold Mem.perm at hp0
          cases hc : mem0.cells b0 with
          | none => rw [hc] at hp0; cases hp0
          | some p =>
            rcases p with ⟨op, _⟩
            cases op with
            | none => rw [hc] at hp0; cases hp0
            | some pv =>
              rcases pv with ⟨pr, vm0⟩
              rw [hc] at hp0; injection hp0 with hp'; subst hp'
              simp [AsmCore.Mem.isAnon, hc, VmMeta.onWrite]
        simp [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcells, h0_cell]
      | succ j =>
        have h1 := ih j (b0 + 1#64) (mem0.write8 b0 b) (by simp only [List.length_cons] at hle; omega)
          (fun i hi => by
            rw [AtomSep.LinuxMem.write8_perm]
            have hadd : (b0 + 1#64) + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (i + 1) := by
              rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add i 1).symm
            rw [hadd]; exact hperm (i + 1) (by simp only [List.length_cons]; omega))
          (by simp only [List.length_cons] at hk; omega)
        have hadd : (b0 + 1#64) + BitVec.ofNat 64 j = b0 + BitVec.ofNat 64 (j + 1) := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add j 1).symm
        simpa [hadd] using h1
  have hwrite_out : ∀ (b0 : BitVec 64) (bs : List (BitVec 8)) (mem0 : Memory),
      bs.length ≤ 2 ^ 64 →
      ∀ x, ¬ (x - b0).toNat < bs.length → (mem0.writeBytes b0 bs).cells x = mem0.cells x := by
    intro b0 bs; induction bs generalizing b0 with
    | nil => intro _ _ _ _; rfl
    | cons b rest ih =>
      intro mem0 hle x hnx
      unfold Mem.writeBytes
      have hne : x ≠ b0 := by intro h; subst h; simp at hnx
      have hnx' : ¬ (x - (b0 + 1#64)).toNat < rest.length := by
        intro hlt
        have h1 : (x - b0).toNat = (x - (b0 + 1#64)).toNat + 1 := by
          have hdiff : x - b0 = (x - (b0 + 1#64)) + 1#64 := by bv_omega
          rw [hdiff, BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at hle; omega)
        simp only [List.length_cons] at hnx; omega
      rw [ih (b0 + 1#64) (mem0.write8 b0 b) (by simp only [List.length_cons] at hle; omega) x hnx']
      dsimp only [Mem.write8]
      simp only [hne, ↓reduceIte]
  have hperm_buf : ∀ i < newBs.length, m.perm (buf + BitVec.ofNat 64 i) = some Perm.rw := by
    intro i hi
    have hi_old : i < oldBs.length := hlen.symm ▸ hi
    have hsub : ((buf + BitVec.ofNat 64 i) - buf).toNat = i := by
      have : (buf + BitVec.ofNat 64 i) - buf = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcell : (rwGroundHeap buf oldBs).phys (buf + BitVec.ofNat 64 i) = some (.rw (oldBs[i]'hi_old)) := by
      dsimp only [rwGroundHeap]
      have hlt : ((buf + BitVec.ofNat 64 i) - buf).toNat < oldBs.length := by rw [hsub]; exact hi_old
      simp only [hlt, ↓reduceDIte]
      congr 2; simp only [hsub]
    exact (hm_old.1 _ _ hcell).2.1
  refine ⟨hd_new, GroundHeap.union_matches hd_new ?_ ?_⟩
  · refine ⟨fun a c hc => ?_, rwGroundHeap_ghostValid _ _⟩
    dsimp only [rwGroundHeap] at hc
    split at hc
    · next hlt =>
      cases hc
      have ha_eq : buf + BitVec.ofNat 64 (a - buf).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      have hw := hwrite_in (a - buf).toNat buf newBs m hlen64 hperm_buf hlt
      rw [ha_eq] at hw
      exact hw
    · cases hc
  · refine ⟨fun a c hc => ?_, hm_rest.2⟩
    have hnot : ¬ (a - buf).toNat < newBs.length := fun hlt => by
      rcases hd_new.1 a with h1 | h2 | ⟨_, hro, _⟩
      · simp only [rwGroundHeap, hlt, ↓reduceDIte] at h1; cases h1
      · rw [hc] at h2; cases h2
      · simp only [rwGroundHeap, hlt, ↓reduceDIte] at hro; cases hro
    have hcell := hwrite_out buf newBs m hlen64 a hnot
    have h1 := hm_rest.1 a c hc
    cases c <;> simpa [Mem.read8, Mem.perm, AsmCore.Mem.isLazyFree, hcell] using h1

/-- Exact splitting / joining of contiguous writable byte ranges in `rwGroundHeap`. -/
theorem rwGroundHeap_append (base : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    (rwGroundHeap base bs1).Disjoint (rwGroundHeap (base + BitVec.ofNat 64 bs1.length) bs2) ∧
    (rwGroundHeap base bs1).union (rwGroundHeap (base + BitVec.ofNat 64 bs1.length) bs2) =
      rwGroundHeap base (bs1 ++ bs2) := by
  have hsub_shift : ∀ a : BitVec 64,
      ¬ (a - base).toNat < bs1.length →
      (a - (base + BitVec.ofNat 64 bs1.length)).toNat = (a - base).toNat - bs1.length := by
    intro a hge
    have hdiff : a - (base + BitVec.ofNat 64 bs1.length) = (a - base) - BitVec.ofNat 64 bs1.length := by
      bv_omega
    rw [hdiff, BitVec.toNat_sub]
    have hlt64 : bs1.length < 2 ^ 64 := by
      have : (a - base).toNat < 2 ^ 64 := (a - base).isLt
      omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hlt2 : (a - base).toNat < 2 ^ 64 := (a - base).isLt
    have heq : 2 ^ 64 - bs1.length + (a - base).toNat = 2 ^ 64 + ((a - base).toNat - bs1.length) := by
      omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsub_lt : ∀ a : BitVec 64,
      (a - base).toNat < bs1.length →
      ¬ (a - (base + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
    intro a hlt hlt2
    have hdiff : a - (base + BitVec.ofNat 64 bs1.length) = (a - base) - BitVec.ofNat 64 bs1.length := by
      bv_omega
    rw [hdiff, BitVec.toNat_sub] at hlt2
    have hlt64 : bs1.length < 2 ^ 64 := by
      have : (a - base).toNat < 2 ^ 64 := (a - base).isLt
      omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hlt2
    have hmod : (2 ^ 64 - bs1.length + (a - base).toNat) % 2 ^ 64 =
        2 ^ 64 - bs1.length + (a - base).toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hlt2
    omega
  refine ⟨⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h' => by rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> nomatch h1⟩, ?_⟩
  · by_cases h1 : (a - base).toNat < bs1.length
    · right; left
      have h2 := hsub_lt a h1
      simp only [rwGroundHeap, h2, ↓reduceDIte]
    · left
      simp only [rwGroundHeap, h1, ↓reduceDIte]
  · unfold GroundHeap.union rwGroundHeap
    congr 1
    funext a
    by_cases ha1 : (a - base).toNat < bs1.length
    · have ha12 : (a - base).toNat < (bs1 ++ bs2).length := by simp only [List.length_append]; omega
      simp only [ha1, ha12, ↓reduceDIte, List.getElem_append_left ha1]
    · simp only [ha1, ↓reduceDIte]
      have hs := hsub_shift a ha1
      by_cases ha2 : (a - (base + BitVec.ofNat 64 bs1.length)).toNat < bs2.length
      · have ha12 : (a - base).toNat < (bs1 ++ bs2).length := by simp only [List.length_append]; omega
        simp only [ha2, ha12, ↓reduceDIte]
        congr 2
        rw [List.getElem_append_right (by omega)]
        simp only [hs]
      · have ha12 : ¬ (a - base).toNat < (bs1 ++ bs2).length := by simp only [List.length_append]; omega
        simp only [ha2, ha12, ↓reduceDIte]

/-- Exact separation-logic embedding of `rwGroundHeap base bs` as `ptsTo base .full bs`. -/
theorem rwGroundHeap_holdsExact_ptsTo (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact (rwGroundHeap base bs) (ptsTo base .full bs) :=
  GroundHoldsExact.ptsTo_full base bs hlen

/-! ## 4. Explicit VM-Metadata-Coupled Framing Invariant & Composable `AllocCtExec` -/

/-- Explicit VM-metadata-coupled framing invariant for `EnvModel.linuxAlloc` executions under
    `model`: couples the 7 public VM-metadata fields (`AllocVmPub`), the accumulated projected
    effect trace `tr` (`ctTrace? tr = some ct` under `model.stepEffects`), frozen code/rodata
    preservation (`KeepsFrozen`), well-formedness (`UserVaMappedMem`, `SigStateInvState`),
    architectural environment (`tpidrEl0`, `exclFails`, `dit`), and disjoint caller frame `h_fr`
    against the subroutine's owned `GroundHeap` `h_own`. -/
structure AllocVmFrameInv (model : LeakageModel) (s0 : State) (h_fr : GroundHeap)
    (pc : BitVec 64) (vm : AllocVmPub) (ct : List Effect) (dit : Bool)
    (s : State) (tr : List Effect) (h_own : GroundHeap) : Prop where
  running      : s.status = .Running
  pc_eq        : s.pc = pc
  vm_eq        : AllocVmPub.ofState s = vm
  ct_eq        : ctTrace? tr = some ct
  dit_eq       : s.dit = dit
  keepsFrozen  : KeepsFrozen s0.mem s.mem
  userVa       : UserVaMappedMem s.mem
  sigInv       : SigStateInvState s
  fpcr_eq      : s.fpcr = 0#32
  pendingMovprfx_none : s.sve.pendingMovprfx = none
  tpidr_eq      : s.tpidrEl0 = s0.tpidrEl0
  exclFails_eq  : s.exclFails = s0.exclFails
  fpsr_eq       : s.fpsr = s0.fpsr
  icache_synced : ∀ a, (s0.mem.perm a).frozen = true → s0.icache a = .synced → s.icache a = .synced
  disjoint_fr   : h_own.Disjoint h_fr
  matches_mem   : (h_own.union h_fr).Matches s.mem

/-- Shrink the owned `GroundHeap` inside `AllocVmFrameInv` along any `GroundHeap.Sub` witness,
    preserving the disjoint caller frame `h_fr` and all VM-metadata / trace couplings. -/
theorem AllocVmFrameInv.mono_own {model : LeakageModel} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {s : State} {tr : List Effect} {h_own h_own' : GroundHeap}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hsub : h_own'.Sub h_own) :
    AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own' :=
  { running := hinv.running
    pc_eq := hinv.pc_eq
    vm_eq := hinv.vm_eq
    ct_eq := hinv.ct_eq
    dit_eq := hinv.dit_eq
    keepsFrozen := hinv.keepsFrozen
    userVa := hinv.userVa
    sigInv := hinv.sigInv
    fpcr_eq := hinv.fpcr_eq
    pendingMovprfx_none := hinv.pendingMovprfx_none
    tpidr_eq := hinv.tpidr_eq
    exclFails_eq := hinv.exclFails_eq
    fpsr_eq := hinv.fpsr_eq
    icache_synced := hinv.icache_synced
    disjoint_fr := GroundHeap.sub_disjoint_left hsub hinv.disjoint_fr
    matches_mem := GroundHeap.sub_union_matches_left hsub hinv.disjoint_fr hinv.matches_mem }

/-- Parameterized composable oracle-coupled constant-time execution judgment under `model`
    and an allocator `EnvModel` (such as `EnvModel.linuxAlloc` or `EnvModel.linuxAllocRand`). -/
def AllocCtExecFor (envM : EnvModel) (model : LeakageModel) (oracle : envM.Oracle)
    (s0 : State) (h_fr : GroundHeap)
    (pc : BitVec 64) (vm : AllocVmPub) (ct : List Effect) (dit : Bool)
    (P : State → GroundHeap → Prop)
    (Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop) : Prop :=
  ∀ s tr h_own,
    AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own →
    P s h_own →
    ModelStepReaches model envM oracle
      (fun sf tr' =>
        ∃ pc' vm' ct' dit' h_post,
          AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h_post ∧
          Q pc' vm' ct' dit' sf h_post)
      s tr

/-- Composable oracle-coupled constant-time execution judgment under `model` and
    `EnvModel.linuxAlloc` for a fixed valid allocator oracle `oracle`, entry state `s0`, and
    caller frame `h_fr`. -/
abbrev AllocCtExec := AllocCtExecFor EnvModel.linuxAlloc

/-- Composable oracle-coupled constant-time execution judgment under `model` and
    `EnvModel.linuxAllocRand` (permitting allocator syscalls and strictly demonic
    `SYS_getrandom`). -/
abbrev AllocCtExecRand := AllocCtExecFor EnvModel.linuxAllocRand

namespace AllocCtExecFor

theorem ret {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop} :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc ∧ vm' = vm ∧ ct' = ct ∧ dit' = dit ∧ P sf h_post) :=
  fun _ _ h_own hinv hP => .here ⟨pc, vm, ct, dit, h_own, hinv, rfl, rfl, rfl, rfl, hP⟩

theorem conseq {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h → P' s h → P s h)
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf tr' h,
      AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h →
      Q pc' vm' ct' dit' sf h → Q' pc' vm' ct' dit' sf h) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P' Q' :=
  fun s tr h_own hinv hP' =>
    (h1 s tr h_own hinv (hpre s tr h_own hinv hP')).mono
      fun sf tr' ⟨pc', vm', ct', dit', h_post, hinv', hq⟩ =>
        ⟨pc', vm', ct', dit', h_post, hinv', hpost pc' vm' ct' dit' sf tr' h_post hinv' hq⟩

/-- Consequence rule allowing the postcondition to drop unused owned heap (`h_post'.Sub h_post`),
    for example after peeling `ptsTo` out of `GroundHoldsAt` from `of_reachesEff`. -/
theorem conseq_shrink {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h → P' s h → P s h)
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf tr' h,
      AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h →
      Q pc' vm' ct' dit' sf h →
      ∃ h', h'.Sub h ∧ Q' pc' vm' ct' dit' sf h') :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P' Q' :=
  fun s tr h_own hinv hP' =>
    (h1 s tr h_own hinv (hpre s tr h_own hinv hP')).mono
      fun sf tr' ⟨pc', vm', ct', dit', h_post, hinv', hq⟩ =>
        let ⟨h_post', hsub, hq'⟩ := hpost pc' vm' ct' dit' sf tr' h_post hinv' hq
        ⟨pc', vm', ct', dit', h_post', hinv'.mono_own hsub, hq'⟩

theorem bind {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P M)
    (h2 : ∀ pc1 vm1 ct1 dit1,
      AllocCtExecFor envM model oracle s0 h_fr pc1 vm1 ct1 dit1 (M pc1 vm1 ct1 dit1) Q) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q := by
  intro s tr h_own hinv hP
  have hr1 := h1 s tr h_own hinv hP
  have hbind : ∀ {done1 done2 : State → List Effect → Prop} {st : State} {tr0 : List Effect},
      ModelStepReaches model envM oracle done1 st tr0 →
      (∀ sf tr', done1 sf tr' → ModelStepReaches model envM oracle done2 sf tr') →
      ModelStepReaches model envM oracle done2 st tr0 := by
    intro done1 done2 st tr0 h hcont
    induction h with
    | here hd => exact hcont _ _ hd
    | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs'
  exact hbind hr1 fun sf tr' ⟨pc1, vm1, ct1, dit1, h1_own, hinv1, hM⟩ =>
    h2 pc1 vm1 ct1 dit1 sf tr' h1_own hinv1 hM

theorem bind_fixed {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc pc1 : BitVec 64} {vm vm1 : AllocVmPub} {ct ct1 : List Effect} {dit dit1 : Bool}
    {P M : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h =>
        pc' = pc1 ∧ vm' = vm1 ∧ ct' = ct1 ∧ dit' = dit1 ∧ M sf h))
    (h2 : AllocCtExecFor envM model oracle s0 h_fr pc1 vm1 ct1 dit1 M Q) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q :=
  bind h1 fun _ _ _ _ s tr h_own hinv ⟨hpc, hvm, hct, hdit, hM⟩ => by
    subst hpc; subst hvm; subst hct; subst hdit
    exact h2 s tr h_own hinv hM

/-- State- and heap-introspecting sequential composition for `AllocCtExec` / `AllocCtExecRand`,
    allowing the continuation `h2` to destructure existential witnesses (such as fresh `base`,
    `randBytes`, or `h_prev`) carried by the intermediate postcondition `M`. -/
theorem bind_state {envM : EnvModel} {model : LeakageModel} {oracle : envM.Oracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P M)
    (h2 : ∀ pc1 vm1 ct1 dit1 st1 h1,
      M pc1 vm1 ct1 dit1 st1 h1 →
      AllocCtExecFor envM model oracle s0 h_fr pc1 vm1 ct1 dit1 (fun st h => st = st1 ∧ h = h1) Q) :
    AllocCtExecFor envM model oracle s0 h_fr pc vm ct dit P Q :=
  bind h1 fun pc1 vm1 ct1 dit1 st1 tr1 h1 hinv1 hM =>
    h2 pc1 vm1 ct1 dit1 st1 h1 hM st1 tr1 h1 hinv1 ⟨rfl, rfl⟩

/-- Lift any `AllocCtExec` (`EnvModel.linuxAlloc`) derivation cleanly into `AllocCtExecRand`
    (`EnvModel.linuxAllocRand`) without duplicating allocator or non-syscall stepping rules. -/
theorem toRand {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h : AllocCtExec model oracle s0 h_fr pc vm ct dit P Q) :
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit P Q :=
  fun s tr h_own hinv hP =>
    ModelStepReaches.linuxAlloc_to_linuxAllocRand
      (fun _ _ _ ⟨_, _, _, _, _, hinv', _⟩ hst => by rw [hinv'.running] at hst; cases hst)
      (h s tr h_own hinv hP)

end AllocCtExecFor

namespace AllocCtExec

export AllocCtExecFor (ret toRand)

theorem conseq {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h → P' s h → P s h)
    (h1 : AllocCtExec model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf tr' h,
      AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h →
      Q pc' vm' ct' dit' sf h → Q' pc' vm' ct' dit' sf h) :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P' Q' :=
  AllocCtExecFor.conseq hpre h1 hpost

theorem conseq_shrink {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h → P' s h → P s h)
    (h1 : AllocCtExec model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf tr' h,
      AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h →
      Q pc' vm' ct' dit' sf h →
      ∃ h', h'.Sub h ∧ Q' pc' vm' ct' dit' sf h') :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P' Q' :=
  AllocCtExecFor.conseq_shrink hpre h1 hpost

theorem bind {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExec model oracle s0 h_fr pc vm ct dit P M)
    (h2 : ∀ pc1 vm1 ct1 dit1,
      AllocCtExec model oracle s0 h_fr pc1 vm1 ct1 dit1 (M pc1 vm1 ct1 dit1) Q) :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P Q :=
  AllocCtExecFor.bind h1 h2

theorem bind_fixed {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc pc1 : BitVec 64} {vm vm1 : AllocVmPub} {ct ct1 : List Effect} {dit dit1 : Bool}
    {P M : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExec model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h =>
        pc' = pc1 ∧ vm' = vm1 ∧ ct' = ct1 ∧ dit' = dit1 ∧ M sf h))
    (h2 : AllocCtExec model oracle s0 h_fr pc1 vm1 ct1 dit1 M Q) :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P Q :=
  AllocCtExecFor.bind_fixed h1 h2

theorem bind_state {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExec model oracle s0 h_fr pc vm ct dit P M)
    (h2 : ∀ pc1 vm1 ct1 dit1 st1 h1,
      M pc1 vm1 ct1 dit1 st1 h1 →
      AllocCtExec model oracle s0 h_fr pc1 vm1 ct1 dit1 (fun st h => st = st1 ∧ h = h1) Q) :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P Q :=
  AllocCtExecFor.bind_state h1 h2

end AllocCtExec

namespace AllocCtExecRand

export AllocCtExecFor (ret)

theorem conseq {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h → P' s h → P s h)
    (h1 : AllocCtExecRand model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf tr' h,
      AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h →
      Q pc' vm' ct' dit' sf h → Q' pc' vm' ct' dit' sf h) :
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit P' Q' :=
  AllocCtExecFor.conseq hpre h1 hpost

theorem conseq_shrink {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P P' : State → GroundHeap → Prop}
    {Q Q' : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hpre : ∀ s tr h, AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h → P' s h → P s h)
    (h1 : AllocCtExecRand model oracle s0 h_fr pc vm ct dit P Q)
    (hpost : ∀ pc' vm' ct' dit' sf tr' h,
      AllocVmFrameInv model s0 h_fr pc' vm' ct' dit' sf tr' h →
      Q pc' vm' ct' dit' sf h →
      ∃ h', h'.Sub h ∧ Q' pc' vm' ct' dit' sf h') :
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit P' Q' :=
  AllocCtExecFor.conseq_shrink hpre h1 hpost

theorem bind {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecRand model oracle s0 h_fr pc vm ct dit P M)
    (h2 : ∀ pc1 vm1 ct1 dit1,
      AllocCtExecRand model oracle s0 h_fr pc1 vm1 ct1 dit1 (M pc1 vm1 ct1 dit1) Q) :
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit P Q :=
  AllocCtExecFor.bind h1 h2

theorem bind_fixed {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc pc1 : BitVec 64} {vm vm1 : AllocVmPub} {ct ct1 : List Effect} {dit dit1 : Bool}
    {P M : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecRand model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h =>
        pc' = pc1 ∧ vm' = vm1 ∧ ct' = ct1 ∧ dit' = dit1 ∧ M sf h))
    (h2 : AllocCtExecRand model oracle s0 h_fr pc1 vm1 ct1 dit1 M Q) :
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit P Q :=
  AllocCtExecFor.bind_fixed h1 h2

theorem bind_state {model : LeakageModel} {oracle : AllocOracle} {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {P : State → GroundHeap → Prop}
    {M Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (h1 : AllocCtExecRand model oracle s0 h_fr pc vm ct dit P M)
    (h2 : ∀ pc1 vm1 ct1 dit1 st1 h1,
      M pc1 vm1 ct1 dit1 st1 h1 →
      AllocCtExecRand model oracle s0 h_fr pc1 vm1 ct1 dit1 (fun st h => st = st1 ∧ h = h1) Q) :
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit P Q :=
  AllocCtExecFor.bind_state h1 h2

end AllocCtExecRand

namespace AllocCtExec

private theorem noSvcEffects_of_ctTrace_noSvc {eff ct : List Effect}
    (hct : ctTrace? eff = some ct)
    (hno : ∀ e ∈ ct, match e with | .svcObs _ _ => False | .syscall _ => False | _ => True) :
    noSvcEffects eff := by
  intro e he
  induction eff generalizing ct with
  | nil => cases he
  | cons a tl ih =>
    rw [ctTrace?_cons] at hct
    cases ha : ctEffect? a with
    | none => simp [ha] at hct
    | some a' =>
      cases htl : ctTrace? tl with
      | none => simp [ha, htl] at hct
      | some tl' =>
        simp only [ha, htl, Option.some.injEq] at hct
        subst hct
        rcases List.mem_cons.mp he with rfl | hmem
        · have ha' := hno a' (List.mem_cons_self ..)
          cases e with
          | svcObs _ _ => simp [ctEffect?] at ha; subst ha; exact False.elim ha'
          | syscall _ =>
            unfold ctEffect? at ha
            split at ha <;> cases ha <;> exact False.elim ha'
          | varTime => simp [ctEffect?] at ha
          | _ => rfl
        · exact ih htl (fun x hx => hno x (List.mem_cons_of_mem a' hx)) hmem

private theorem execInstCore_rel_vm_os_icache {inst : Instr} {s s' : State}
    (hex : (execInstCore inst s).Rel s') :
    AllocVmPub.ofState s' = AllocVmPub.ofState s ∧ s'.os = s.os ∧
    (∀ a, s.icache a = .synced → s'.icache a = .synced) := by
  unfold execInstCore at hex
  split at hex
  · dsimp only [] at hex
    split at hex
    · simp only [ExecResult.Rel] at hex; subst hex
      exact ⟨rfl, rfl, fun _ h => h⟩
    · split at hex
      · simp only [ExecResult.Rel] at hex; subst hex
        exact ⟨rfl, rfl, fun _ h => h⟩
      · rcases hex with ⟨_, rfl⟩
        exact ⟨rfl, rfl, fun _ h => h⟩
  · simp only [ExecResult.Rel] at hex; subst hex
    exact ⟨execInstPure_allocVmPub inst s, execInstPure_os_eq inst s,
      fun _ h => execInstPure_icache_synced inst h⟩

private theorem execInst_rel_vm_os_icache {inst : Instr} {s s' : State}
    (hex : (execInst inst s).Rel s') :
    AllocVmPub.ofState s' = AllocVmPub.ofState s ∧ s'.os = s.os ∧
    (∀ a, s.icache a = .synced → s'.icache a = .synced) := by
  unfold execInst at hex
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    rw [hmp] at hex; dsimp only [] at hex
    exact execInstCore_rel_vm_os_icache hex
  | some mp =>
    rw [hmp] at hex; dsimp only [] at hex
    split at hex
    · have h := execInstCore_rel_vm_os_icache hex
      exact ⟨h.1, h.2.1, h.2.2⟩
    · simp only [ExecResult.Rel] at hex; subst hex
      exact ⟨rfl, rfl, fun _ h => h⟩

private theorem stepReachesTrace_nonSvc_inv
    {sInit : State} {done : State → List Effect → Prop}
    (hnoSvc : ∀ sf eff, done sf eff → noSvcEffects eff)
    (hreach : StepReachesTrace Program.pureMem done sInit []) :
    StepReachesTrace Program.pureMem
      (fun sf eff =>
        done sf eff ∧
        AllocVmPub.ofState sf = AllocVmPub.ofState sInit ∧
        KeepsFrozen sInit.mem sf.mem ∧
        sf.os = sInit.os ∧
        (∀ a, sInit.icache a = .synced → sf.icache a = .synced)) sInit [] := by
  have hgen : ∀ (s : State) (eff : List Effect),
      StepReachesTrace Program.pureMem done s eff →
      AllocVmPub.ofState s = AllocVmPub.ofState sInit →
      KeepsFrozen sInit.mem s.mem →
      s.os = sInit.os →
      (∀ a, sInit.icache a = .synced → s.icache a = .synced) →
      StepReachesTrace Program.pureMem
        (fun sf eff =>
          done sf eff ∧
          AllocVmPub.ofState sf = AllocVmPub.ofState sInit ∧
          KeepsFrozen sInit.mem sf.mem ∧
          sf.os = sInit.os ∧
          (∀ a, sInit.icache a = .synced → sf.icache a = .synced)) s eff := by
    intro s eff hsr
    induction hsr with
    | @here sf eff hd =>
      intro hvm hkf hos hic_s
      exact .here ⟨hd, hvm, hkf, hos, hic_s⟩
    | @step s eff hrun hprog hnext ih =>
      intro hvm hkf hos hic_s
      obtain ⟨s1, hs1⟩ := hprog
      obtain ⟨sf0, suf0, hdone0⟩ := stepReachesTrace_exists_done_prefix (hnext s1 hs1)
      have hnoSvc0 : noSvcEffects (eff ++ Arm64.stepEffects Program.pureMem s s1 ++ suf0) :=
        hnoSvc sf0 _ hdone0
      have hnoSvc_step : noSvcEffects (Arm64.stepEffects Program.pureMem s s1) :=
        fun e he => hnoSvc0 e (List.mem_append_left _ (List.mem_append_right _ he))
      have hnsvc : Program.pureMem.fetchState s ≠ some (.system false 0#16) :=
        not_svc_of_noSvcEffects_step hnoSvc_step
      refine .step hrun ⟨s1, hs1⟩ fun s' hs' => ?_
      have hpres : AllocVmPub.ofState s' = AllocVmPub.ofState s ∧ s'.os = s.os ∧
          (∀ a, sInit.icache a = .synced → s'.icache a = .synced) := by
        cases hs' with
        | exec _ _ _ hex =>
          have h := execInst_rel_vm_os_icache hex
          exact ⟨h.1, h.2.1, fun a ha => h.2.2 a (hic_s a ha)⟩
        | exec_svc _ hfetch' _ _ => exact absurd hfetch' hnsvc
        | exec_svc_movprfx _ hfetch' _ => exact absurd hfetch' hnsvc
        | halt_unmapped _ _ => exact ⟨rfl, rfl, hic_s⟩
      exact ih s' hs' (hpres.1.trans hvm) (keepsFrozen_trans hkf (step_pureMem_keepsFrozen hs'))
        (hpres.2.1.trans hos) hpres.2.2
  exact hgen sInit [] hreach rfl (keepsFrozen_refl sInit.mem) rfl (fun _ h => h)

private theorem stepReachesTrace_nonSvc_to_modelStepReaches
    (model : LeakageModel) {oracle : AllocOracle} (horacle : oracle.Valid)
    (fmovPcs : List (BitVec 64))
    {sInit : State} {pfx : List Effect} {done done' : State → List Effect → Prop}
    (hnoSvc : ∀ sf eff, done sf eff → noSvcEffects eff)
    (hnoStxr : ∀ sf eff, done sf eff → ∀ p, Effect.pc p ∈ eff →
      isRxWord sInit.mem p = true ∧
      ∀ inst, fetchMemStatic sInit.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff, done sf eff →
      ditValidAtFmov sInit.mem fmovPcs sInit.dit eff = true ∧
      ∀ p, Effect.pc p ∈ eff →
        isRxWord sInit.mem p = true ∧
        isBitwiseFmovStatic sInit.mem p = fmovPcs.contains p)
    (hreach : StepReachesTrace Program.pureMem done sInit [])
    (hdone : ∀ sf eff, done sf eff →
      AllocVmPub.ofState sf = AllocVmPub.ofState sInit →
      KeepsFrozen sInit.mem sf.mem →
      sf.os = sInit.os →
      sf.exclFails = sInit.exclFails →
      sf.fpsr = sInit.fpsr →
      (∀ a, sInit.icache a = .synced → sf.icache a = .synced) →
      done' sf (pfx ++ projectTrace model fmovPcs eff)) :
    ModelStepReaches model EnvModel.linuxAlloc oracle done' sInit pfx := by
  have hinv := stepReachesTrace_nonSvc_inv hnoSvc hreach
  have hm := stepReachesTrace_pureMem_to_modelStepReaches_linuxAlloc model (oracle.shift pfx)
    (AllocOracle.shift_valid horacle pfx) fmovPcs
    (hallocSvc := fun sf eff h => allocOnlySvcEffects_of_noSvcEffects (hnoSvc sf eff h.1))
    (hnoStxr := fun sf eff h => hnoStxr sf eff h.1)
    (hfmov := fun ditPol hmod sf eff h => hfmov ditPol hmod sf eff h.1)
    hinv
    (done' := fun sf tr2 => done' sf (pfx ++ tr2))
    (fun sf eff ⟨hd, hvm, hkf, hos, hic_sf⟩ hex hfpsr => hdone sf eff hd hvm hkf hos hex hfpsr hic_sf)
  have hp := hm.prepend_linuxAlloc
  simpa using hp.mono fun sf trOut ⟨tr2, htr, hd⟩ => by simpa [htr] using hd

private theorem bv_add_ofNat_succ_alloc (addr : BitVec 64) (n : Nat) :
    addr + 1#64 + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 1) by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add n 1).symm]

private theorem allPerm_add_alloc (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allPerm p addr (n1 + n2) =
        (m.allPerm p addr n1 && m.allPerm p (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [Mem.allPerm]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [Mem.allPerm]
    rw [allPerm_add_alloc m p (addr + 1#64) n1 n2, bv_add_ofNat_succ_alloc, Bool.and_assoc]

private theorem allMetaReadable_add_alloc (m : Memory) (addr : BitVec 64) :
    ∀ n1 n2 : Nat,
      m.allMetaReadable addr (n1 + n2) =
        (m.allMetaReadable addr n1 && m.allMetaReadable (addr + BitVec.ofNat 64 n1) n2)
  | 0, n2 => by simp [Mem.allMetaReadable]
  | n1 + 1, n2 => by
    rw [Nat.succ_add]
    simp only [Mem.allMetaReadable]
    rw [allMetaReadable_add_alloc m (addr + 1#64) n1 n2, bv_add_ofNat_succ_alloc, Bool.and_assoc]

private theorem canRead_split_alloc {m : Memory} {ea : BitVec 64} {n : Nat}
    (h : m.canRead ea (n + n) = true) :
    m.canRead ea n = true ∧ m.canRead (ea + BitVec.ofNat 64 n) n = true := by
  simp only [Mem.canRead, allPerm_add_alloc, allMetaReadable_add_alloc, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem memWidth_bytes_pos_alloc (sz : MemWidth) : 0 < sz.bytes := by
  cases sz <;> decide

private theorem simdMemSize_bytes_pos_alloc (sz : SimdMemSize) : 0 < sz.bytes := by
  cases sz <;> decide

private theorem evalMemReadEff?_sound_alloc {pc ea : BitVec 64} {inst : Instr} {rb : MachineRegs}
    {width : Nat} {effs : List Effect} {s s' : State}
    (hpc : s.pc = pc) (hrb : MachineRegs.ofState s = rb)
    (hva : UserVaMappedMem s.mem)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hcan : s.mem.canRead ea width = true) :
    instEffectsBase s s' inst = effs ∧
    memAccessBytes effs = width ∧
    syscallTrace effs = [] ∧
    ctTrace? effs = some effs ∧
    inst ≠ .system false 0#16 := by
  subst hrb
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hu := untagDataAddr_eq_of_canReadMem s hva (memWidth_bytes_pos_alloc sz) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canRead ea' sz.bytes then [.memRead ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | ldrLit w signed rt offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hu := untagDataAddr_eq_of_canReadMem s hva (memWidth_bytes_pos_alloc _) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (let sz : MemWidth := if signed then .W32 else (w : MemWidth)
      let ea' := s.untagDataAddr (s.pc + offset);
      if s.mem.canRead ea' sz.bytes then ([.memRead ea' sz.bytes] : List Effect) else []) = _
    dsimp only; rw [hpc, hu, hcan]; rfl
  | ldp w signed rt1 rt2 addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hbase : instEffectsBase s s' (.ldp w signed rt1 rt2 addr) =
        if !checkAddrSPAligned s addr then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w signed
          let step := BitVec.ofNat 64 sz.bytes
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
          if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
            [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
          else [] := rfl
    cases signed <;> cases w <;>
    · obtain ⟨hc1, hc2⟩ := canRead_split_alloc hcan
      simp only [Bool.false_eq_true, ↓reduceIte, MemWidth.bytes] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, pairMemWidth, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      rw [hbase, hsp']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairMemWidth, MemWidth.bytes]
      rw [hea, hu1, hu2, hc1, hc2]; rfl
  | ldnp sz rn rt rt2 offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s (.Offset rn offset) = true := by
      have h1 : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
      exact h1
    cases sz with
    | X64 =>
      obtain ⟨hc1, hc2⟩ := canRead_split_alloc hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 8#64)
          if s.mem.canRead ea1 8 && s.mem.canRead ea2 8 then
            [.memRead ea1 8, .memRead ea2 8] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
    | B8 | H16 | W32 =>
      obtain ⟨hc1, hc2⟩ := canRead_split_alloc hcan
      simp only [MemWidth.bytes, MachineRegs.readReg64_ofState] at hc1 hc2
      have hu1 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc1
      have hu2 := untagDataAddr_eq_of_canReadMem s hva (by decide) hc2
      refine ⟨?_, by simp [memAccessBytes, MemWidth.bytes], rfl, rfl, by intro h; cases h⟩
      change (if !checkAddrSPAligned s (.Offset rn offset) then ([] : List Effect)
        else
          let rawEa := (evalAddrMode s (.Offset rn offset)).1
          let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + 4#64)
          if s.mem.canRead ea1 4 && s.mem.canRead ea2 4 then
            [.memRead ea1 4, .memRead ea2 4] else []) = _
      rw [hsp']; dsimp only [evalAddrMode]; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
  | ldrSimd sz vt addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    have hu := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos_alloc sz) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else let ea' := s.untagDataAddr (evalAddrMode s addr).1;
        if s.mem.canRead ea' sz.bytes then [.memRead ea' sz.bytes] else []) = _
    rw [hsp']; dsimp only; rw [hea, hu, hcan]; rfl
  | ldrSimdLit sz vt offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hu := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos_alloc sz) hcan
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (let ea' := s.untagDataAddr (s.pc + offset);
      if s.mem.canRead ea' sz.bytes then ([.memRead ea' sz.bytes] : List Effect) else []) = _
    dsimp only; rw [hpc, hu, hcan]; rfl
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkAddrSPAligned s addr = true := by rwa [← checkAddrSPAlignedPure_ofState]
    have hea : (evalAddrMode s addr).1 = (evalAddrModePure (MachineRegs.ofState s) addr).1 :=
      congrArg Prod.fst (evalAddrModePure_ofState s addr).symm
    obtain ⟨hc1, hc2⟩ := canRead_split_alloc hcan
    have hu1 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos_alloc sz) hc1
    have hu2 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos_alloc sz) hc2
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkAddrSPAligned s addr then ([] : List Effect)
      else
        let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
          [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hea, hu1, hu2, hc1, hc2]; rfl
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [evalMemReadAddr?] at had; injection had with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    dsimp only [evalMemReadEff?] at heff; injection heff with he; subst he
    have hsp' : checkRegSPAligned s rn = true := by rwa [← checkRegSPAlignedPure_ofState]
    obtain ⟨hc1, hc2⟩ := canRead_split_alloc hcan
    simp only [MachineRegs.readReg64_ofState] at hc1 hc2
    have hu1 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos_alloc sz) hc1
    have hu2 := untagDataAddr_eq_of_canReadMem s hva (simdMemSize_bytes_pos_alloc sz) hc2
    refine ⟨?_, by simp [memAccessBytes], rfl, rfl, by intro h; cases h⟩
    change (if !checkRegSPAligned s rn then ([] : List Effect)
      else
        let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
        let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
        if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
          [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
        else []) = _
    rw [hsp']; dsimp only; rw [hu1, hu2, hc1, hc2, MachineRegs.readReg64_ofState]; rfl
  | _ => cases heff

/-- CT + exact memory-credit step for any `FEAT_DIT`-covered load under arbitrary `dit : Bool`
    (for `.classicCt` proofs where `PSTATE.DIT` may be `0` or `1`). -/
theorem step_mem_read_anyDit_ct_spend {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq dqDit : Dfrac} {dit : Bool} {width : Nat} {bs : List (BitVec 8)}
    {ct0 effs : List Effect} {vals : List (BitVec 64)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide)
    (hvals : ∀ s : State, MachineRegs.ofState s = rb →
      (∀ i (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      nonDitDataVals s (execInstPure inst s) inst effs = vals) :
    let nonDitTail : List Effect :=
      if dit then [] else match vals with | [] => [] | vs => [.nonDit vs]
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit dit ∗ memCredits width) ∗
        (regsOwn rb ∗ ptsTo ea dq bs))
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: (effs ++ nonDitTail))) ∗
          ditOwn dqDit dit ∗ memSpent width) ∗
        (regsOwn rb' ∗ ptsTo ea dq bs)) := by
  intro nonDitTail
  have hnotSvc : inst ≠ .system false 0#16 := by intro h; subst h; cases heff
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heff
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heff
  have hnotLdxr : isExclLoadInst inst = false := by unfold isExclLoadInst; split <;> first | rfl | cases heff
  have hctTail : ctTrace? nonDitTail = some nonDitTail := by
    dsimp only [nonDitTail]; cases dit <;> (try rfl); cases vals <;> rfl
  have hsyTail : syscallTrace nonDitTail = [] := by
    dsimp only [nonDitTail]; cases dit <;> (try rfl); cases vals <;> rfl
  have hmemTail : memAccessBytes nonDitTail = 0 := by
    dsimp only [nonDitTail]; cases dit <;> (try rfl); cases vals <;> rfl
  refine ReachesEff.step_mem_read_eff_va halign hdec
    (EffStep.ct_spend (Pdelta := fun d =>
        d = .pc pc :: (effs ++ nonDitTail) ∧ ctTrace? effs = some effs ∧
        syscallTrace effs = [] ∧ memAccessBytes effs = width)
      (fun _ ⟨hd, hct, _, _⟩ => by
        rw [hd, ctTrace?_cons, ctTrace?_append_some hct hctTail]; rfl)
      (fun _ ⟨hd, _, hsy, _⟩ => by
        rw [hd]
        change syscallTrace (effs ++ nonDitTail) = []
        rw [syscallTrace_append, hsy, hsyTail]; rfl)
      (fun _ ⟨hd, _, _, hm⟩ => by
        rw [hd, memAccessBytes_cons, memAccessBytes_pc, Nat.zero_add,
          memAccessBytes_append, hm, hmemTail, Nat.add_zero]))
    ?_ hnotSvc hdet hnm hnotLdxr
  intro s hrun hpc hrb hdit hva _hfpcr hcan _hbytes hread8
  have hcpu : instrSupportedBy s.cpu inst = true := by
    cases inst <;> first | rfl | cases heff
  have hst := evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcan hread8 hcpu
  have hcan' : s.mem.canRead ea width = true := hlen ▸ hcan
  obtain ⟨hbase, hm, hsy, hct, _⟩ :=
    evalMemReadEff?_sound_alloc (s' := execInstPure inst s) hpc hrb hva hsp had heff hcan'
  have hie : instEffects s (execInstPure inst s) inst = effs ++ nonDitTail := by
    delta instEffects; dsimp only []
    rw [hbase, hdit, hditCov, Bool.and_true, hvals s hrb hread8]
    dsimp only [nonDitTail]
    cases dit
    · cases vals <;> simp
    · simp
  dsimp only []
  refine ⟨by rw [hst]; exact hrun, by rw [hst]; rfl,
    by rw [hst]; exact MachineRegs.ofState_applyToState _ _,
    ⟨by rw [hie], hct, hsy, hm⟩,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl,
    by rw [hst]; rfl, by rw [hst]; rfl⟩

/-- Lift any non-`SVC #0`, non-`STXR` `ProofLib.Effects.ReachesEff` block (across all three
    `LeakageModel`s `.armFeatDit`, `.armFeatDitPlusFmov`, `.classicCt`) into `AllocCtExec`,
    preserving `AllocVmPub`, `KeepsFrozen`, `tpidrEl0`, `exclFails`, the exact framed owned heap
    `h_rest`, and arbitrary caller frame `h_fr`. -/
theorem of_reachesEff (model : LeakageModel) {oracle : AllocOracle} (horacle : oracle.Valid)
    (fmovPcs : List (BitVec 64))
    {s0 : State} {h_fr h_rest : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {P_pre : State → AtomSep.SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → AtomSep.SepProp}
    {ctDelta : BitVec 64 → MachineRegs → List Effect}
    {dqDit : Dfrac} {ditPost : BitVec 64 → MachineRegs → Bool}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    {P : State → GroundHeap → Prop}
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hic0 : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced)
    (hctx : ∀ (s : State), KeepsFrozen s0.mem s.mem → memPool s.mem frozenDom ⊢ |==> ctx)
    (hpre_split : ∀ s h_own, P s h_own →
      ∃ h_use, h_use.Disjoint h_rest ∧ h_own = h_use.union h_rest ∧
        GroundHoldsExactBupd h_use (P_pre s))
    (hreaches : ∀ s h_own, P s h_own →
      ReachesEff (fun _ _ => False) pc
        (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
          (ctTraceOwn (ctDelta pc' rb') ∗ ditOwn dqDit (ditPost pc' rb'))))
    (hnoSvc : ∀ pc' rb', P_reg pc' rb' →
      ∀ e ∈ ctDelta pc' rb', match e with | .svcObs _ _ => False | .syscall _ => False | _ => True)
    (hnoStxr : ∀ pc' rb', P_reg pc' rb' → ∀ p, Effect.pc p ∈ ctDelta pc' rb' →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ pc' rb', P_reg pc' rb' →
      ditValidAtFmov s0.mem fmovPcs dit (ctDelta pc' rb') = true ∧
      ∀ p, Effect.pc p ∈ ctDelta pc' rb' →
        isRxWord s0.mem p = true ∧
        isBitwiseFmovStatic s0.mem p = fmovPcs.contains p) :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h_post =>
        vm' = vm ∧
        P_reg pc' (MachineRegs.ofState sf) ∧
        dit' = ditPost pc' (MachineRegs.ofState sf) ∧
        ct' = ct ++ projectTrace model fmovPcs (ctDelta pc' (MachineRegs.ofState sf)) ∧
        ∃ h_out, h_out.Disjoint h_rest ∧ h_post = h_out.union h_rest ∧
          GroundHoldsAt sf h_out (R_post pc' (MachineRegs.ofState sf))) := by
  intro s tr h_own hinv hP
  obtain ⟨h_use, hd_ur, rfl, hpre_ex⟩ := hpre_split s h_own hP
  have hd_u_fr : h_use.Disjoint h_fr :=
    gh_disjoint_of_union_left hinv.disjoint_fr
  have hd_r_fr : h_rest.Disjoint h_fr :=
    gh_disjoint_of_union_right hd_ur hinv.disjoint_fr
  have hd_u_rfr : h_use.Disjoint (h_rest.union h_fr) :=
    GroundHeap.disjoint_symm (gh_disjoint_union_left (GroundHeap.disjoint_symm hd_ur)
      (GroundHeap.disjoint_symm hd_u_fr))
  have hm_u_rfr : (h_use.union (h_rest.union h_fr)).Matches s.mem := by
    rw [← gh_union_assoc]; exact hinv.matches_mem
  have hm_use : h_use.Matches s.mem := GroundHeap.matches_union_left hd_u_rfr hm_u_rfr
  have hreaches_s := hreaches s (h_use.union h_rest) hP
  have hreaches_s' :
      ReachesEff (fun _ _ => False) pc
        ((ctx ∗ regsOwn (MachineRegs.ofState s) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s.dit ∗ memCreditsUnbounded)) ∗ P_pre s)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
          (ctTraceOwn (ctDelta pc' rb') ∗ ditOwn dqDit (ditPost pc' rb'))) := by
    rw [hinv.dit_eq]
    refine ReachesEff.conseq ?_ hreaches_s (fun _ => Entails.rfl)
    sep_perm
  obtain ⟨P_pre', hpre_at, hreaches_tp⟩ :=
    tpidr_preserved_via_frame hinv.userVa hinv.sigInv hm_use hpre_ex hreaches_s' hinv.fpcr_eq
      hinv.pendingMovprfx_none
  have hreaches_norm :
      ReachesEff (fun _ _ => False) pc
        (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre' ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗
          (R_post pc' rb' ∗ tpidrOwn .full s.tpidrEl0) ∗
          (ctTraceOwn (ctDelta pc' rb') ∗ ditOwn dqDit (ditPost pc' rb'))) := by
    refine ReachesEff.conseq ?_ hreaches_tp fun pc' => ?_
    · sep_perm
    · rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm
  have hfrozen_s : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false := by
    intro a ha
    have ⟨hp0, hnlf0⟩ := hfrozen a ha
    have hfr0 : (s0.mem.perm a).frozen = true := by
      rcases hp0 with h | h <;> rw [h] <;> decide
    have hcells := hinv.keepsFrozen a hfr0
    have hperm_eq : s.mem.perm a = s0.mem.perm a := by simp [Mem.perm, hcells]
    have hlf_eq : s.mem.isLazyFree a = s0.mem.isLazyFree a := by simp [AsmCore.Mem.isLazyFree, hcells]
    rw [hperm_eq, hlf_eq]; exact ⟨hp0, hnlf0⟩
  have hstep := ReachesEff.ground_adequacy_stepReachesTrace
    (R_post := fun pc' rb' => R_post pc' rb' ∗ tpidrOwn .full s.tpidrEl0)
    (hns := fun pc' rb' => inferInstance)
    hinv.running hinv.pc_eq hinv.userVa hinv.sigInv hd_u_rfr hm_u_rfr
    hfrozen_s (hctx s hinv.keepsFrozen) hpre_at hreaches_norm
    (hicache := fun a hdom hrx_s => by
      have hfr0 : (s0.mem.perm a).frozen = true := by
        rcases (hfrozen a hdom).1 with h | h <;> (rw [h]; decide)
      have hperm_eq : s.mem.perm a = s0.mem.perm a := by simp [Mem.perm, hinv.keepsFrozen a hfr0]
      exact hinv.icache_synced a hfr0 (hic0 a hdom (hperm_eq ▸ hrx_s)))
  have hrx_trans : ∀ p, isRxWord s0.mem p = true → isRxWord s.mem p = true := by
    intro p hrx
    have haux : ∀ (addr : BitVec 64) (n : Nat),
        s0.mem.allPerm (· == some Perm.rx) addr n = true →
        s.mem.allPerm (· == some Perm.rx) addr n = true := by
      intro addr n; induction n generalizing addr with
      | zero => intro _; rfl
      | succ k ih =>
        simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩
        have hfr : (s0.mem.perm addr).frozen = true := by rw [h1]; decide
        have hc := hinv.keepsFrozen addr hfr
        have hp : s.mem.perm addr = s0.mem.perm addr := by simp only [Mem.perm, hc]
        exact ⟨hp.trans h1, ih _ h2⟩
    exact haux p 4 hrx
  refine stepReachesTrace_nonSvc_to_modelStepReaches model horacle fmovPcs
    (sInit := s) (pfx := tr)
    (hnoSvc := fun sf eff ⟨_, _, hPreg, _, _, _, hct_eff, _⟩ =>
      noSvcEffects_of_ctTrace_noSvc hct_eff (hnoSvc sf.pc _ hPreg))
    (hnoStxr := fun sf eff ⟨_, _, hPreg, _, _, _, hct_eff, _⟩ p hp => by
      have hp_ct : Effect.pc p ∈ ctDelta sf.pc (MachineRegs.ofState sf) :=
        (ctTrace?_mem_pc_iff hct_eff p).mp hp
      have ⟨hrx0, hns0⟩ := hnoStxr sf.pc _ hPreg p hp_ct
      refine ⟨hrx_trans p hrx0, fun inst hfi => ?_⟩
      have hfeq : fetchMemStatic s.mem p = fetchMemStatic s0.mem p := by
        unfold fetchMemStatic
        exact fetchMem_eq_of_keepsFrozen_rx hinv.keepsFrozen hrx0
      exact hns0 inst (hfeq.symm.trans hfi))
    (hfmov := fun ditPol hmod sf eff ⟨_, _, hPreg, _, _, _, hct_eff, _⟩ => by
      have ⟨hdv0, hbw0⟩ := hfmov ditPol hmod sf.pc _ hPreg
      have hdit_agree : ditValidAtFmov s.mem fmovPcs s.dit eff = true := by
        rw [hinv.dit_eq]
        have hdv1 := ditValidAtFmov_of_ctTrace?_some s0.mem fmovPcs dit hct_eff hdv0
        -- `s.mem` agrees with `s0.mem` on all frozen `rx` words along `eff`.
        have hrx_eff : ∀ p, Effect.pc p ∈ eff → isRxWord s0.mem p = true := fun p hp =>
          (hnoStxr sf.pc _ hPreg p ((ctTrace?_mem_pc_iff hct_eff p).mp hp)).1
        exact ditValidAtFmov_congr_keepsFrozen hinv.keepsFrozen hrx_eff hdv1
      refine ⟨hdit_agree, fun p hp => ?_⟩
      have hp_ct : Effect.pc p ∈ ctDelta sf.pc (MachineRegs.ofState sf) :=
        (ctTrace?_mem_pc_iff hct_eff p).mp hp
      have ⟨hrx0, hbw_p⟩ := hbw0 p hp_ct
      refine ⟨hrx_trans p hrx0, ?_⟩
      have hfeq : fetchMemStatic s.mem p = fetchMemStatic s0.mem p :=
        fetchMem_eq_of_keepsFrozen_rx hinv.keepsFrozen hrx0
      simpa [isBitwiseFmovStatic, hfeq] using hbw_p)
    hstep
    (fun sf eff ⟨h_out, hsf_run, hPreg, hd_post, hm_post, hRPost_tp, hct_eff, hdit_sf⟩
      hvm_sf hkf_sf hos_sf hex_sf hfpsr_sf hic_sf => ?_)
  have hd_out_rest : h_out.Disjoint h_rest := gh_disjoint_of_right_union_left hd_post
  have hd_out_fr : h_out.Disjoint h_fr := gh_disjoint_of_right_union_right hd_r_fr hd_post
  have hd_or_fr : (h_out.union h_rest).Disjoint h_fr :=
    gh_disjoint_union_left hd_out_fr hd_r_fr
  have hm_or_fr : ((h_out.union h_rest).union h_fr).Matches sf.mem := by
    rw [gh_union_assoc]; exact hm_post
  have htp_sf : sf.tpidrEl0 = s.tpidrEl0 :=
    GroundHoldsAt.tpidrOwn_sound (GroundHoldsAt.entails (sepConj_elim_right _ _) hRPost_tp)
  have hRPost_sf : GroundHoldsAt sf h_out (R_post sf.pc (MachineRegs.ofState sf)) :=
    GroundHoldsAt.entails (sepConj_elim_left _ _) hRPost_tp
  have hct_proj : ctTrace? (projectTrace model fmovPcs eff) =
      some (projectTrace model fmovPcs (ctDelta sf.pc (MachineRegs.ofState sf))) :=
    ctTrace?_projectTrace model fmovPcs hct_eff
  have hct_full : ctTrace? (tr ++ projectTrace model fmovPcs eff) =
      some (ct ++ projectTrace model fmovPcs (ctDelta sf.pc (MachineRegs.ofState sf))) :=
    ctTrace?_append_some hinv.ct_eq hct_proj
  have hva_sf : UserVaMappedMem sf.mem := fun a hm => by
    have hp : sf.mem.perm a = s.mem.perm a := by
      have := congrArg AllocVmPub.perm hvm_sf
      exact congrFun this a
    rw [hp] at hm; exact hinv.userVa a hm
  have hsig_sf : SigStateInvState sf := by
    simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, hos_sf] using hinv.sigInv
  refine ⟨sf.pc, vm, ct ++ projectTrace model fmovPcs (ctDelta sf.pc (MachineRegs.ofState sf)),
    ditPost sf.pc (MachineRegs.ofState sf), h_out.union h_rest,
    { running := hsf_run
      pc_eq := rfl
      vm_eq := hvm_sf.trans hinv.vm_eq
      ct_eq := hct_full
      dit_eq := hdit_sf
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf_sf
      userVa := hva_sf
      sigInv := hsig_sf
      fpcr_eq := GroundHoldsAt.fpcr_eq hRPost_tp
      pendingMovprfx_none := GroundHoldsAt.pendingMovprfx_eq hRPost_tp
      tpidr_eq := htp_sf.trans hinv.tpidr_eq
      exclFails_eq := hex_sf.trans hinv.exclFails_eq
      fpsr_eq := hfpsr_sf.trans hinv.fpsr_eq
      icache_synced := fun a hfr0 hs0 => hic_sf a (hinv.icache_synced a hfr0 hs0)
      disjoint_fr := hd_or_fr
      matches_mem := hm_or_fr },
    rfl, hPreg, rfl, rfl, h_out, hd_out_rest, rfl, hRPost_sf⟩
where
  ditValidAtFmov_congr_keepsFrozen {m0 m : Memory} {fmovPcs : List (BitVec 64)} {d0 : Bool}
      {eff : List Effect}
      (hkf : KeepsFrozen m0 m)
      (hrx : ∀ p, Effect.pc p ∈ eff → isRxWord m0 p = true)
      (hdv : ditValidAtFmov m0 fmovPcs d0 eff = true) :
      ditValidAtFmov m fmovPcs d0 eff = true := by
    induction eff generalizing d0 with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | pc p =>
        simp only [ditValidAtFmov] at hdv ⊢
        have hrxp : isRxWord m0 p = true := hrx p (List.mem_cons_self ..)
        have hfeq : fetchMemStatic m p = fetchMemStatic m0 p := by
          unfold fetchMemStatic
          exact fetchMem_eq_of_keepsFrozen_rx hkf hrxp
        rw [hfeq]
        by_cases hc : (fmovPcs.contains p && !d0) = true
        · simp only [hc, ↓reduceIte] at hdv; cases hdv
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdv ⊢
          split at hdv
          · exact ih (fun q hq => hrx q (List.mem_cons_of_mem _ hq)) hdv
          · cases hdv
          · exact ih (fun q hq => hrx q (List.mem_cons_of_mem _ hq)) hdv
      | _ =>
        exact ih (fun q hq => hrx q (List.mem_cons_of_mem _ hq)) hdv

/-- Lift a direct history-indexed separation-logic `ReachesEffHistInv` derivation (feeding
    `model.stepEffects Program.pureMem` directly into `eff`) into `AllocCtExec` under
    `EnvModel.linuxAlloc`. -/
theorem of_reachesEffHistInv (model : LeakageModel) {oracle : AllocOracle}
    {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {Pstate : State → Prop} {Pstate' : BitVec 64 → State → Prop}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {P_pre : State → AtomSep.SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → AtomSep.SepProp}
    {vmPost : BitVec 64 → AllocVmPub}
    {ctDelta : BitVec 64 → MachineRegs → List Effect}
    {dqDit : Dfrac} {ditPost : BitVec 64 → MachineRegs → Bool}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    {P : State → GroundHeap → Prop}
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hic0 : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced)
    (hctx : ∀ (s : State), KeepsFrozen s0.mem s.mem → memPool s.mem frozenDom ⊢ |==> ctx)
    (hpre_inv : ∀ s h_own, P s h_own →
      Pstate s ∧ GroundHoldsAt s h_own (P_pre s))
    (hpost_inv : ∀ pc' sf, Pstate' pc' sf →
      AllocVmPub.ofState sf = vmPost pc' ∧
      KeepsFrozen s0.mem sf.mem ∧
      UserVaMappedMem sf.mem ∧
      SigStateInvState sf ∧
      sf.tpidrEl0 = s0.tpidrEl0 ∧
      sf.exclFails = s0.exclFails ∧
      sf.fpsr = s0.fpsr ∧
      (∀ a, (s0.mem.perm a).frozen = true → s0.icache a = .synced → sf.icache a = .synced))
    (hreaches : ∀ s h_own, P s h_own →
      ReachesEffHistInv (EnvModel.linuxAlloc.step (oracle.shift ct))
        (model.stepEffects Program.pureMem) (fun _ _ => False) Pstate Pstate' pc
        (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre s ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
          (ctTraceOwn (ctDelta pc' rb') ∗ ditOwn dqDit (ditPost pc' rb')))) :
    AllocCtExec model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h_post =>
        vm' = vmPost pc' ∧
        P_reg pc' (MachineRegs.ofState sf) ∧
        dit' = ditPost pc' (MachineRegs.ofState sf) ∧
        ct' = ct ++ ctDelta pc' (MachineRegs.ofState sf) ∧
        GroundHoldsAt sf h_post (R_post pc' (MachineRegs.ofState sf))) := by
  intro s tr h_own hinv hP
  obtain ⟨hpst0, hpre_at⟩ := hpre_inv s h_own hP
  have hfrozen_s : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false := by
    intro a ha
    have ⟨hp0, hnlf0⟩ := hfrozen a ha
    have hfr0 : (s0.mem.perm a).frozen = true := by
      rcases hp0 with h | h <;> rw [h] <;> decide
    have hcells := hinv.keepsFrozen a hfr0
    have hperm_eq : s.mem.perm a = s0.mem.perm a := by simp [Mem.perm, hcells]
    have hlf_eq : s.mem.isLazyFree a = s0.mem.isLazyFree a := by simp [AsmCore.Mem.isLazyFree, hcells]
    rw [hperm_eq, hlf_eq]; exact ⟨hp0, hnlf0⟩
  have hreaches_s := hreaches s h_own hP
  rw [← hinv.dit_eq] at hreaches_s
  have hraw := ReachesEffHistInv.ground_adequacy_reaches
    (stepRel := EnvModel.linuxAlloc.step (oracle.shift ct))
    (stepEffects := model.stepEffects Program.pureMem)
    (SRT := ModelStepReaches model EnvModel.linuxAlloc (oracle.shift ct))
    (hHere := ModelStepReaches.here)
    (hStep := ModelStepReaches.step)
    (hMono := fun himp h => h.mono himp)
    hinv.running hinv.pc_eq hpst0 hinv.userVa hinv.sigInv
    hinv.disjoint_fr hinv.matches_mem hfrozen_s (hctx s hinv.keepsFrozen) hpre_at hreaches_s
    (hicache := fun a hdom hrx_s => by
      have hfr0 : (s0.mem.perm a).frozen = true := by
        rcases (hfrozen a hdom).1 with h | h <;> (rw [h]; decide)
      have hperm_eq : s.mem.perm a = s0.mem.perm a := by simp [Mem.perm, hinv.keepsFrozen a hfr0]
      exact hinv.icache_synced a hfr0 (hic0 a hdom (hperm_eq ▸ hrx_s)))
  rw [← oracle.shift_eq_of_ctTrace? hinv.ct_eq] at hraw
  have hp := hraw.prepend_linuxAlloc
  rw [List.append_nil] at hp
  refine hp.mono fun sf trOut ⟨tr2, htr, h_post, hsf_run, hPst', hPreg, hd_post, hm_post,
      hRPost, hct_tr2, hdit_sf⟩ => ?_
  obtain ⟨hvm', hkf', hva', hsig', htp', hex', hfpsr', hic'⟩ := hpost_inv sf.pc sf hPst'
  exact ⟨sf.pc, vmPost sf.pc, ct ++ ctDelta sf.pc (MachineRegs.ofState sf),
    ditPost sf.pc (MachineRegs.ofState sf), h_post,
    { running := hsf_run
      pc_eq := rfl
      vm_eq := hvm'
      ct_eq := htr ▸ ctTrace?_append_some hinv.ct_eq hct_tr2
      dit_eq := hdit_sf
      keepsFrozen := hkf'
      userVa := hva'
      sigInv := hsig'
      fpcr_eq := GroundHoldsAt.fpcr_eq hRPost
      pendingMovprfx_none := GroundHoldsAt.pendingMovprfx_eq hRPost
      tpidr_eq := htp'
      exclFails_eq := hex'
      fpsr_eq := hfpsr'
      icache_synced := hic'
      disjoint_fr := hd_post
      matches_mem := hm_post },
    rfl, hPreg, rfl, rfl, hRPost⟩

private theorem fetchState_svc0_of_inv {model : LeakageModel} {s0 s : State} {h_fr h_own : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : isRxWord s0.mem pc = true ∧ fetchMemStatic s0.mem pc = some (.system false 0#16))
    (hic0 : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced) :
    Program.pureMem.fetchState s = some (.system false 0#16) := by
  rw [fetchState_eq_of_keepsFrozen_rx_word hinv.keepsFrozen
    (fun i hi => by
      rw [hinv.pc_eq]
      exact hinv.icache_synced _ (by rw [isRxWord_perm_at hfetch.1 i hi]; decide) (hic0 i hi))
    (hinv.pc_eq.symm ▸ hfetch.1), hinv.pc_eq]
  exact hfetch.2

private theorem step_prog_icache_synced_frozen {prog : Program} {s s' : State}
    (hstep : Step prog s s') {a : BitVec 64}
    (hf : (s.mem.perm a).frozen = true) (hs : s.icache a = .synced) :
    s'.icache a = .synced := by
  cases hstep with
  | halt_unmapped _ _ => exact hs
  | exec _ _ _ hex => exact (execInst_rel_vm_os_icache hex).2.2 a hs
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', _, _, _, rfl⟩
    simp [wrapSvcState, hf, hs]
  | exec_svc_movprfx _ _ _ => exact hs

private theorem step_svc_pendingMovprfx_none {prog : Program} {s s' : State}
    (hstep : Step prog s s')
    (hfetch : prog.fetchState s = some (.system false 0#16))
    (hmov : s.sve.pendingMovprfx = none) : s'.sve.pendingMovprfx = none := by
  cases hstep with
  | exec _ hf hne _ => rw [hfetch] at hf; injection hf with hf; exact absurd hf.symm hne
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  | exec_svc _ _ _ hsvc => rcases hsvc with ⟨_, _, _, _, hmp', rfl⟩; exact hmp'
  | exec_svc_movprfx _ _ hmp => simp [hmov] at hmp

private theorem step_icache_synced_of_inv {prog : Program} {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hstep : Step prog s s') :
    ∀ a, (s0.mem.perm a).frozen = true → s0.icache a = .synced → s'.icache a = .synced :=
  fun a hfr0 hs0 => step_prog_icache_synced_frozen hstep
    (by simp only [Mem.perm, hinv.keepsFrozen a hfr0]; exact hfr0)
    (hinv.icache_synced a hfr0 hs0)

/-- Standard Linux `SVC #0` steps preserve `fpcr`. -/
public theorem step_pureMem_svc_fpcr_eq {s s' : State}
    (_hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hstep : Step Program.pureMem s s') :
    s'.fpcr = s.fpcr := by
  cases hstep with
  | exec _ hf hne _ => rw [hfetch] at hf; injection hf with hf; exact absurd hf.symm hne
  | halt_unmapped _ _ => rfl
  | exec_svc _ _ _ hsvc => exact AtomSep.evalSvcRel_standard_fpcr_eq hsvc
  | exec_svc_movprfx _ _ _ => rfl

private theorem step_svc_fpcr_eq_of_inv {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hstep : Step Program.pureMem s s') :
    s'.fpcr = 0#32 :=
  (step_pureMem_svc_fpcr_eq hinv.running hfetch hstep).trans hinv.fpcr_eq

private theorem step_alloc_svc_fpcr_eq_of_inv {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hnr : isAllocSyscallNr (s.readReg64 Reg.x8) = true)
    (hstep : Step Program.alloc s s') :
    s'.fpcr = 0#32 :=
  step_svc_fpcr_eq_of_inv hinv hfetch ((step_pureMem_iff_alloc (fun _ => hnr)).mpr hstep)

private theorem standardTable_find_getrandom :
    Syscall.standardTable.find? (fun p => p.1 == SYS_GETRANDOM) =
      some (SYS_GETRANDOM, Arm64.execGetrandomRel) := rfl

private theorem step_allocRand_getrandom_fpcr_eq_of_inv {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hnr : s.readReg64 Reg.x8 = SYS_GETRANDOM)
    (hstep : Step Program.allocRand s s') :
    s'.fpcr = 0#32 := by
  have hstep_pm : Step Program.pureMem s s' := by
    cases hstep with
    | exec hr hf hne hex => exact .exec hr hf hne hex
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
    | exec_svc hr hf hmp hsvc =>
      rcases hsvc with ⟨sRaw, sve', hrel, hsve, hmp', rfl⟩
      have hstd : Syscall.standard s sRaw := by
        change Syscall.allocRand s sRaw at hrel
        unfold Syscall.allocRand Syscall.dispatch at hrel
        rw [hnr, allocRandTable_find_getrandom] at hrel
        unfold Syscall.standard Syscall.dispatch
        rw [hnr, standardTable_find_getrandom]
        exact hrel
      exact .exec_svc hr hf hmp ⟨sRaw, sve', hstd, hsve, hmp', rfl⟩
    | exec_svc_movprfx hr hf hmp => exact .exec_svc_movprfx hr hf hmp
  exact step_svc_fpcr_eq_of_inv hinv hfetch hstep_pm

/-- Standard Linux `SVC #0` steps preserve `fpsr`. -/
public theorem step_pureMem_svc_fpsr_eq {s s' : State}
    (_hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hstep : Step Program.pureMem s s') :
    s'.fpsr = s.fpsr := by
  cases hstep with
  | exec _ hf hne _ => rw [hfetch] at hf; injection hf with hf; exact absurd hf.symm hne
  | halt_unmapped _ _ => rfl
  | exec_svc _ _ _ hsvc => exact evalSvcRel_standard_fpsr_eq hsvc
  | exec_svc_movprfx _ _ _ => rfl

private theorem step_svc_fpsr_eq_of_inv {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hstep : Step Program.pureMem s s') :
    s'.fpsr = s0.fpsr :=
  (step_pureMem_svc_fpsr_eq hinv.running hfetch hstep).trans hinv.fpsr_eq

private theorem step_alloc_svc_fpsr_eq_of_inv {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hnr : isAllocSyscallNr (s.readReg64 Reg.x8) = true)
    (hstep : Step Program.alloc s s') :
    s'.fpsr = s0.fpsr :=
  step_svc_fpsr_eq_of_inv hinv hfetch ((step_pureMem_iff_alloc (fun _ => hnr)).mpr hstep)

private theorem step_allocRand_getrandom_fpsr_eq_of_inv {model : LeakageModel} {s0 s s' : State}
    {h_fr h_own : GroundHeap} {pc : BitVec 64} {vm : AllocVmPub} {ct tr : List Effect} {dit : Bool}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hnr : s.readReg64 Reg.x8 = SYS_GETRANDOM)
    (hstep : Step Program.allocRand s s') :
    s'.fpsr = s0.fpsr := by
  have hstep_pm : Step Program.pureMem s s' := by
    cases hstep with
    | exec hr hf hne hex => exact .exec hr hf hne hex
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
    | exec_svc hr hf hmp hsvc =>
      rcases hsvc with ⟨sRaw, sve', hrel, hsve, hmp', rfl⟩
      have hstd : Syscall.standard s sRaw := by
        change Syscall.allocRand s sRaw at hrel
        unfold Syscall.allocRand Syscall.dispatch at hrel
        rw [hnr, allocRandTable_find_getrandom] at hrel
        unfold Syscall.standard Syscall.dispatch
        rw [hnr, standardTable_find_getrandom]
        exact hrel
      exact .exec_svc hr hf hmp ⟨sRaw, sve', hstd, hsve, hmp', rfl⟩
    | exec_svc_movprfx hr hf hmp => exact .exec_svc_movprfx hr hf hmp
  exact step_svc_fpsr_eq_of_inv hinv hfetch hstep_pm

/-- Single-step oracle-coupled non-fixed anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`)
    in `AllocCtExec`: publicly resolves `base := allocMmapBase oracle vm ct rb.x0 rb.x1 MMAP_PROT_RW flags`,
    allocates fresh zero-filled `rwGroundHeap base (List.replicate size 0#8)` disjointly onto
    `h_own` (and disjoint from caller frame `h_fr`), and updates `AllocVmPub` deterministically. -/
theorem step_mmap_anon_rw (model : LeakageModel) {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb : MachineRegs} {h_prev : GroundHeap}
    (hfetch : isRxWord s0.mem pc = true ∧ fetchMemStatic s0.mem pc = some (.system false 0#16))
    (hic0 : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hoff0 : rb.x5 = 0#64)
    (hready : MmapAnonReady vm rb.x1 MMAP_PROT_RW rb.x3) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    let base := allocMmapBase oracle vm ct rb.x0 rb.x1 MMAP_PROT_RW rb.x3
    let ctD : List Effect := [.pc pc, .svcObs SYS_MMAP [rb.x0, rb.x1, MMAP_PROT_RW, rb.x3, 0#64, 0#64, base]]
    AllocCtExec model oracle s0 h_fr pc vm ct dit
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_prev)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        vm' = vm.afterMmapAnon base size MMAP_PROT_RW ∧
        ct' = ct ++ ctD ∧
        dit' = dit ∧
        ValidMmapAddr vm.toMem base size ∧
        MachineRegs.ofState sf = { rb with x0 := base } ∧
        (rwGroundHeap base (List.replicate size 0#8)).Disjoint h_prev ∧
        h_post = (rwGroundHeap base (List.replicate size 0#8)).union h_prev) := by
  intro size base ctD s tr h_own hinv ⟨hrb, hown_eq⟩
  rcases hown_eq.symm with rfl
  have hfetch_s : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_svc0_of_inv hinv hfetch hic0
  have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← hrb]; rfl
  have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← hrb]; rfl
  have hx2 : s.readReg64 .x2 = MMAP_PROT_RW := by rw [← hprot, ← hrb]; rfl
  have hx3 : s.readReg64 .x3 = rb.x3 := by rw [← hrb]; rfl
  have hx5 : s.readReg64 .x5 = 0#64 := by rw [← hoff0, ← hrb]; rfl
  have hx8 : s.readReg64 .x8 = SYS_MMAP := by rw [← hnr, ← hrb]; rfl
  have hspec := allocOracle_mmap_anon_spec model horacle hinv.running hfetch_s hinv.ct_eq hinv.vm_eq
    hx8 hx5 (by rw [hx1, hx2, hx3]; exact hready) hinv.pendingMovprfx_none
  simp only [hx0, hx1, hx2, hx3] at hspec
  obtain ⟨_, hbase_valid, hprog, hnext⟩ := hspec
  have hbase_s : ValidMmapAddr s.mem base size :=
    (validMmapAddr_toMem_iff hinv.vm_eq).mp hbase_valid
  have hsize_pos : 0 < size := hbase_valid.1
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hinv.vm_eq]; exact hready.2.2.2.1
  have hdata_s : s.os.rlimitDataExceeded size = false := by
    rw [AllocVmPub.rlimitDataExceeded_of_state hinv.vm_eq]; exact (hready.2.2.2.2.1 rfl).1
  have hphys_s : size ≤ s.os.physMemAvail := by
    have hpe : s.os.physMemAvail = vm.physMemAvail := congrArg AllocVmPub.physMemAvail hinv.vm_eq
    rw [hpe]; exact (hready.2.2.2.2.1 rfl).2
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hm_r, ho_r, hrun', hpc', hregs', hdit', htp', hex', hvm', hkf', heff'⟩ := hnext s' hs'
  have hm_eq : s'.mem = s.mem.mapZero base size := by
    rw [hm_r, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; rfl
  have hsig' : SigStateInvState s' := by
    have ho_eq : s'.os =
        (((s.os.setPhysMemAvail (s.os.physMemAvail - size)).setVmAccounting
          (s.os.totalVm + size) (s.os.dataVm + size)).clearStackRange base size) := by
      rw [ho_r, execMmapAt_rw_eq hsize_pos has_s hdata_s hphys_s]; rfl
    simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, ho_eq,
      LinuxOsState.setPhysMemAvail, LinuxOsState.setVmAccounting,
      AsmCore.LinuxOsState.clearStackRange] using hinv.sigInv
  have hva' : UserVaMappedMem s'.mem := by
    rw [hm_eq]; exact mapZero_userVaMapped hinv.userVa hbase_s.2.2.2.2.1
  have hcm : s.mem.canMap base size = true := hbase_s.2.2.2.2.2
  have hd_new_all : (rwGroundHeap base (List.replicate size 0#8)).Disjoint (h_prev.union h_fr) :=
    rwGroundHeap_disjoint_of_canMap hinv.matches_mem (by rw [List.length_replicate]; exact hcm)
  have hd_new_own : (rwGroundHeap base (List.replicate size 0#8)).Disjoint h_prev :=
    gh_disjoint_of_right_union_left hd_new_all
  have hd_new_fr : (rwGroundHeap base (List.replicate size 0#8)).Disjoint h_fr :=
    gh_disjoint_of_right_union_right hinv.disjoint_fr hd_new_all
  have hd_post_fr : ((rwGroundHeap base (List.replicate size 0#8)).union h_prev).Disjoint h_fr :=
    gh_disjoint_union_left hd_new_fr hinv.disjoint_fr
  have hm_post : (((rwGroundHeap base (List.replicate size 0#8)).union h_prev).union h_fr).Matches s'.mem := by
    rw [gh_union_assoc, hm_eq]
    exact rwGroundHeap_union_matches_mapZero hinv.matches_mem hcm
  have hct_step : ctTrace? (model.stepEffects Program.pureMem s s') = some ctD := by
    rw [heff', hinv.pc_eq]; rfl
  refine .here ⟨pc + 4#64, vm.afterMmapAnon base size MMAP_PROT_RW, ct ++ ctD, dit,
    (rwGroundHeap base (List.replicate size 0#8)).union h_prev,
    { running := hrun'
      pc_eq := hpc'.trans (congrArg (· + 4#64) hinv.pc_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      dit_eq := hdit'.trans hinv.dit_eq
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fpcr_eq := step_alloc_svc_fpcr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
      pendingMovprfx_none := step_svc_pendingMovprfx_none hs'.1 hfetch_s hinv.pendingMovprfx_none
      tpidr_eq := htp'.trans hinv.tpidr_eq
      exclFails_eq := hex'.trans hinv.exclFails_eq
      fpsr_eq := step_alloc_svc_fpsr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
      icache_synced := step_icache_synced_of_inv hinv hs'.1
      disjoint_fr := hd_post_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, rfl, hbase_valid, by rw [hregs', hrb], hd_new_own, rfl⟩

/-- Single-step oracle-coupled non-fixed anonymous `SYS_mmap` (`222`, `PROT_NONE`) in `AllocCtExec`. -/
theorem step_mmap_anon_protNone (model : LeakageModel) {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb : MachineRegs} {h_prev : GroundHeap}
    (hfetch : isRxWord s0.mem pc = true ∧ fetchMemStatic s0.mem pc = some (.system false 0#16))
    (hic0 : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hoff0 : rb.x5 = 0#64)
    (hready : MmapAnonReady vm rb.x1 MMAP_PROT_NONE rb.x3) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    let base := allocMmapBase oracle vm ct rb.x0 rb.x1 MMAP_PROT_NONE rb.x3
    let ctD : List Effect := [.pc pc, .svcObs SYS_MMAP [rb.x0, rb.x1, MMAP_PROT_NONE, rb.x3, 0#64, 0#64, base]]
    AllocCtExec model oracle s0 h_fr pc vm ct dit
      (fun s h_own => MachineRegs.ofState s = rb ∧ h_own = h_prev)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        vm' = vm.afterMmapAnon base size MMAP_PROT_NONE ∧
        ct' = ct ++ ctD ∧
        dit' = dit ∧
        ValidMmapAddr vm.toMem base size ∧
        MachineRegs.ofState sf = { rb with x0 := base } ∧
        (protNoneGroundHeap base size).Disjoint h_prev ∧
        h_post = (protNoneGroundHeap base size).union h_prev) := by
  intro size base ctD s tr h_own hinv ⟨hrb, hown_eq⟩
  rcases hown_eq.symm with rfl
  have hfetch_s : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_svc0_of_inv hinv hfetch hic0
  have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← hrb]; rfl
  have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← hrb]; rfl
  have hx2 : s.readReg64 .x2 = MMAP_PROT_NONE := by rw [← hprot, ← hrb]; rfl
  have hx3 : s.readReg64 .x3 = rb.x3 := by rw [← hrb]; rfl
  have hx5 : s.readReg64 .x5 = 0#64 := by rw [← hoff0, ← hrb]; rfl
  have hx8 : s.readReg64 .x8 = SYS_MMAP := by rw [← hnr, ← hrb]; rfl
  have hspec := allocOracle_mmap_anon_spec model horacle hinv.running hfetch_s hinv.ct_eq hinv.vm_eq
    hx8 hx5 (by rw [hx1, hx2, hx3]; exact hready) hinv.pendingMovprfx_none
  simp only [hx0, hx1, hx2, hx3] at hspec
  obtain ⟨_, hbase_valid, hprog, hnext⟩ := hspec
  have hbase_s : ValidMmapAddr s.mem base size :=
    (validMmapAddr_toMem_iff hinv.vm_eq).mp hbase_valid
  have hsize_pos : 0 < size := hbase_valid.1
  have has_s : s.os.rlimitAsExceeded size = false := by
    rw [AllocVmPub.rlimitAsExceeded_of_state hinv.vm_eq]; exact hready.2.2.2.1
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hm_r, ho_r, hrun', hpc', hregs', hdit', htp', hex', hvm', hkf', heff'⟩ := hnext s' hs'
  have hm_eq : s'.mem = (s.mem.mapZero base size).setPermNonFrozen base size Perm.protNone := by
    rw [hm_r, execMmapAt_protNone_eq hsize_pos has_s]; rfl
  have hsig' : SigStateInvState s' := by
    have ho_eq : s'.os =
        ((s.os.setVmAccounting (s.os.totalVm + size) s.os.dataVm).clearStackRange base size) := by
      rw [ho_r, execMmapAt_protNone_eq hsize_pos has_s]; rfl
    simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, ho_eq,
      LinuxOsState.setVmAccounting, AsmCore.LinuxOsState.clearStackRange] using hinv.sigInv
  have hva' : UserVaMappedMem s'.mem := by
    rw [hm_eq]; exact setPermNonFrozen_userVaMapped (mapZero_userVaMapped hinv.userVa hbase_s.2.2.2.2.1)
  have hcm : s.mem.canMap base size = true := hbase_s.2.2.2.2.2
  have hd_new_all : (protNoneGroundHeap base size).Disjoint (h_prev.union h_fr) :=
    protNoneGroundHeap_disjoint_of_canMap hinv.matches_mem hcm
  have hd_new_own : (protNoneGroundHeap base size).Disjoint h_prev :=
    gh_disjoint_of_right_union_left hd_new_all
  have hd_new_fr : (protNoneGroundHeap base size).Disjoint h_fr :=
    gh_disjoint_of_right_union_right hinv.disjoint_fr hd_new_all
  have hd_post_fr : ((protNoneGroundHeap base size).union h_prev).Disjoint h_fr :=
    gh_disjoint_union_left hd_new_fr hinv.disjoint_fr
  have hm_post : (((protNoneGroundHeap base size).union h_prev).union h_fr).Matches s'.mem := by
    rw [gh_union_assoc, hm_eq]
    exact protNoneGroundHeap_union_matches_mapProtNone hinv.matches_mem hcm
  have hct_step : ctTrace? (model.stepEffects Program.pureMem s s') = some ctD := by
    rw [heff', hinv.pc_eq]; rfl
  refine .here ⟨pc + 4#64, vm.afterMmapAnon base size MMAP_PROT_NONE, ct ++ ctD, dit,
    (protNoneGroundHeap base size).union h_prev,
    { running := hrun'
      pc_eq := hpc'.trans (congrArg (· + 4#64) hinv.pc_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      dit_eq := hdit'.trans hinv.dit_eq
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fpcr_eq := step_alloc_svc_fpcr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
      pendingMovprfx_none := step_svc_pendingMovprfx_none hs'.1 hfetch_s hinv.pendingMovprfx_none
      tpidr_eq := htp'.trans hinv.tpidr_eq
      exclFails_eq := hex'.trans hinv.exclFails_eq
      fpsr_eq := step_alloc_svc_fpsr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
      icache_synced := step_icache_synced_of_inv hinv hs'.1
      disjoint_fr := hd_post_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, rfl, hbase_valid, by rw [hregs', hrb], hd_new_own, rfl⟩

/-- Single-step oracle-coupled moving `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) in `AllocCtExec`:
    publicly resolves `ret := allocMremapRet oracle vm ct rb.x0 rb.x1 rb.x2` into EITHER:
    - move/resize success (`ValidMmapAddr ... ret newAligned`), moving `oldBs` into
      `rwGroundHeap ret (oldBs.take newAligned ++ List.replicate (newAligned - oldAligned) 0#8)`
      and updating `vm` to `vm.afterMremapMove`, OR
    - refusal (`ret = -ENOMEM ∨ ret = EFAULT_RET`), keeping `h_own` and `vm` completely unchanged. -/
theorem step_mremap_maymove (model : LeakageModel) {oracle : AllocOracle} (horacle : oracle.Valid)
    {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb : MachineRegs} {oldBs : List (BitVec 8)} {h_rest : GroundHeap}
    (hfetch : isRxWord s0.mem pc = true ∧ fetchMemStatic s0.mem pc = some (.system false 0#16))
    (hic0 : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hlen_old : oldBs.length = AsmCore.pageAlignUp rb.x1.toNat)
    (hready : MremapMaymoveReady vm rb.x0 rb.x1 rb.x2) :
    let oldAligned := AsmCore.pageAlignUp rb.x1.toNat
    let newAligned := AsmCore.pageAlignUp rb.x2.toNat
    let ret := allocMremapRet oracle vm ct rb.x0 rb.x1 rb.x2
    let newBs := oldBs.take newAligned ++ List.replicate (newAligned - oldAligned) 0#8
    let ctD : List Effect := [.pc pc, .svcObs SYS_MREMAP [rb.x0, rb.x1, rb.x2, MREMAP_MAYMOVE, 0#64, ret]]
    AllocCtExec model oracle s0 h_fr pc vm ct dit
      (fun s h_own =>
        MachineRegs.ofState s = rb ∧
        (rwGroundHeap rb.x0 oldBs).Disjoint h_rest ∧
        h_own = (rwGroundHeap rb.x0 oldBs).union h_rest)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        ct' = ct ++ ctD ∧
        dit' = dit ∧
        MachineRegs.ofState sf = { rb with x0 := ret } ∧
        ((ValidMmapAddr (vm.toMem.unmapNonFrozen rb.x0 oldAligned) ret newAligned ∧
          vm' = vm.afterMremapMove rb.x0 oldAligned ret newAligned ∧
          (rwGroundHeap ret newBs).Disjoint h_rest ∧
          h_post = (rwGroundHeap ret newBs).union h_rest) ∨
         ((ret = -ENOMEM ∨ ret = EFAULT_RET) ∧
          vm' = vm ∧
          h_post = (rwGroundHeap rb.x0 oldBs).union h_rest))) := by
  intro oldAligned newAligned ret newBs ctD s tr h_own hinv ⟨hrb, hd_old_rest, hown_eq⟩
  subst hown_eq
  have hfetch_s : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_svc0_of_inv hinv hfetch hic0
  have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← hrb]; rfl
  have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← hrb]; rfl
  have hx2 : s.readReg64 .x2 = rb.x2 := by rw [← hrb]; rfl
  have hx3 : s.readReg64 .x3 = MREMAP_MAYMOVE := by rw [← hflags, ← hrb]; rfl
  have hx8 : s.readReg64 .x8 = SYS_MREMAP := by rw [← hnr, ← hrb]; rfl
  have hspec := allocOracle_mremap_maymove_spec model horacle hinv.running hfetch_s hinv.ct_eq hinv.vm_eq
    hx8 hx3 (by rw [hx0, hx1, hx2]; exact hready) hinv.pendingMovprfx_none
  simp only [hx0, hx1, hx2] at hspec
  obtain ⟨_, hret_cases, hprog, hnext⟩ := hspec
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hrun', hpc', hregs', hdit', htp', hex', hkf', heff', hmove, hrefuse⟩ := hnext s' hs'
  have hct_step : ctTrace? (model.stepEffects Program.pureMem s s') = some ctD := by
    rw [heff', hinv.pc_eq]; rfl
  rcases hret_cases with hvalid_vm | herr
  · obtain ⟨hm', hvm', hsm, hsp, hrl⟩ := hmove hvalid_vm
    have hvalid_s : ValidMmapAddr (s.mem.unmapNonFrozen rb.x0 oldBs.length) ret newAligned := by
      rw [hlen_old]; exact (validMmapAddr_unmap_toMem_iff hinv.vm_eq).mp hvalid_vm
    have hd_old_all : (rwGroundHeap rb.x0 oldBs).Disjoint (h_rest.union h_fr) :=
      GroundHeap.disjoint_symm (gh_disjoint_union_left (GroundHeap.disjoint_symm hd_old_rest)
        (GroundHeap.disjoint_symm (gh_disjoint_of_union_left hinv.disjoint_fr)))
    have hm_all : ((rwGroundHeap rb.x0 oldBs).union (h_rest.union h_fr)).Matches s.mem := by
      rw [← gh_union_assoc]; exact hinv.matches_mem
    have ⟨hd_new_all, hm_new_all⟩ :=
      rwGroundHeap_remapRw_matches hd_old_all hm_all hvalid_s
    have hnewBs_eq : oldBs.take newAligned ++ List.replicate (newAligned - oldBs.length) 0#8 = newBs := by
      dsimp only [newBs]; rw [hlen_old]
    rw [hnewBs_eq] at hd_new_all hm_new_all
    have hd_rest_fr : h_rest.Disjoint h_fr :=
      gh_disjoint_of_union_right hd_old_rest hinv.disjoint_fr
    have hd_new_rest : (rwGroundHeap ret newBs).Disjoint h_rest :=
      gh_disjoint_of_right_union_left hd_new_all
    have hd_new_fr : (rwGroundHeap ret newBs).Disjoint h_fr :=
      gh_disjoint_of_right_union_right hd_rest_fr hd_new_all
    have hd_post_fr : ((rwGroundHeap ret newBs).union h_rest).Disjoint h_fr :=
      gh_disjoint_union_left hd_new_fr hd_rest_fr
    have hm_post : (((rwGroundHeap ret newBs).union h_rest).union h_fr).Matches s'.mem := by
      rw [gh_union_assoc, hm', ← hlen_old]; exact hm_new_all
    have hva' : UserVaMappedMem s'.mem := by
      rw [hm']; exact remapRw_userVaMapped hinv.userVa hvalid_s.2.2.2.2.1
    have hsig' : SigStateInvState s' := by
      simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, hsm, hsp, hrl] using hinv.sigInv
    refine .here ⟨pc + 4#64, vm.afterMremapMove rb.x0 oldAligned ret newAligned, ct ++ ctD, dit,
      (rwGroundHeap ret newBs).union h_rest,
      { running := hrun'
        pc_eq := hpc'.trans (congrArg (· + 4#64) hinv.pc_eq)
        vm_eq := hvm'
        ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
        dit_eq := hdit'.trans hinv.dit_eq
        keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
        userVa := hva'
        sigInv := hsig'
        fpcr_eq := step_alloc_svc_fpcr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
        pendingMovprfx_none := step_svc_pendingMovprfx_none hs'.1 hfetch_s hinv.pendingMovprfx_none
        tpidr_eq := htp'.trans hinv.tpidr_eq
        exclFails_eq := hex'.trans hinv.exclFails_eq
        fpsr_eq := step_alloc_svc_fpsr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
        icache_synced := step_icache_synced_of_inv hinv hs'.1
        disjoint_fr := hd_post_fr
        matches_mem := hm_post },
      rfl, rfl, rfl, by rw [hregs', hrb], Or.inl ⟨hvalid_vm, rfl, hd_new_rest, rfl⟩⟩
  · obtain ⟨hm', ho', hvm'⟩ := hrefuse herr
    have hsig' : SigStateInvState s' := by
      simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, ho'] using hinv.sigInv
    refine .here ⟨pc + 4#64, vm, ct ++ ctD, dit, (rwGroundHeap rb.x0 oldBs).union h_rest,
      { running := hrun'
        pc_eq := hpc'.trans (congrArg (· + 4#64) hinv.pc_eq)
        vm_eq := hvm'
        ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
        dit_eq := hdit'.trans hinv.dit_eq
        keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
        userVa := hm' ▸ hinv.userVa
        sigInv := hsig'
        fpcr_eq := step_alloc_svc_fpcr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
        pendingMovprfx_none := step_svc_pendingMovprfx_none hs'.1 hfetch_s hinv.pendingMovprfx_none
        tpidr_eq := htp'.trans hinv.tpidr_eq
        exclFails_eq := hex'.trans hinv.exclFails_eq
        fpsr_eq := step_alloc_svc_fpsr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
        icache_synced := step_icache_synced_of_inv hinv hs'.1
        disjoint_fr := hinv.disjoint_fr
        matches_mem := hm' ▸ hinv.matches_mem },
      rfl, rfl, rfl, by rw [hregs', hrb], Or.inr ⟨herr, rfl, rfl⟩⟩

/-- Single-step deterministic `SYS_munmap` (`215`) in `AllocCtExec`: frees an owned range
    `h_free` covering `[rb.x0, rb.x0 + size)` disjoint from `h_rest`, leaving `h_rest` and caller
    frame `h_fr` intact and updating `AllocVmPub` to `vm.afterMunmap`. -/
theorem step_munmap (model : LeakageModel) (oracle : AllocOracle)
    {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb : MachineRegs} {h_free h_rest : GroundHeap}
    (hfetch : isRxWord s0.mem pc = true ∧ fetchMemStatic s0.mem pc = some (.system false 0#16))
    (hic0 : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hnf : vm.toMem.allPerm (fun p => !p.frozen) rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) = true)
    (hcover : ∀ a, (a - rb.x0).toNat < AsmCore.pageAlignUp rb.x1.toNat →
      h_free.phys a ≠ none ∧ ∀ b, h_free.phys a ≠ some (.ro b)) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    let ctD : List Effect := [.pc pc, .svcObs SYS_MUNMAP [rb.x0, rb.x1, 0#64]]
    AllocCtExec model oracle s0 h_fr pc vm ct dit
      (fun s h_own =>
        MachineRegs.ofState s = rb ∧ h_free.Disjoint h_rest ∧ h_own = h_free.union h_rest)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        vm' = vm.afterMunmap rb.x0 size ∧
        ct' = ct ++ ctD ∧
        dit' = dit ∧
        MachineRegs.ofState sf = { rb with x0 := 0#64 } ∧
        h_post = h_rest) := by
  intro size ctD s tr h_own hinv ⟨hrb, hd_fr_r, hown_eq⟩
  subst hown_eq
  have hfetch_s : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_svc0_of_inv hinv hfetch hic0
  have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← hrb]; rfl
  have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← hrb]; rfl
  have hx8 : s.readReg64 .x8 = SYS_MUNMAP := by rw [← hnr, ← hrb]; rfl
  have hspec := munmap_step_spec model oracle (tr := tr) hinv.running hfetch_s hinv.vm_eq hx8
    (by rw [hx0]; exact hpg) (by rw [hx1]; exact hlen_pos)
    (by rw [hx0, hx1]; exact hlim) (by rw [hx0, hx1]; exact hnf) hinv.pendingMovprfx_none
  simp only [hx0, hx1] at hspec
  obtain ⟨hprog, hnext⟩ := hspec
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨hrun', hpc', hregs', hdit', htp', hex', hm', hvm', hkf', hsm, hsp, hrl, heff'⟩ := hnext s' hs'
  have hd_free_all : h_free.Disjoint (h_rest.union h_fr) :=
    GroundHeap.disjoint_symm (gh_disjoint_union_left (GroundHeap.disjoint_symm hd_fr_r)
      (GroundHeap.disjoint_symm (gh_disjoint_of_union_left hinv.disjoint_fr)))
  have hm_all : (h_free.union (h_rest.union h_fr)).Matches s.mem := by
    rw [← gh_union_assoc]; exact hinv.matches_mem
  have hm_post : (h_rest.union h_fr).Matches s'.mem := by
    rw [hm']; exact groundHeap_unmapNonFrozen_matches hd_free_all hm_all hcover
  have hva' : UserVaMappedMem s'.mem := by rw [hm']; exact unmapNonFrozen_userVaMapped hinv.userVa
  have hsig' : SigStateInvState s' := by
    simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, hsm, hsp, hrl] using hinv.sigInv
  have hct_step : ctTrace? (model.stepEffects Program.pureMem s s') = some ctD := by
    rw [heff', hinv.pc_eq]; rfl
  refine .here ⟨pc + 4#64, vm.afterMunmap rb.x0 size, ct ++ ctD, dit, h_rest,
    { running := hrun'
      pc_eq := hpc'.trans (congrArg (· + 4#64) hinv.pc_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      dit_eq := hdit'.trans hinv.dit_eq
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fpcr_eq := step_alloc_svc_fpcr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
      pendingMovprfx_none := step_svc_pendingMovprfx_none hs'.1 hfetch_s hinv.pendingMovprfx_none
      tpidr_eq := htp'.trans hinv.tpidr_eq
      exclFails_eq := hex'.trans hinv.exclFails_eq
      fpsr_eq := step_alloc_svc_fpsr_eq_of_inv hinv hfetch_s (by rw [hx8]; decide) hs'.1
      icache_synced := step_icache_synced_of_inv hinv hs'.1
      disjoint_fr := gh_disjoint_of_union_right hd_fr_r hinv.disjoint_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, rfl, by rw [hregs', hrb], rfl⟩

/-- Strictly demonic single-step `SYS_getrandom` (`278`) in `AllocCtExecRand`: never coupled to
    `oracle`, universally quantifying over every `randBytes : List (BitVec 8)` of length
    `rb.x1.toNat`, preserving `AllocVmPub` and caller frame `h_fr`, and emitting a fixed public
    CT trace independent of `randBytes`. -/
theorem step_getrandom (model : LeakageModel) (oracle : AllocOracle)
    {s0 : State} {h_fr : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct : List Effect} {dit : Bool}
    {rb : MachineRegs} {oldBs : List (BitVec 8)} {h_rest : GroundHeap}
    (hfetch : isRxWord s0.mem pc = true ∧ fetchMemStatic s0.mem pc = some (.system false 0#16))
    (hic0 : ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hpos : 0 < rb.x1.toNat)
    (hmax : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBs.length = rb.x1.toNat) :
    let ctD : List Effect :=
      [.pc pc, .svcObs SYS_GETRANDOM [rb.x0, rb.x1, rb.x2],
       .memWrite rb.x0 rb.x1.toNat, .syscall (.getrandom rb.x1.toNat (rb.x2.truncate 32) rb.x1)]
    AllocCtExecRand model oracle s0 h_fr pc vm ct dit
      (fun s h_own =>
        MachineRegs.ofState s = rb ∧
        (rwGroundHeap rb.x0 oldBs).Disjoint h_rest ∧
        h_own = (rwGroundHeap rb.x0 oldBs).union h_rest)
      (fun pc' vm' ct' dit' sf h_post =>
        pc' = pc + 4#64 ∧
        vm' = vm ∧
        ct' = ct ++ ctD ∧
        dit' = dit ∧
        MachineRegs.ofState sf = { rb with x0 := rb.x1 } ∧
        ∃ randBytes : List (BitVec 8),
          randBytes.length = rb.x1.toNat ∧
          (rwGroundHeap rb.x0 randBytes).Disjoint h_rest ∧
          h_post = (rwGroundHeap rb.x0 randBytes).union h_rest) := by
  intro ctD s tr h_own hinv ⟨hrb, hd_old_rest, hown_eq⟩
  subst hown_eq
  have hfetch_s : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_svc0_of_inv hinv hfetch hic0
  have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← hrb]; rfl
  have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← hrb]; rfl
  have hx2 : s.readReg64 .x2 = rb.x2 := by rw [← hrb]; rfl
  have hx8 : s.readReg64 .x8 = SYS_GETRANDOM := by rw [← hnr, ← hrb]; rfl
  have hlen64 : rb.x1.toNat ≤ 2 ^ 64 := by
    have : MAX_RW_COUNT ≤ 2 ^ 64 := by decide
    omega
  have hd_old_all : (rwGroundHeap rb.x0 oldBs).Disjoint (h_rest.union h_fr) :=
    GroundHeap.disjoint_symm (gh_disjoint_union_left (GroundHeap.disjoint_symm hd_old_rest)
      (GroundHeap.disjoint_symm (gh_disjoint_of_union_left hinv.disjoint_fr)))
  have hm_all : ((rwGroundHeap rb.x0 oldBs).union (h_rest.union h_fr)).Matches s.mem := by
    rw [← gh_union_assoc]; exact hinv.matches_mem
  have hm_old : (rwGroundHeap rb.x0 oldBs).Matches s.mem :=
    GroundHeap.matches_union_left hd_old_all hm_all
  have hcw : s.mem.canWrite rb.x0 rb.x1.toNat = true := by
    have haux : ∀ (off len : Nat), off + len ≤ oldBs.length →
        s.mem.canWrite (rb.x0 + BitVec.ofNat 64 off) len = true := by
      intro off len; induction len generalizing off with
      | zero => intro _; rfl
      | succ k ih =>
        intro hle
        simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true, Bool.not_eq_true']
        have hoff_lt : off < oldBs.length := by omega
        have hsub : ((rb.x0 + BitVec.ofNat 64 off) - rb.x0).toNat = off := by
          have : (rb.x0 + BitVec.ofNat 64 off) - rb.x0 = BitVec.ofNat 64 off := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hcell : (rwGroundHeap rb.x0 oldBs).phys (rb.x0 + BitVec.ofNat 64 off) =
            some (.rw (oldBs[off]'hoff_lt)) := by
          dsimp only [rwGroundHeap]
          have h1 : ((rb.x0 + BitVec.ofNat 64 off) - rb.x0).toNat < oldBs.length := by
            rw [hsub]; exact hoff_lt
          simp only [h1, ↓reduceDIte]
          congr 2; simp only [hsub]
        have hp := (hm_old.1 _ _ hcell).2.1
        refine ⟨by rw [hp]; decide, ?_⟩
        have hadd : (rb.x0 + BitVec.ofNat 64 off) + 1#64 = rb.x0 + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 1).symm
        have hih := ih (off + 1) (by omega)
        rw [← hadd] at hih
        exact hih
    simpa [hlen] using haux 0 rb.x1.toNat (by omega)
  have hspec := getrandom_step_spec model oracle (tr := tr) hinv.running hfetch_s hinv.vm_eq hx8
    (by rw [hx2]; exact hflags_mask) (by rw [hx2]; exact hflags_excl)
    (by rw [hx1]; exact hpos) (by rw [hx1]; exact hmax) (by rw [hx0, hx1]; exact hcw)
    hinv.pendingMovprfx_none
  simp only [hx0, hx1, hx2] at hspec
  obtain ⟨hprog, hnext⟩ := hspec
  refine .step hinv.running hprog fun s' hs' => ?_
  obtain ⟨randBytes, hrand_len, hrun', hpc', hregs', hdit', htp', hex', hm', ho', hvm', hkf', heff'⟩ :=
    hnext s' hs'
  have ⟨hd_new_all, hm_new_all⟩ :=
    rwGroundHeap_writeBytes_matches (hlen.trans hrand_len.symm) (hrand_len ▸ hlen64) hd_old_all hm_all
  have hd_rest_fr : h_rest.Disjoint h_fr :=
    gh_disjoint_of_union_right hd_old_rest hinv.disjoint_fr
  have hd_new_rest : (rwGroundHeap rb.x0 randBytes).Disjoint h_rest :=
    gh_disjoint_of_right_union_left hd_new_all
  have hd_new_fr : (rwGroundHeap rb.x0 randBytes).Disjoint h_fr :=
    gh_disjoint_of_right_union_right hd_rest_fr hd_new_all
  have hd_post_fr : ((rwGroundHeap rb.x0 randBytes).union h_rest).Disjoint h_fr :=
    gh_disjoint_union_left hd_new_fr hd_rest_fr
  have hm_post : (((rwGroundHeap rb.x0 randBytes).union h_rest).union h_fr).Matches s'.mem := by
    rw [gh_union_assoc, hm']; exact hm_new_all
  have hva' : UserVaMappedMem s'.mem := by rw [hm']; exact writeBytes_userVaMapped hinv.userVa
  have hsig' : SigStateInvState s' := by
    simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, ho'] using hinv.sigInv
  have hct_step : ctTrace? (model.stepEffects Program.pureMem s s') = some ctD := by
    rw [heff', hinv.pc_eq]; rfl
  refine .here ⟨pc + 4#64, vm, ct ++ ctD, dit, (rwGroundHeap rb.x0 randBytes).union h_rest,
    { running := hrun'
      pc_eq := hpc'.trans (congrArg (· + 4#64) hinv.pc_eq)
      vm_eq := hvm'
      ct_eq := ctTrace?_append_some hinv.ct_eq hct_step
      dit_eq := hdit'.trans hinv.dit_eq
      keepsFrozen := keepsFrozen_trans hinv.keepsFrozen hkf'
      userVa := hva'
      sigInv := hsig'
      fpcr_eq := step_allocRand_getrandom_fpcr_eq_of_inv hinv hfetch_s hx8 hs'.1
      pendingMovprfx_none := step_svc_pendingMovprfx_none hs'.1 hfetch_s hinv.pendingMovprfx_none
      tpidr_eq := htp'.trans hinv.tpidr_eq
      exclFails_eq := hex'.trans hinv.exclFails_eq
      fpsr_eq := step_allocRand_getrandom_fpsr_eq_of_inv hinv hfetch_s hx8 hs'.1
      icache_synced := step_icache_synced_of_inv hinv hs'.1
      disjoint_fr := hd_post_fr
      matches_mem := hm_post },
    rfl, rfl, rfl, rfl, by rw [hregs', hrb], randBytes, hrand_len, hd_new_rest, rfl⟩

end AllocCtExec

/-! ## 5. Top-Level Adequacy Bridges into `Specs.Dsl.Ct` -/

private theorem wellFormedEntry_to_va_sig' {s0 : State} (hwf : WellFormedEntry s0) :
    UserVaMappedMem s0.mem ∧ SigStateInvState s0 ∧ s0.fpcr = 0#32 := by
  refine ⟨hwf.1, ⟨hwf.2.1.1, hwf.2.1.2, ?_⟩, hwf.2.2.2⟩
  have hr := hwf.2.2.1
  cases hrl : s0.os.rlimits with
  | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl

/-- Pure Boolean form of `LeakageModel.Exit s0 sf` in terms of entry/exit `PSTATE.DIT` bits. -/
@[expose] def modelExitDit : LeakageModel → Bool → Bool → Prop
  | .armFeatDit .callerEnabled, _, df => df = true
  | .armFeatDit .selfEnabled, d0, df => d0 = true → df = true
  | .armFeatDitPlusFmov .callerEnabled, _, df => df = true
  | .armFeatDitPlusFmov .selfEnabled, d0, df => d0 = true → df = true
  | .classicCt, _, _ => True

private theorem leakageModel_exit_of_dit {model : LeakageModel} {s0 sf : State} {d0 df : Bool}
    (hd0 : s0.dit = d0) (hdf : sf.dit = df) (h : modelExitDit model d0 df) :
    model.Exit s0 sf := by
  cases model with
  | armFeatDit dp | armFeatDitPlusFmov dp =>
    cases dp with
    | callerEnabled => exact hdf.trans h
    | selfEnabled => intro hs0; exact hdf.trans (h (hd0.symm.trans hs0))
  | classicCt => trivial

/-- Top-level adequacy bridge from `AllocCtExec` into `Specs.Dsl.subroutine_ct_with` under
    `EnvModel.linuxAlloc` and any `LeakageModel` (`.armFeatDit`, `.armFeatDitPlusFmov`,
    `.classicCt`). -/
theorem subroutine_ct_with_linuxAlloc_of_allocCtExec
    {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (traceOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (hExitDit : ∀ oracle cenv envPub loc p,
      modelExitDit model cenv.dit (exitDitOf oracle cenv envPub loc p))
    (hExec : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∀ (s : Sec p) (R : Specs.Dsl.SepProp) (s0 : State) (h_pre h_fr : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) →
          ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExec model oracle s0 (toGroundHeap h_fr) entry_pc
            (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit
            (fun st h_own => st = s0 ∧ h_own = toGroundHeap h_pre)
            (fun pc' _ ct' dit' sf h_post =>
              pc' = cenv.lr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              dit' = exitDitOf oracle cenv envPub loc p ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds h_dsl)) :
    subroutine_ct_with model EnvModel.linuxAlloc abi codeLoaded entry_pc validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvloc
  change AllocOracle at oracle
  change oracle.Valid at horacle
  change LinuxVmPub at envPub
  refine ⟨traceOf oracle cenv envPub loc p,
    ⟨cenv.tpidrEl0, exitDitOf oracle cenv envPub loc p, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_⟩
  intro s R s0 hentry hpub hsep
  change LinuxVmPub.ofState s0 = envPub at hpub
  rcases hsep with ⟨h_all, ⟨h_pre, h_fr, hd_dsl, rfl, hpre_dsl, hfr_dsl⟩, hm_all⟩
  have hd_pf : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
    (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd_dsl
  have hm_pf : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_all
  have ⟨hva0, hsig0, hfpcr0⟩ := wellFormedEntry_to_va_sig' (hEntryWf s0 hentry.2.2.2.1)
  have hcenv := hentry.2.1
  have hdit0 : s0.dit = cenv.dit := congrArg CallEnv.dit hcenv
  have htp0 : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv
  have hex0 : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv
  have hfpcr_cenv : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv
  have hfpsr0 : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv
  have hlr0 : s0.readReg64 .lr = cenv.lr := congrArg CallEnv.lr hcenv
  have hinv0 : AllocVmFrameInv model s0 (toGroundHeap h_fr) entry_pc
      (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit s0 [] (toGroundHeap h_pre) :=
    { running := hentry.1.2.1
      pc_eq := hentry.1.1
      vm_eq := by rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
      ct_eq := rfl
      dit_eq := hdit0
      keepsFrozen := keepsFrozen_refl s0.mem
      userVa := hva0
      sigInv := hsig0
      fpcr_eq := hfpcr0
      pendingMovprfx_none := hentry.1.2.2.2
      tpidr_eq := rfl
      exclFails_eq := rfl
      fpsr_eq := rfl
      icache_synced := fun _ _ h => h
      disjoint_fr := hd_pf
      matches_mem := hm_pf }
  have hrun := hExec oracle horacle cenv envPub loc p hvloc s R s0 h_pre h_fr hentry hpub
    hpre_dsl hfr_dsl hd_pf hm_pf s0 [] (toGroundHeap h_pre) hinv0 ⟨rfl, rfl⟩
  refine hrun.mono fun sf tr' ⟨pc', _, ct', dit', h_post, hinv', hpc_lr, hct_eq, hdit_eq,
      hcc, hx18, h_dsl, hsub_dsl, hdsl_post⟩ => ?_
  have hsf_pc : sf.pc = s0.readReg64 .lr := by rw [hinv'.pc_eq, hpc_lr, hlr0]
  have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
    cases abi.tpidr with
    | unconstrained => trivial
    | preserved => exact hinv'.tpidr_eq
  have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
    GroundHeap.sub_disjoint_left hsub_dsl hinv'.disjoint_fr
  have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
    GroundHeap.sub_union_matches_left hsub_dsl hinv'.disjoint_fr hinv'.matches_mem
  have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
    (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
  have hret_outcome : SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf :=
    Or.inl ⟨⟨hsf_pc, hcc.1, hinv'.running⟩, ⟨hcc, hx18, htpidr_dsl⟩,
      ⟨h_dsl.union h_fr,
        ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
        hm_dsl_fr⟩⟩
  refine ⟨hret_outcome, hinv'.running, ?_, ?_⟩
  · intro _
    refine ⟨leakageModel_exit_of_dit hdit0 (hinv'.dit_eq.trans hdit_eq)
      (hExitDit oracle cenv envPub loc p), ?_⟩
    have hfpcr_sf : sf.fpcr = cenv.fpcr := (hinv'.fpcr_eq.trans hfpcr0.symm).trans hfpcr_cenv
    unfold ExitEnv.ofState
    rw [hinv'.tpidr_eq, htp0, hinv'.dit_eq, hdit_eq, hinv'.exclFails_eq, hex0, hfpcr_sf, hinv'.fpsr_eq, hfpsr0]
  · rw [hinv'.ct_eq, hct_eq]

/-- Top-level `ComputesCT` bridge for `EnvModel.linuxAlloc` via `AllocCtExec`. -/
theorem computesCt_linuxAlloc_of_allocCtExec
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets model EnvModel.linuxAlloc codeLoaded entry_pc entryInv)
    (traceOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (hExitDit : ∀ oracle cenv envPub loc p,
      modelExitDit model cenv.dit (exitDitOf oracle cenv envPub loc p))
    (hExec : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (s : Sec p) (R : Specs.Dsl.SepProp) (s0 : State) (h_pre h_fr : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (enc.pre loc p s s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) →
          ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExec model oracle s0 (toGroundHeap h_fr) entry_pc
            (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit
            (fun st h_own => st = s0 ∧ h_own = toGroundHeap h_pre)
            (fun pc' _ ct' dit' sf h_post =>
              pc' = cenv.lr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              dit' = exitDitOf oracle cenv envPub loc p ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (enc.post loc p s (f p s) s0 sf).holds h_dsl)) :
    ComputesCT model EnvModel.linuxAlloc codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal,
   subroutine_ct_with_linuxAlloc_of_allocCtExec model abi codeLoaded entry_pc enc.validLayout
     (enc.toSpec f) hEntryWf traceOf exitDitOf hExitDit hExec⟩

/-- Top-level adequacy bridge from `AllocCtExecRand` into `Specs.Dsl.subroutine_ct_with` under
    `EnvModel.linuxAllocRand` and any `LeakageModel` (`.armFeatDit`, `.armFeatDitPlusFmov`,
    `.classicCt`). -/
theorem subroutine_ct_with_linuxAllocRand_of_allocCtExecRand
    {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (traceOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (hExitDit : ∀ oracle cenv envPub loc p,
      modelExitDit model cenv.dit (exitDitOf oracle cenv envPub loc p))
    (hExec : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∀ (s : Sec p) (R : Specs.Dsl.SepProp) (s0 : State) (h_pre h_fr : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) →
          ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExecRand model oracle s0 (toGroundHeap h_fr) entry_pc
            (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit
            (fun st h_own => st = s0 ∧ h_own = toGroundHeap h_pre)
            (fun pc' _ ct' dit' sf h_post =>
              pc' = cenv.lr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              dit' = exitDitOf oracle cenv envPub loc p ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds h_dsl)) :
    subroutine_ct_with model EnvModel.linuxAllocRand abi codeLoaded entry_pc validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvloc
  change AllocOracle at oracle
  change oracle.Valid at horacle
  change LinuxVmPub at envPub
  refine ⟨traceOf oracle cenv envPub loc p,
    ⟨cenv.tpidrEl0, exitDitOf oracle cenv envPub loc p, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_⟩
  intro s R s0 hentry hpub hsep
  change LinuxVmPub.ofState s0 = envPub at hpub
  rcases hsep with ⟨h_all, ⟨h_pre, h_fr, hd_dsl, rfl, hpre_dsl, hfr_dsl⟩, hm_all⟩
  have hd_pf : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
    (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd_dsl
  have hm_pf : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_all
  have ⟨hva0, hsig0, hfpcr0⟩ := wellFormedEntry_to_va_sig' (hEntryWf s0 hentry.2.2.2.1)
  have hcenv := hentry.2.1
  have hdit0 : s0.dit = cenv.dit := congrArg CallEnv.dit hcenv
  have htp0 : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv
  have hex0 : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv
  have hfpcr_cenv : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv
  have hfpsr0 : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv
  have hlr0 : s0.readReg64 .lr = cenv.lr := congrArg CallEnv.lr hcenv
  have hinv0 : AllocVmFrameInv model s0 (toGroundHeap h_fr) entry_pc
      (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit s0 [] (toGroundHeap h_pre) :=
    { running := hentry.1.2.1
      pc_eq := hentry.1.1
      vm_eq := by rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
      ct_eq := rfl
      dit_eq := hdit0
      keepsFrozen := keepsFrozen_refl s0.mem
      userVa := hva0
      sigInv := hsig0
      fpcr_eq := hfpcr0
      pendingMovprfx_none := hentry.1.2.2.2
      tpidr_eq := rfl
      exclFails_eq := rfl
      fpsr_eq := rfl
      icache_synced := fun _ _ h => h
      disjoint_fr := hd_pf
      matches_mem := hm_pf }
  have hrun := hExec oracle horacle cenv envPub loc p hvloc s R s0 h_pre h_fr hentry hpub
    hpre_dsl hfr_dsl hd_pf hm_pf s0 [] (toGroundHeap h_pre) hinv0 ⟨rfl, rfl⟩
  refine hrun.mono fun sf tr' ⟨pc', _, ct', dit', h_post, hinv', hpc_lr, hct_eq, hdit_eq,
      hcc, hx18, h_dsl, hsub_dsl, hdsl_post⟩ => ?_
  have hsf_pc : sf.pc = s0.readReg64 .lr := by rw [hinv'.pc_eq, hpc_lr, hlr0]
  have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
    cases abi.tpidr with
    | unconstrained => trivial
    | preserved => exact hinv'.tpidr_eq
  have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
    GroundHeap.sub_disjoint_left hsub_dsl hinv'.disjoint_fr
  have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
    GroundHeap.sub_union_matches_left hsub_dsl hinv'.disjoint_fr hinv'.matches_mem
  have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
    (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
  have hret_outcome : SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf :=
    Or.inl ⟨⟨hsf_pc, hcc.1, hinv'.running⟩, ⟨hcc, hx18, htpidr_dsl⟩,
      ⟨h_dsl.union h_fr,
        ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
        hm_dsl_fr⟩⟩
  refine ⟨hret_outcome, hinv'.running, ?_, ?_⟩
  · intro _
    refine ⟨leakageModel_exit_of_dit hdit0 (hinv'.dit_eq.trans hdit_eq)
      (hExitDit oracle cenv envPub loc p), ?_⟩
    have hfpcr_sf : sf.fpcr = cenv.fpcr := (hinv'.fpcr_eq.trans hfpcr0.symm).trans hfpcr_cenv
    unfold ExitEnv.ofState
    rw [hinv'.tpidr_eq, htp0, hinv'.dit_eq, hdit_eq, hinv'.exclFails_eq, hex0, hfpcr_sf, hinv'.fpsr_eq, hfpsr0]
  · rw [hinv'.ct_eq, hct_eq]

/-- Top-level `ComputesCT` bridge for `EnvModel.linuxAllocRand` via `AllocCtExecRand`. -/
theorem computesCt_linuxAllocRand_of_allocCtExecRand
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets model EnvModel.linuxAllocRand codeLoaded entry_pc entryInv)
    (traceOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (hExitDit : ∀ oracle cenv envPub loc p,
      modelExitDit model cenv.dit (exitDitOf oracle cenv envPub loc p))
    (hExec : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (s : Sec p) (R : Specs.Dsl.SepProp) (s0 : State) (h_pre h_fr : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (enc.pre loc p s s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) →
          ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExecRand model oracle s0 (toGroundHeap h_fr) entry_pc
            (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit
            (fun st h_own => st = s0 ∧ h_own = toGroundHeap h_pre)
            (fun pc' _ ct' dit' sf h_post =>
              pc' = cenv.lr ∧
              ct' = traceOf oracle cenv envPub loc p ∧
              dit' = exitDitOf oracle cenv envPub loc p ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (enc.post loc p s (f p s) s0 sf).holds h_dsl)) :
    ComputesCT model EnvModel.linuxAllocRand codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal,
   subroutine_ct_with_linuxAllocRand_of_allocCtExecRand model abi codeLoaded entry_pc enc.validLayout
     (enc.toSpec f) hEntryWf traceOf exitDitOf hExitDit hExec⟩

/-- Lift any `subroutine_ct_with model EnvModel.linuxAlloc` certificate cleanly to
    `EnvModel.linuxAllocRand` (any `SYS_getrandom` would trap with `.Exception` under
    `EnvModel.linuxAlloc`, violating `SubroutineOutcomeWith`). -/
theorem subroutine_ct_with_linuxAlloc_to_linuxAllocRand
    {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)} {entryInv : State → Prop}
    (h : subroutine_ct_with model EnvModel.linuxAlloc abi codeLoaded entry_pc validLayout spec entryInv) :
    subroutine_ct_with model EnvModel.linuxAllocRand abi codeLoaded entry_pc validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, exitEnv, exitStatus, hsec⟩ := h oracle horacle cenv envPub loc p hvl
  refine ⟨trace, exitEnv, exitStatus, fun s R s0 hentry hpub hsat => ?_⟩
  refine ModelStepReaches.linuxAlloc_to_linuxAllocRand ?_ (hsec s R s0 hentry hpub hsat)
  intro sf _ msg ⟨hout, _, _, _⟩ hst
  rcases hout with ⟨⟨_, _, hrun⟩, _⟩ | ⟨hpan, _⟩ | ⟨_, hex, _⟩ | ⟨hoom, _⟩
  · rw [hrun] at hst; cases hst
  · rw [hpan] at hst; cases hst
  · rw [hex] at hst; cases hst
  · rw [hoom] at hst; cases hst

/-- Direct top-level adequacy bridge from history-indexed separation logic (`ReachesEffHistInv`
    fed with `model.stepEffects Program.pureMem`) into `Specs.Dsl.subroutine_ct_with` under
    `EnvModel.linuxAlloc`. -/
theorem subroutine_ct_with_linuxAlloc_of_reachesEffHistInv
    {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (traceOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (hHist : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
          h_pre.Matches s0.mem →
          ∃ (frozenDom : BitVec 64 → Bool) (ctx P_pre : AtomSep.SepProp)
            (Pstate : State → Prop) (Pstate' : BitVec 64 → State → Prop)
            (P_reg : BitVec 64 → MachineRegs → Prop)
            (R_post : BitVec 64 → MachineRegs → AtomSep.SepProp)
            (dqDit : Dfrac),
            (∀ pc' rb', SepNoStop (R_post pc' rb')) ∧
            (∀ m, codeLoaded m → ∀ a, frozenDom a = true →
              (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧
              m.isLazyFree a = false) ∧
            (memPool s0.mem frozenDom ⊢ |==> ctx) ∧
            Pstate s0 ∧
            GroundHoldsAt s0 (toGroundHeap h_pre) P_pre ∧
            ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)
              (model.stepEffects Program.pureMem) (fun _ _ => False) Pstate Pstate' entry_pc
              (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
                (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
                  ditOwn .full cenv.dit ∗ memCreditsUnbounded))
              (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
                (ctTraceOwn (traceOf oracle cenv envPub loc p) ∗
                  ditOwn dqDit (exitDitOf oracle cenv envPub loc p))) ∧
            (∀ sf h_post,
              Pstate' sf.pc sf →
              P_reg sf.pc (MachineRegs.ofState sf) →
              GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
              sf.pc = cenv.lr ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              model.Exit s0 sf ∧
              sf.tpidrEl0 = s0.tpidrEl0 ∧
              sf.exclFails = s0.exclFails ∧
              sf.fpsr = s0.fpsr ∧
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (spec.post (loc, ⟨p, s⟩) s0 sf).holds h_dsl)) :
    subroutine_ct_with model EnvModel.linuxAlloc abi codeLoaded entry_pc validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvloc
  change AllocOracle at oracle
  change oracle.Valid at horacle
  change LinuxVmPub at envPub
  refine ⟨traceOf oracle cenv envPub loc p,
    ⟨cenv.tpidrEl0, exitDitOf oracle cenv envPub loc p, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_⟩
  intro s R s0 hentry hpub hsep
  change LinuxVmPub.ofState s0 = envPub at hpub
  rcases hsep with ⟨h_all, ⟨h_pre, h_fr, hd_dsl, rfl, hpre_dsl, hfr_dsl⟩, hm_all⟩
  have hd_pf : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
    (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd_dsl
  have hm_pf : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_all
  have hm_pre_g : (toGroundHeap h_pre).Matches s0.mem := GroundHeap.matches_union_left hd_pf hm_pf
  have hm_pre : h_pre.Matches s0.mem := (toGroundHeap_matches_iff _ _).mp hm_pre_g
  have ⟨hva0, hsig0, hfpcr0⟩ := wellFormedEntry_to_va_sig' (hEntryWf s0 hentry.2.2.2.1)
  have hcenv := hentry.2.1
  have hdit0 : s0.dit = cenv.dit := congrArg CallEnv.dit hcenv
  have htp0 : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv
  have hex0 : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv
  have hfpcr_cenv : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv
  have hfpsr0 : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv
  have hlr0 : s0.readReg64 .lr = cenv.lr := congrArg CallEnv.lr hcenv
  obtain ⟨frozenDom, ctx, P_pre, Pstate, Pstate', P_reg, R_post, dqDit,
    hns, hfrozen, hctx, hpst0, hpre_at, hreaches, hpost⟩ :=
    hHist oracle horacle cenv envPub loc p hvloc s s0 h_pre hentry hpub hpre_dsl hm_pre
  rw [← hdit0] at hreaches
  have hraw := @ReachesEffHistInv.ground_adequacy_reaches
    (EnvModel.linuxAlloc.step oracle) (model.stepEffects Program.pureMem)
    (ModelStepReaches model EnvModel.linuxAlloc oracle)
    ModelStepReaches.here ModelStepReaches.step (fun himp h => h.mono himp)
    Pstate Pstate' s0 entry_pc (toGroundHeap h_pre) (toGroundHeap h_fr)
    frozenDom ctx P_pre P_reg R_post
    (fun _ _ => traceOf oracle cenv envPub loc p) dqDit
    (fun _ _ => exitDitOf oracle cenv envPub loc p) hns
    hentry.1.2.1 hentry.1.1 hpst0 hva0 hsig0 hd_pf hm_pf
    (hfrozen s0.mem hentry.2.2.2.2.1) hctx hpre_at hreaches
    (fun a hdom _ => codeIcacheSynced_of_frozenDom hfrozen hentry.2.2.2.2.2 a hdom)
  refine hraw.mono fun sf eff_raw ⟨h_post, hsf_run, hPst', hPreg, hd_post, hm_post, hRPost,
      hct_eq, hdit_sf⟩ => ?_
  obtain ⟨hpc_lr, hcc, hx18, hmodExit, htp_eq, hex_eq, hfpsr_eq, h_dsl, hsub_dsl, hdsl_post⟩ :=
    hpost sf h_post hPst' hPreg hRPost
  have hsf_pc : sf.pc = s0.readReg64 .lr := hpc_lr.trans hlr0.symm
  have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
    cases abi.tpidr with
    | unconstrained => trivial
    | preserved => exact htp_eq
  have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
    GroundHeap.sub_disjoint_left hsub_dsl hd_post
  have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
    GroundHeap.sub_union_matches_left hsub_dsl hd_post hm_post
  have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
    (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
  have hret_outcome : SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf :=
    Or.inl ⟨⟨hsf_pc, hcc.1, hsf_run⟩, ⟨hcc, hx18, htpidr_dsl⟩,
      ⟨h_dsl.union h_fr,
        ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
        hm_dsl_fr⟩⟩
  refine ⟨hret_outcome, hsf_run, ?_, hct_eq⟩
  intro _
  refine ⟨hmodExit, ?_⟩
  have hfpcr_sf : sf.fpcr = cenv.fpcr := ((GroundHoldsAt.fpcr_eq hRPost).trans hfpcr0.symm).trans hfpcr_cenv
  unfold ExitEnv.ofState
  rw [htp_eq, htp0, hdit_sf, hex_eq, hex0, hfpcr_sf, hfpsr_eq, hfpsr0]

/-- Direct `ComputesCT` bridge for `EnvModel.linuxAlloc` via `ReachesEffHistInv`. -/
theorem computesCt_linuxAlloc_of_reachesEffHistInv
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (htotal : enc.TotalOnSecrets model EnvModel.linuxAlloc codeLoaded entry_pc entryInv)
    (traceOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (hHist : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (enc.pre loc p s s0).holds h_pre →
          h_pre.Matches s0.mem →
          ∃ (frozenDom : BitVec 64 → Bool) (ctx P_pre : AtomSep.SepProp)
            (Pstate : State → Prop) (Pstate' : BitVec 64 → State → Prop)
            (P_reg : BitVec 64 → MachineRegs → Prop)
            (R_post : BitVec 64 → MachineRegs → AtomSep.SepProp)
            (dqDit : Dfrac),
            (∀ pc' rb', SepNoStop (R_post pc' rb')) ∧
            (∀ m, codeLoaded m → ∀ a, frozenDom a = true →
              (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧
              m.isLazyFree a = false) ∧
            (memPool s0.mem frozenDom ⊢ |==> ctx) ∧
            Pstate s0 ∧
            GroundHoldsAt s0 (toGroundHeap h_pre) P_pre ∧
            ReachesEffHistInv (EnvModel.linuxAlloc.step oracle)
              (model.stepEffects Program.pureMem) (fun _ _ => False) Pstate Pstate' entry_pc
              (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
                (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
                  ditOwn .full cenv.dit ∗ memCreditsUnbounded))
              (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
                (ctTraceOwn (traceOf oracle cenv envPub loc p) ∗
                  ditOwn dqDit (exitDitOf oracle cenv envPub loc p))) ∧
            (∀ sf h_post,
              Pstate' sf.pc sf →
              P_reg sf.pc (MachineRegs.ofState sf) →
              GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
              sf.pc = cenv.lr ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              model.Exit s0 sf ∧
              sf.tpidrEl0 = s0.tpidrEl0 ∧
              sf.exclFails = s0.exclFails ∧
              sf.fpsr = s0.fpsr ∧
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (enc.post loc p s (f p s) s0 sf).holds h_dsl)) :
    ComputesCT model EnvModel.linuxAlloc codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal,
   subroutine_ct_with_linuxAlloc_of_reachesEffHistInv model abi codeLoaded entry_pc enc.validLayout
     (enc.toSpec f) hEntryWf traceOf exitDitOf hHist⟩

/-- Lift an `AllocCtExec` segment whose emitted CT trace avoids all breakpoint sites `sites`
    directly into `DeclassReaches model EnvModel.linuxAlloc oracle sites splice ... []`,
    enabling seamless composition with `SubroutineCtDeclass.lean` (`ComputesCTDeclass`). -/
theorem allocCtExec_to_declassReaches_avoiding
    {model : LeakageModel} {oracle : AllocOracle} {sites : CutMap} {splice : Bool}
    {s0 s : State} {h_fr h_own : GroundHeap}
    {pc : BitVec 64} {vm : AllocVmPub} {ct ctEnd : List Effect} {dit : Bool}
    {tr : List Effect}
    {P : State → GroundHeap → Prop}
    {Q : BitVec 64 → AllocVmPub → List Effect → Bool → State → GroundHeap → Prop}
    (hinv : AllocVmFrameInv model s0 h_fr pc vm ct dit s tr h_own)
    (hP : P s h_own)
    (hExec : AllocCtExec model oracle s0 h_fr pc vm ct dit P
      (fun pc' vm' ct' dit' sf h_post =>
        ct' = ct ++ ctEnd ∧ Q pc' vm' ct' dit' sf h_post))
    (havoid : traceAvoidsSites sites ctEnd) :
    DeclassReaches model EnvModel.linuxAlloc oracle sites splice
      (fun sf tr' =>
        ∃ pc' vm' dit' h_post,
          AllocVmFrameInv model s0 h_fr pc' vm' (ct ++ ctEnd) dit' sf tr' h_post ∧
          Q pc' vm' (ct ++ ctEnd) dit' sf h_post)
      [] s tr := by
  have hm := hExec s tr h_own hinv hP
  refine DeclassReaches.of_modelStepReaches_ctTrace_avoiding hinv.ct_eq havoid
    (fun sf tr' ⟨_, _, _, _, hinv', _⟩ => hinv'.ct_eq)
    (hm.mono fun sf tr' ⟨pc', vm', ct', dit', h_post, hinv', hct', hq⟩ => by
      subst hct'
      exact ⟨pc', vm', dit', h_post, hinv', hq⟩)

/-- Single-branch `ComputesCTDeclass` adequacy bridge under `EnvModel.linuxAlloc` composing a
    Phase-1 `AllocCtExec` prefix (before the `.branch invert` cut) and a Phase-2 `AllocCtExec`
    suffix (after the `.branch invert` cut) via `SubroutineCtDeclass.computesCTDeclass_of_single_branch`. -/
theorem computesCtDeclass_linuxAlloc_of_single_branch_alloc
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (bOf : (p : Pub) → Sec p → Bool)
    (enc : FnEncoding Layout Pub Sec Out)
    (cutPc : BitVec 64) (invert : Bool)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hcut_rx : ∀ m, codeLoaded m → isRxWord m cutPc = true)
    (htotal : enc.TotalOnSecrets model EnvModel.linuxAlloc codeLoaded entry_pc entryInv)
    (t1Of : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → List Effect)
    (vm1Of : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → AllocVmPub)
    (dit1Of : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool)
    (tCutOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool → List Effect)
    (t2Of : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool → List Effect)
    (exitDitOf : AllocOracle → CallEnv → LinuxVmPub → Layout → Pub → Bool → Bool)
    (hExitDit : ∀ oracle cenv envPub loc p b,
      modelExitDit model cenv.dit (exitDitOf oracle cenv envPub loc p b))
    (Mid : AllocOracle → CallEnv → LinuxVmPub → Layout → (p : Pub) → Sec p → State → State → GroundHeap → Prop)
    (ht1_avoid : ∀ oracle cenv envPub loc p,
      traceAvoidsSites [(cutPc, .branch invert)] (t1Of oracle cenv envPub loc p))
    (ht2_avoid : ∀ oracle cenv envPub loc p b,
      traceAvoidsSites [(cutPc, .branch invert)] (t2Of oracle cenv envPub loc p b))
    (hPhase1 : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (s : Sec p) (R : Specs.Dsl.SepProp) (s0 : State) (h_pre h_fr : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          (enc.pre loc p s s0).holds h_pre →
          R.holds h_fr →
          (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) →
          ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem →
          AllocCtExec model oracle s0 (toGroundHeap h_fr) entry_pc
            (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit
            (fun st h_own => st = s0 ∧ h_own = toGroundHeap h_pre)
            (fun pc' vm' ct' dit' s1 h1 =>
              pc' = cutPc ∧
              vm' = vm1Of oracle cenv envPub loc p ∧
              ct' = t1Of oracle cenv envPub loc p ∧
              dit' = dit1Of oracle cenv envPub loc p ∧
              (∃ inst actual offset,
                Program.pureMem.fetchMem s1.mem cutPc = some inst ∧
                condBranchInfo? s1 inst = some (actual, offset) ∧
                actual = (bOf p s != invert)) ∧
              Mid oracle cenv envPub loc p s s0 s1 h1))
    (hPhase2 : ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (b : Bool), (∃ s : Sec p, bOf p s = b) →
        ∀ (s : Sec p) (R : Specs.Dsl.SepProp) (s0 s1 : State) (h1 : GroundHeap) (h_fr : Specs.Dsl.Heap)
          (inst : Instr) (actual : Bool) (offset : BitVec 64),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          LinuxVmPub.ofState s0 = envPub →
          R.holds h_fr →
          Mid oracle cenv envPub loc p s s0 s1 h1 →
          s1.status = .Running →
          s1.pc = cutPc →
          Program.pureMem.fetchMem s1.mem cutPc = some inst →
          condBranchInfo? s1 inst = some (actual, offset) →
          actual = (bOf p s != invert) →
          let taken := b != invert
          let st_after := if taken then s1.setPC (cutPc + offset) else s1.advancePC
          let eff_cut := forcedBranchEffects model s1 st_after inst taken
          ctTrace? eff_cut = some (tCutOf oracle cenv envPub loc p b) ∧
          AllocCtExec model oracle s0 (toGroundHeap h_fr) st_after.pc
            (vm1Of oracle cenv envPub loc p)
            (t1Of oracle cenv envPub loc p ++ tCutOf oracle cenv envPub loc p b)
            (dit1Of oracle cenv envPub loc p)
            (fun st h_own => st = st_after ∧ h_own = h1)
            (fun pc' _ ct' dit' sf h_post =>
              pc' = cenv.lr ∧
              ct' = (t1Of oracle cenv envPub loc p ++ tCutOf oracle cenv envPub loc p b) ++
                t2Of oracle cenv envPub loc p b ∧
              dit' = exitDitOf oracle cenv envPub loc p b ∧
              Specs.Dsl.CallingConventionPreserved s0 sf ∧
              abi.x18.Preserved s0 sf ∧
              (bOf p s = b →
                ∃ h_dsl : Specs.Dsl.Heap,
                  (toGroundHeap h_dsl).Sub h_post ∧
                  (enc.post loc p s (f p s) s0 sf).holds h_dsl))) :
    ComputesCTDeclass model EnvModel.linuxAlloc codeLoaded entry_pc f
      (fun p s => [.bit (bOf p s)]) enc abi entryInv := by
  let CutInv : EnvModel.linuxAlloc.Oracle → CallEnv → EnvModel.linuxAlloc.PubState → Layout →
      (p : Pub) → Sec p → Specs.Dsl.SepProp → State → State → Prop :=
    fun oracle cenv envPub loc p s R s0 s1 =>
      CtEntryOk model codeLoaded entry_pc entryInv cenv s0 ∧
      LinuxVmPub.ofState s0 = envPub ∧
      ∃ (h1 : GroundHeap) (h_fr : Specs.Dsl.Heap),
        R.holds h_fr ∧
        Mid oracle cenv envPub loc p s s0 s1 h1 ∧
        ∃ tr1, AllocVmFrameInv model s0 (toGroundHeap h_fr) cutPc
          (vm1Of oracle cenv envPub loc p)
          (t1Of oracle cenv envPub loc p)
          (dit1Of oracle cenv envPub loc p) s1 tr1 h1
  refine computesCTDeclass_of_single_branch (model := model) (envM := EnvModel.linuxAlloc)
    (abi := abi) (codeLoaded := codeLoaded) (entry_pc := entry_pc) (entryInv := entryInv)
    cutPc invert htotal CutInv ?_
  intro oracle horacle cenv envPub loc p hvloc
  change AllocOracle at oracle
  change oracle.Valid at horacle
  change LinuxVmPub at envPub
  refine ⟨t1Of oracle cenv envPub loc p, ht1_avoid oracle cenv envPub loc p, ?_, ?_⟩
  · intro s R s0 hentry hpub hsep
    change LinuxVmPub.ofState s0 = envPub at hpub
    rcases hsep with ⟨h_all, ⟨h_pre, h_fr, hd_dsl, rfl, hpre_dsl, hfr_dsl⟩, hm_all⟩
    have hd_pf : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
      (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd_dsl
    have hm_pf : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
      rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_all
    have ⟨hva0, hsig0, hfpcr0⟩ := wellFormedEntry_to_va_sig' (hEntryWf s0 hentry.2.2.2.1)
    have hinv0 : AllocVmFrameInv model s0 (toGroundHeap h_fr) entry_pc
        (AllocVmPub.ofLinuxVmPub envPub) [] cenv.dit s0 [] (toGroundHeap h_pre) :=
      { running := hentry.1.2.1
        pc_eq := hentry.1.1
        vm_eq := by rw [AllocVmPub.ofState_eq_ofLinuxVmPub, hpub]
        ct_eq := rfl
        dit_eq := congrArg CallEnv.dit hentry.2.1
        keepsFrozen := keepsFrozen_refl s0.mem
        userVa := hva0
        sigInv := hsig0
        fpcr_eq := hfpcr0
        pendingMovprfx_none := hentry.1.2.2.2
        tpidr_eq := rfl
        exclFails_eq := rfl
        fpsr_eq := rfl
        icache_synced := fun _ _ h => h
        disjoint_fr := hd_pf
        matches_mem := hm_pf }
    have hm := hPhase1 oracle horacle cenv envPub loc p hvloc s R s0 h_pre h_fr hentry hpub
      hpre_dsl hfr_dsl hd_pf hm_pf s0 [] (toGroundHeap h_pre) hinv0 ⟨rfl, rfl⟩
    refine hm.mono fun s1 tr1 ⟨pc', vm', ct', dit', h1', hinv', hpc', hvm', hct', hdit',
        hbr, hmid⟩ => ?_
    subst hpc'; subst hvm'; subst hct'; subst hdit'
    have hbr_state : ∃ inst actual offset,
        EnvModel.linuxAlloc.prog.fetchState s1 = some inst ∧
        condBranchInfo? s1 inst = some (actual, offset) ∧
        actual = (bOf p s != invert) := by
      rcases hbr with ⟨inst, actual, offset, hf, hcb, hact⟩
      have hsync1 : ∀ i, i < 4 → s1.icache (s1.pc + BitVec.ofNat 64 i) = .synced := fun i hi => by
        rw [hinv'.pc_eq]
        exact hinv'.icache_synced _ (by rw [isRxWord_perm_at (hcut_rx s0.mem hentry.2.2.2.2.1) i hi]; decide)
          (codeIcacheSynced_word_of_isRxWord hentry.2.2.2.2.2 hcut_rx i hi)
      exact ⟨inst, actual, offset,
        by rw [fetchState_eq_fetchMem_of_word_synced hsync1, hinv'.pc_eq]; exact hf,
        hcb, hact⟩
    exact ⟨⟨hentry, hpub, h1', h_fr, hfr_dsl, hmid, tr1, hinv'⟩,
      hinv'.running, hinv'.pc_eq, hbr_state, hinv'.ct_eq⟩
  · intro b hb
    refine ⟨tCutOf oracle cenv envPub loc p b, t2Of oracle cenv envPub loc p b,
      ⟨cenv.tpidrEl0, exitDitOf oracle cenv envPub loc p b, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
      ht2_avoid oracle cenv envPub loc p b, ?_⟩
    intro s R s0 s1 tr1 inst actual offset ⟨hentry, hpub, h1, h_fr, hfr_dsl, hmid, _, hinv1⟩
      hrun1 hpc1 hfetch1 hbr1 hact1 hct1
    have hfetch1_mem : Program.pureMem.fetchMem s1.mem cutPc = some inst :=
      hpc1 ▸ fetchMem_of_fetchState_some_alloc hfetch1
    have ⟨hct_cut, hex2⟩ := hPhase2 oracle horacle cenv envPub loc p hvloc b hb s R s0 s1 h1 h_fr
      inst actual offset hentry hpub hfr_dsl hmid hrun1 hpc1 hfetch1_mem hbr1 hact1
    refine ⟨hct_cut, ?_⟩
    let taken := b != invert
    let st_after := if taken then s1.setPC (cutPc + offset) else s1.advancePC
    let eff_cut := forcedBranchEffects model s1 st_after inst taken
    have hst_fields : st_after.status = s1.status ∧ st_after.mem = s1.mem ∧ st_after.os = s1.os ∧
        st_after.dit = s1.dit ∧ st_after.tpidrEl0 = s1.tpidrEl0 ∧ st_after.exclFails = s1.exclFails ∧
        st_after.icache = s1.icache ∧ st_after.fpcr = s1.fpcr ∧ st_after.fpsr = s1.fpsr ∧
        st_after.sve.pendingMovprfx = s1.sve.pendingMovprfx := by
      dsimp only [st_after]
      cases taken <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hinv_after : AllocVmFrameInv model s0 (toGroundHeap h_fr) st_after.pc
        (vm1Of oracle cenv envPub loc p)
        (t1Of oracle cenv envPub loc p ++ tCutOf oracle cenv envPub loc p b)
        (dit1Of oracle cenv envPub loc p)
        st_after (tr1 ++ eff_cut) h1 :=
      { running := hst_fields.1.trans hinv1.running
        pc_eq := rfl
        vm_eq := by
          have : AllocVmPub.ofState st_after = AllocVmPub.ofState s1 := by
            unfold AllocVmPub.ofState; rw [hst_fields.2.1, hst_fields.2.2.1]
          exact this.trans hinv1.vm_eq
        ct_eq := ctTrace?_append_some hct1 hct_cut
        dit_eq := hst_fields.2.2.2.1.trans hinv1.dit_eq
        keepsFrozen := hst_fields.2.1.symm ▸ hinv1.keepsFrozen
        userVa := hst_fields.2.1.symm ▸ hinv1.userVa
        sigInv := by
          simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, hst_fields.2.2.1]
            using hinv1.sigInv
        fpcr_eq := hst_fields.2.2.2.2.2.2.2.1.trans hinv1.fpcr_eq
        pendingMovprfx_none := hst_fields.2.2.2.2.2.2.2.2.2.trans hinv1.pendingMovprfx_none
        tpidr_eq := hst_fields.2.2.2.2.1.trans hinv1.tpidr_eq
        exclFails_eq := hst_fields.2.2.2.2.2.1.trans hinv1.exclFails_eq
        fpsr_eq := hst_fields.2.2.2.2.2.2.2.2.1.trans hinv1.fpsr_eq
        icache_synced := fun a hfr0 hs0 => by
          rw [hst_fields.2.2.2.2.2.2.1]; exact hinv1.icache_synced a hfr0 hs0
        disjoint_fr := hinv1.disjoint_fr
        matches_mem := hst_fields.2.1.symm ▸ hinv1.matches_mem }
    have hm2 := hex2 st_after (tr1 ++ eff_cut) h1 hinv_after ⟨rfl, rfl⟩
    refine hm2.mono fun sf tr' ⟨pc', _, ct', dit', h_post, hinv', hpc_lr, hct_eq, hdit_eq,
        hcc, hx18, hpost_real⟩ => ?_
    have hcenv := hentry.2.1
    have hdit0 : s0.dit = cenv.dit := congrArg CallEnv.dit hcenv
    have htp0 : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv
    have hex0 : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv
    have hfpcr0 : s0.fpcr = 0#32 := (hEntryWf s0 hentry.2.2.2.1).2.2.2
    have hfpcr_cenv : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv
    have hfpsr0 : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv
    have hlr0 : s0.readReg64 .lr = cenv.lr := congrArg CallEnv.lr hcenv
    have hsf_pc : sf.pc = s0.readReg64 .lr := by rw [hinv'.pc_eq, hpc_lr, hlr0]
    have hret : Returned s0 sf := ⟨hsf_pc, hcc.1, hinv'.running⟩
    have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
      cases abi.tpidr with
      | unconstrained => trivial
      | preserved => exact hinv'.tpidr_eq
    refine ⟨⟨Or.inl hret, fun hbeq => ?_⟩, hinv'.running, ?_, by rw [hinv'.ct_eq, hct_eq]⟩
    · obtain ⟨h_dsl, hsub_dsl, hdsl_post⟩ := hpost_real hbeq
      have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
        GroundHeap.sub_disjoint_left hsub_dsl hinv'.disjoint_fr
      have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
        GroundHeap.sub_union_matches_left hsub_dsl hinv'.disjoint_fr hinv'.matches_mem
      have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
        (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
      exact Or.inl ⟨hret, ⟨hcc, hx18, htpidr_dsl⟩,
        ⟨h_dsl.union h_fr,
          ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
          hm_dsl_fr⟩⟩
    · intro _
      refine ⟨leakageModel_exit_of_dit hdit0 (hinv'.dit_eq.trans hdit_eq)
        (hExitDit oracle cenv envPub loc p b), ?_⟩
      have hfpcr_sf : sf.fpcr = cenv.fpcr := (hinv'.fpcr_eq.trans hfpcr0.symm).trans hfpcr_cenv
      unfold ExitEnv.ofState
      rw [hinv'.tpidr_eq, htp0, hinv'.dit_eq, hdit_eq, hinv'.exclFails_eq, hex0, hfpcr_sf, hinv'.fpsr_eq, hfpsr0]

/-- Turnkey `Specs.Dsl.ElfLib.computesCtDeclass` wrapper combining fast unique `.symtab` lookup
    (`findUniqueSymAddr_of_fastCheckUniqueSym`) and fast `Perm.rx` segment check
    (`entryInRx_of_fastHasRxSegment`). -/
theorem elfLib_computesCtDeclass_of_fastCheck {Layout Pub : Type} {Sec Out : Pub → Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy}
    {target : List (BitVec 8)} {entry : BitVec 64} {segStart segLen : Nat}
    {f : (p : Pub) → Sec p → Out p}
    {leak : (p : Pub) → Sec p → List Declass}
    {enc : FnEncoding Layout Pub Sec Out}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : fastCheckUniqueSym lib.bytes target entry = true)
    (hrx : fastHasRxSegment lib.bytes segStart segLen = true)
    (halign : (entry &&& 3#64) = 0#64)
    (hlo : segStart ≤ entry.toNat)
    (hhi : entry.toNat + 4 ≤ segStart + segLen)
    (hct : ComputesCTDeclass model envM (ElfCodeLoaded img) entry f leak enc abi) :
    lib.computesCtDeclass model envM
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) f leak enc abi :=
  ⟨img, entry, hparse, findUniqueSymAddr_of_fastCheckUniqueSym hparse hsym,
    entryInRx_of_fastHasRxSegment hparse hrx halign hlo hhi, hct⟩

/-- Generalized `FnEncoding.TotalOnSecrets` automation supporting an arbitrary `entryInv`
    preserved by `patchRwBytesOnlyList` (e.g., `WellFormedEntry` extended with physical-RAM and
    free-page budgets for `EnvModel.linuxAlloc`). -/
theorem totalOnSecrets_of_patchRw_entryInv
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out}
    {entryInv : State → Prop}
    (hpub_vm : ∀ s₁ s₂ : State, LinuxVmPub.ofState s₁ = LinuxVmPub.ofState s₂ →
      envM.pubState s₁ = envM.pubState s₂)
    (hcode_patch : ∀ m patches, codeLoaded m → codeLoaded (patchRwBytesOnlyList m patches))
    (hinv_patch : ∀ (s : State) (regs' : RegFile) (vregs' : VRegFile)
        (patches : List (BitVec 64 × List (BitVec 8))),
      entryInv s →
      entryInv { s with regs := regs', vregs := vregs', mem := patchRwBytesOnlyList s.mem patches })
    (mkLayout : Pub → BitVec 64 × Layout)
    (hlayout_ok : ∀ p : Pub,
      ((mkLayout p).1 &&& 0b1111#64) = 0#64 ∧ enc.validLayout (mkLayout p).1 (mkLayout p).2 p)
    (baseMem : BitVec 64 → Layout → Pub → Memory)
    (baseOs : BitVec 64 → Layout → Pub → LinuxOsState)
    (baseTpidr : BitVec 64 → Layout → Pub → BitVec 64)
    (mkRegs : CallEnv → Layout → (p : Pub) → Sec p → RegFile)
    (mkVRegs : CallEnv → Layout → (p : Pub) → Sec p → VRegFile)
    (mkPatches : Layout → (p : Pub) → Sec p → List (BitVec 64 × List (BitVec 8)))
    (hbase_inv : ∀ sp loc p lr dit exclFails fpsr,
      (sp &&& 0b1111#64) = 0#64 → enc.validLayout sp loc p → model.entryDit dit →
      entryInv
        { regs := RegFile.empty.write 30#5 lr
          vregs := VRegFile.empty
          sp := sp
          pc := entry_pc
          tpidrEl0 := baseTpidr sp loc p
          dit := dit
          exclFails := exclFails
          fpcr := 0#32
          fpsr := fpsr
          cpu := { CpuProfile.baseline with dit := true }
          mem := baseMem sp loc p
          os := baseOs sp loc p } ∧
      codeLoaded (baseMem sp loc p))
    (hmkRegs_lr : ∀ cenv loc p s, (mkRegs cenv loc p s).read 30#5 = cenv.lr)
    (hbase_pre : ∀ sp loc p lr dit exclFails fpsr (s : Sec p),
      (sp &&& 0b1111#64) = 0#64 → enc.validLayout sp loc p → model.entryDit dit →
      let cenv : CallEnv :=
        { sp, lr, tpidrEl0 := baseTpidr sp loc p, dit, exclFails, fpcr := 0#32, fpsr,
          cpu := { CpuProfile.baseline with dit := true } }
      let s0 : State :=
        { regs := mkRegs cenv loc p s
          vregs := mkVRegs cenv loc p s
          sp := sp
          pc := entry_pc
          tpidrEl0 := baseTpidr sp loc p
          dit := dit
          exclFails := exclFails
          fpcr := 0#32
          fpsr := fpsr
          cpu := { CpuProfile.baseline with dit := true }
          mem := patchRwBytesOnlyList (baseMem sp loc p) (mkPatches loc p s)
          os := baseOs sp loc p }
      ∃ R : Specs.Dsl.SepProp, s0.mem ⊨ enc.pre loc p s s0 ∗ R)
    (hfiber : ∀ cenv loc p (s₁ : Sec p) (R₁ : Specs.Dsl.SepProp) (s0₁ : State) (s₂ : Sec p),
      enc.validLayout cenv.sp loc p →
      CtEntryOk model codeLoaded entry_pc entryInv cenv s0₁ →
      (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
      let s0₂ : State :=
        { s0₁ with
          regs := mkRegs cenv loc p s₂
          vregs := mkVRegs cenv loc p s₂
          mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
      ∃ R₂ : Specs.Dsl.SepProp, s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂)
    (hpubNe : Nonempty Pub := by infer_instance)
    (hsecNe : ∀ p : Pub, Nonempty (Sec p) := by intro _; infer_instance)
    (horacle : ∃ oracle : envM.Oracle, envM.Valid oracle := by exact EnvModelValidNonempty.exists_valid) :
    enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  refine ⟨hpubNe, hsecNe, horacle, fun p => ⟨(mkLayout p).1, (mkLayout p).2, hlayout_ok p⟩, ?_, ?_⟩
  · intro sp loc p hsp hvl
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    let sRef : State :=
      { sp := sp, pc := entry_pc, tpidrEl0 := baseTpidr sp loc p,
        cpu := cpu0, mem := baseMem sp loc p, os := baseOs sp loc p }
    refine ⟨baseTpidr sp loc p, 0#32, cpu0, envM.pubState sRef, fun lr dit exclFails fpsr hdit s => ?_⟩
    obtain ⟨hinv0, hcode0⟩ := hbase_inv sp loc p lr dit exclFails fpsr hsp hvl hdit
    let cenv : CallEnv := { sp, lr, tpidrEl0 := baseTpidr sp loc p, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 }
    let sBase : State :=
      { regs := RegFile.empty.write 30#5 lr, vregs := VRegFile.empty,
        sp := sp, pc := entry_pc, tpidrEl0 := baseTpidr sp loc p,
        dit := dit, exclFails := exclFails, fpcr := 0#32, fpsr := fpsr,
        cpu := cpu0, mem := baseMem sp loc p, os := baseOs sp loc p }
    let s0 : State :=
      { sBase with
        regs := mkRegs cenv loc p s, vregs := mkVRegs cenv loc p s,
        mem := patchRwBytesOnlyList sBase.mem (mkPatches loc p s) }
    obtain ⟨R, hsat⟩ := hbase_pre sp loc p lr dit exclFails fpsr s hsp hvl hdit
    have hvm : LinuxVmPub.ofState s0 = LinuxVmPub.ofState sRef := by
      have hp := patchRwBytesOnlyList_linuxVmPub sRef (mkPatches loc p s)
      simpa [LinuxVmPub.ofState, s0, sBase, sRef] using hp
    have hlr_eq : s0.readReg64 Reg.lr = lr := by
      simpa [CpuState.readReg64, s0, Reg.lr, cenv] using hmkRegs_lr cenv loc p s
    have hcenv_eq : CallEnv.ofState s0 = cenv := by
      simp [CallEnv.ofState, s0, sBase, cenv, CpuState.readReg64, hmkRegs_lr]
    have haapcs : Specs.Dsl.AapcsEntry s0 entry_pc :=
      ⟨rfl, rfl, by simp [CpuState.spAligned, s0, sBase, hsp], rfl⟩
    have hcpu0_entry : model.entryCpu s0.cpu := by
      cases model <;> simp [LeakageModel.entryCpu, s0, sBase, cpu0] <;> decide
    exact ⟨s0, R,
      ⟨haapcs, hcenv_eq, ⟨hdit, hcpu0_entry⟩,
        hinv_patch sBase (mkRegs cenv loc p s) (mkVRegs cenv loc p s) (mkPatches loc p s) hinv0,
        hcode_patch _ _ hcode0, fun _ _ => rfl⟩,
      hpub_vm s0 sRef hvm, hsat⟩
  · intro cenv envPub loc p s₁ R₁ s0₁ hvl hentry₁ hpub₁ hsat₁ s₂
    obtain ⟨haapcs₁, hcenv₁, hdit₁, hinv₁, hcode₁, hic₁⟩ := hentry₁
    let s0₂ : State :=
      { s0₁ with
        regs := mkRegs cenv loc p s₂, vregs := mkVRegs cenv loc p s₂,
        mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
    obtain ⟨R₂, hsat₂⟩ := hfiber cenv loc p s₁ R₁ s0₁ s₂ hvl
      ⟨haapcs₁, hcenv₁, hdit₁, hinv₁, hcode₁, hic₁⟩ hsat₁
    have hvm : LinuxVmPub.ofState s0₂ = LinuxVmPub.ofState s0₁ := by
      have hp := patchRwBytesOnlyList_linuxVmPub s0₁ (mkPatches loc p s₂)
      simpa [LinuxVmPub.ofState, s0₂] using hp
    have hcenv_eq : CallEnv.ofState s0₂ = cenv := by
      have hsp1 : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv₁
      have htp1 : s0₁.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv₁
      have hd1 : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv₁
      have hex1 : s0₁.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv₁
      have hfpcr1 : s0₁.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv₁
      have hfpsr1 : s0₁.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv₁
      have hcpu1 : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv₁
      simp [CallEnv.ofState, s0₂, CpuState.readReg64, hmkRegs_lr, hsp1, htp1, hd1, hex1,
        hfpcr1, hfpsr1, hcpu1]
    have haapcs2 : Specs.Dsl.AapcsEntry s0₂ entry_pc :=
      ⟨haapcs₁.1, haapcs₁.2.1, haapcs₁.2.2⟩
    have hinv2 : entryInv s0₂ :=
      hinv_patch s0₁ (mkRegs cenv loc p s₂) (mkVRegs cenv loc p s₂) (mkPatches loc p s₂) hinv₁
    have hcode2 : codeLoaded s0₂.mem := hcode_patch _ _ hcode₁
    exact ⟨s0₂, R₂, ⟨haapcs2, hcenv_eq, hdit₁, hinv2, hcode2, hic₁⟩,
      (hpub_vm s0₂ s0₁ hvm).trans hpub₁, hsat₂⟩

private theorem calleeSaved_to_dsl_ct_alloc {s0 sf : State}
    (h : AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf))
    (hfpcr : sf.fpcr = s0.fpcr) :
    Specs.Dsl.CallingConventionPreserved s0 sf := by
  refine ⟨h.sp_eq, h.x19_eq, h.x20_eq, h.x21_eq, h.x22_eq, h.x23_eq, h.x24_eq, h.x25_eq,
    h.x26_eq, h.x27_eq, h.x28_eq, h.x29_eq, ?_, hfpcr⟩
  dsimp only [Specs.Dsl.calleeSavedVRegs]
  refine Prod.ext h.d8_eq (Prod.ext h.d9_eq (Prod.ext h.d10_eq (Prod.ext h.d11_eq
    (Prod.ext h.d12_eq (Prod.ext h.d13_eq (Prod.ext h.d14_eq h.d15_eq))))))

private theorem stepReachesTrace_nonSvc_to_modelStepReaches_ofProgram
    (model : LeakageModel) (prog : Program) (fmovPcs : List (BitVec 64))
    {sInit : State} {pfx : List Effect} {done done' : State → List Effect → Prop}
    (hnoSvc : ∀ sf eff, done sf eff → noSvcEffects eff)
    (hnoStxr : ∀ sf eff, done sf eff → ∀ p, Effect.pc p ∈ eff →
      isRxWord sInit.mem p = true ∧
      ∀ inst, fetchMemStatic sInit.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff, done sf eff →
      ditValidAtFmov sInit.mem fmovPcs sInit.dit eff = true ∧
      ∀ p, Effect.pc p ∈ eff →
        isRxWord sInit.mem p = true ∧
        isBitwiseFmovStatic sInit.mem p = fmovPcs.contains p)
    (hreach : StepReachesTrace Program.pureMem done sInit [])
    (hdone : ∀ sf eff, done sf eff →
      AllocVmPub.ofState sf = AllocVmPub.ofState sInit →
      KeepsFrozen sInit.mem sf.mem →
      sf.os = sInit.os →
      sf.exclFails = sInit.exclFails →
      sf.fpsr = sInit.fpsr →
      (∀ a, sInit.icache a = .synced → sf.icache a = .synced) →
      done' sf (pfx ++ projectTrace model fmovPcs eff)) :
    ModelStepReaches model (EnvModel.ofProgram prog) () done' sInit pfx := by
  have hinv := AllocCtExec.stepReachesTrace_nonSvc_inv hnoSvc hreach
  have hm := stepReachesTrace_pureMem_to_modelStepReaches_ofProgram model prog fmovPcs
    (hnoSvc := fun sf eff h => hnoSvc sf eff h.1)
    (hnoStxr := fun sf eff h => hnoStxr sf eff h.1)
    (hfmov := fun ditPol hmod sf eff h => hfmov ditPol hmod sf eff h.1)
    hinv
    (done' := fun sf tr2 => done' sf (pfx ++ tr2))
    (fun sf eff ⟨hd, hvm, hkf, hos, hic_sf⟩ hex hfpsr => hdone sf eff hd hvm hkf hos hex hfpsr hic_sf)
  have hp := hm.prepend_ofProgram (pfx := pfx)
  simpa using hp.mono fun sf trOut ⟨tr2, htr, hd⟩ => by simpa [htr] using hd

private theorem isRxWord_of_keepsFrozen_alloc {m0 m : Memory} {p : BitVec 64}
    (hkf : KeepsFrozen m0 m) (hrx : isRxWord m0 p = true) :
    isRxWord m p = true := by
  have haux : ∀ (addr : BitVec 64) (n : Nat),
      m0.allPerm (· == some Perm.rx) addr n = true →
      m.allPerm (· == some Perm.rx) addr n = true := by
    intro addr n; induction n generalizing addr with
    | zero => intro _; rfl
    | succ k ih =>
      simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨h1, h2⟩
      have hfr : (m0.perm addr).frozen = true := by rw [h1]; decide
      have hc := hkf addr hfr
      have hp : m.perm addr = m0.perm addr := by simp only [Mem.perm, hc]
      exact ⟨hp.trans h1, ih _ h2⟩
  exact haux p 4 hrx

private theorem ditValidAtFmov_congr_keepsFrozen_alloc {m0 m : Memory}
    {fmovPcs : List (BitVec 64)} {d0 : Bool} {eff : List Effect}
    (hkf : KeepsFrozen m0 m)
    (hrx : ∀ p, Effect.pc p ∈ eff → isRxWord m0 p = true)
    (hdv : ditValidAtFmov m0 fmovPcs d0 eff = true) :
    ditValidAtFmov m fmovPcs d0 eff = true := by
  induction eff generalizing d0 with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | pc p =>
      simp only [ditValidAtFmov] at hdv ⊢
      have hrxp : isRxWord m0 p = true := hrx p (List.mem_cons_self ..)
      have hfeq : fetchMemStatic m p = fetchMemStatic m0 p := by
        unfold fetchMemStatic
        exact fetchMem_eq_of_keepsFrozen_rx hkf hrxp
      rw [hfeq]
      by_cases hc : (fmovPcs.contains p && !d0) = true
      · simp only [hc, ↓reduceIte] at hdv; cases hdv
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdv ⊢
        split at hdv
        · exact ih (fun q hq => hrx q (List.mem_cons_of_mem _ hq)) hdv
        · cases hdv
        · exact ih (fun q hq => hrx q (List.mem_cons_of_mem _ hq)) hdv
    | _ =>
      exact ih (fun q hq => hrx q (List.mem_cons_of_mem _ hq)) hdv

/-- Lift a single `ReachesEff` derivation (with `ctUnboundedCtx`) directly into a traced
    `ModelStepReaches model (EnvModel.ofProgram prog) ()` segment, automatically framing `tpidrOwn`
    and propagating `UserVaMappedMem`, `SigStateInvState`, `KeepsFrozen`, and `exclFails`. -/
private theorem reachesEff_to_modelStepReaches_ofProgram
    (model : LeakageModel) (prog : Program) (fmovPcs : List (BitVec 64))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {s0 s : State} {h_own h_fr : GroundHeap} {pfx ct_pfx : List Effect}
    {dqDit : Dfrac} {ct_raw : List Effect} {ditPost : Bool}
    {P_pre : AtomSep.SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → AtomSep.SepProp}
    (hdq : dqDit = .full ∨ dqDit = .discarded)
    (hrun : s.status = .Running)
    (hva : UserVaMappedMem s.mem)
    (hsig : SigStateInvState s)
    (hfpcr : s.fpcr = 0#32)
    (hmov : s.sve.pendingMovprfx = none)
    (hkf0 : KeepsFrozen s0.mem s.mem)
    (hicache : ∀ a, frozenDom a = true → s.mem.perm a = some Perm.rx → s.icache a = .synced)
    (hct_pfx : ctTrace? pfx = some ct_pfx)
    (hd : h_own.Disjoint h_fr)
    (hm : (h_own.union h_fr).Matches s.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s.mem frozenDom ⊢ |==> ctx)
    (hpre_ex : GroundHoldsExactBupd h_own P_pre)
    (hnoSvc : noSvcEffects ct_raw)
    (hnoStxr : ∀ p, Effect.pc p ∈ ct_raw →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol →
      ditValidAtFmov s0.mem fmovPcs s.dit ct_raw = true ∧
      ∀ p, Effect.pc p ∈ ct_raw →
        isRxWord s0.mem p = true ∧
        isBitwiseFmovStatic s0.mem p = fmovPcs.contains p)
    (hns_post : ∀ pc' rb', SepNoStop (R_post pc' rb'))
    (hreach :
      ReachesEff (fun _ _ => False) s.pc
        (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s.dit))
        (fun pc' => ∃ₛ rb',
          ⌜P_reg pc' rb'⌝ ∗
          regsOwn rb' ∗ R_post pc' rb' ∗
          (ctUnboundedCtx ∗ ctTraceOwn ct_raw ∗ ditOwn dqDit ditPost))) :
    ModelStepReaches model (EnvModel.ofProgram prog) ()
      (fun sf tr' =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.pc (MachineRegs.ofState sf) ∧
          sf.dit = ditPost ∧
          sf.tpidrEl0 = s.tpidrEl0 ∧
          sf.exclFails = s.exclFails ∧
          sf.fpsr = s.fpsr ∧
          KeepsFrozen s0.mem sf.mem ∧
          UserVaMappedMem sf.mem ∧
          SigStateInvState sf ∧
          sf.fpcr = 0#32 ∧
          sf.sve.pendingMovprfx = none ∧
          (∀ a, s.icache a = .synced → sf.icache a = .synced) ∧
          h_post.Disjoint h_fr ∧
          (h_post.union h_fr).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) ∧
          ctTrace? tr' = some (ct_pfx ++ projectTrace model fmovPcs ct_raw))
      s pfx := by
  have hm_own : h_own.Matches s.mem := GroundHeap.matches_union_left hd hm
  have hpre_eff :
      AtomSep.Entails
        ((ctx ∗ regsOwn (MachineRegs.ofState s) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s.dit ∗ memCreditsUnbounded)) ∗ P_pre)
        (|==> (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s.dit))) := by
    have hent := enter_ctUnboundedCtx_dit s.dit dqDit hdq
    have hperm1 :
        AtomSep.Entails
          ((ctx ∗ regsOwn (MachineRegs.ofState s) ∗
            (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
              ditOwn .full s.dit ∗ memCreditsUnbounded)) ∗ P_pre)
          ((ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre) ∗
            (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
              ditOwn .full s.dit ∗ memCreditsUnbounded)) := by sep_perm
    refine Entails.trans hperm1 ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) hent) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    refine bupd_mono ?_
    sep_perm
  have hreach_eff :
      ReachesEff (fun _ _ => False) s.pc
        ((ctx ∗ regsOwn (MachineRegs.ofState s) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s.dit ∗ memCreditsUnbounded)) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜P_reg pc' rb'⌝ ∗
          regsOwn rb' ∗ R_post pc' rb' ∗
          (ctTraceOwn ct_raw ∗ ditOwn dqDit ditPost)) := by
    refine ReachesEff.bupd_left hpre_eff ?_
    refine ReachesEff.conseq (Entails.refl _) hreach (fun pc' => ?_)
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_elim_right _ _)))
  obtain ⟨P_pre', hpre_at, hreach_tp⟩ :=
    tpidr_preserved_via_frame hva hsig hm_own hpre_ex hreach_eff hfpcr hmov
  have hreach_norm :
      ReachesEff (fun _ _ => False) s.pc
        (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ P_pre' ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗
          (R_post pc' rb' ∗ tpidrOwn .full s.tpidrEl0) ∗
          (ctTraceOwn ct_raw ∗ ditOwn dqDit ditPost)) := by
    refine ReachesEff.conseq (by sep_perm) hreach_tp fun pc' => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    sep_perm
  have hfrozen_s : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false := by
    intro a ha
    have ⟨hp0, hnlf0⟩ := hfrozen a ha
    have hfr0 : (s0.mem.perm a).frozen = true := by rcases hp0 with h | h <;> rw [h] <;> decide
    have hc := hkf0 a hfr0
    have hp : s.mem.perm a = s0.mem.perm a := by simp only [Mem.perm, hc]
    have hl : s.mem.isLazyFree a = s0.mem.isLazyFree a := by simp only [AsmCore.Mem.isLazyFree, hc]
    rw [hp, hl]; exact ⟨hp0, hnlf0⟩
  haveI : ∀ pc' rb', SepNoStop (R_post pc' rb') := fun pc' rb' => hns_post pc' rb'
  have hstep := ReachesEff.ground_adequacy_stepReachesTrace
    (R_post := fun pc' rb' => R_post pc' rb' ∗ tpidrOwn .full s.tpidrEl0)
    (hns := fun _ _ => inferInstance)
    hrun rfl hva hsig hd hm hfrozen_s hctx hpre_at hreach_norm hicache
  refine stepReachesTrace_nonSvc_to_modelStepReaches_ofProgram model prog fmovPcs
    (sInit := s) (pfx := pfx)
    (hnoSvc := fun sf eff ⟨_, _, _, _, _, _, hct_eff, _⟩ =>
      noSvcEffects_of_ctTrace?_some hct_eff hnoSvc)
    (hnoStxr := fun sf eff ⟨_, _, _, _, _, _, hct_eff, _⟩ p hp => by
      have ⟨hrx0, hns0⟩ := hnoStxr p ((ctTrace?_mem_pc_iff hct_eff p).mp hp)
      refine ⟨isRxWord_of_keepsFrozen_alloc hkf0 hrx0, fun inst hfi => ?_⟩
      have hfeq : fetchMemStatic s.mem p = fetchMemStatic s0.mem p :=
        fetchMem_eq_of_keepsFrozen_rx hkf0 hrx0
      exact hns0 inst (hfeq.symm.trans hfi))
    (hfmov := fun ditPol hmod sf eff ⟨_, _, _, _, _, _, hct_eff, _⟩ => by
      have ⟨hdv0, hbw0⟩ := hfmov ditPol hmod
      have hdv1 := ditValidAtFmov_of_ctTrace?_some s0.mem fmovPcs s.dit hct_eff hdv0
      have hrx_eff : ∀ p, Effect.pc p ∈ eff → isRxWord s0.mem p = true :=
        fun p hp => (hnoStxr p ((ctTrace?_mem_pc_iff hct_eff p).mp hp)).1
      refine ⟨ditValidAtFmov_congr_keepsFrozen_alloc hkf0 hrx_eff hdv1, fun p hp => ?_⟩
      have ⟨hrx0, hbw_p⟩ := hbw0 p ((ctTrace?_mem_pc_iff hct_eff p).mp hp)
      refine ⟨isRxWord_of_keepsFrozen_alloc hkf0 hrx0, ?_⟩
      have hfeq : fetchMemStatic s.mem p = fetchMemStatic s0.mem p :=
        fetchMem_eq_of_keepsFrozen_rx hkf0 hrx0
      simpa [isBitwiseFmovStatic, hfeq] using hbw_p)
    hstep
    (fun sf eff ⟨h_post, hsf_run, hPreg, hd_post, hm_post, hRPost_tp, hct_eff, hdit_sf⟩
      hvm_sf hkf_sf hos_sf hex_sf hfpsr_sf hic_sf => ?_)
  have htp_sf : sf.tpidrEl0 = s.tpidrEl0 :=
    GroundHoldsAt.tpidrOwn_sound (GroundHoldsAt.entails (sepConj_elim_right _ _) hRPost_tp)
  have hRPost_sf : GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) :=
    GroundHoldsAt.entails (sepConj_elim_left _ _) hRPost_tp
  have hct_proj : ctTrace? (projectTrace model fmovPcs eff) =
      some (projectTrace model fmovPcs ct_raw) :=
    ctTrace?_projectTrace model fmovPcs hct_eff
  have hct_full : ctTrace? (pfx ++ projectTrace model fmovPcs eff) =
      some (ct_pfx ++ projectTrace model fmovPcs ct_raw) :=
    ctTrace?_append_some hct_pfx hct_proj
  have hva_sf : UserVaMappedMem sf.mem := fun a hm => by
    have hp : sf.mem.perm a = s.mem.perm a := congrFun (congrArg AllocVmPub.perm hvm_sf) a
    rw [hp] at hm; exact hva a hm
  have hsig_sf : SigStateInvState sf := by
    simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, hos_sf] using hsig
  exact ⟨h_post, hsf_run, hPreg, hdit_sf, htp_sf, hex_sf, hfpsr_sf, keepsFrozen_trans hkf0 hkf_sf,
    hva_sf, hsig_sf, GroundHoldsAt.fpcr_eq hRPost_tp, GroundHoldsAt.pendingMovprfx_eq hRPost_tp,
    hic_sf, hd_post, hm_post, hRPost_sf, hct_full⟩

/-- Single-branch `ComputesCTDeclass` adequacy bridge under any fixed-program environment
    `EnvModel.ofProgram prog` (including `EnvModel.noSyscalls := EnvModel.ofProgram Program.noSyscalls`),
    composing two `ReachesEff` derivations across a single `.branch invert` cut at `cutPc` and
    framing any caller heap `R` and `TPIDR_EL0` automatically across both phases. -/
theorem computesCTDeclass_ofProgram_of_single_branch_reachesEff
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (prog : Program) (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (bOf : (p : Pub) → Sec p → Bool)
    (enc : FnEncoding Layout Pub Sec Out)
    (cutPc : BitVec 64) (invert : Bool)
    (fmovPcs : List (BitVec 64) := [])
    (abi : AbiPolicy := .sysvPreserveTpidr)
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (hEntryWf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hcut_rx : ∀ m, codeLoaded m → isRxWord m cutPc = true)
    (hctx : ∀ m0 m, codeLoaded m0 → KeepsFrozen m0 m → memPool m frozenDom ⊢ |==> ctx)
    (htotal : enc.TotalOnSecrets model (EnvModel.ofProgram prog) codeLoaded entry_pc entryInv)
    (t1Of : CallEnv → Layout → Pub → List Effect)
    (dit1Of : CallEnv → Layout → Pub → Bool)
    (tCutOf : CallEnv → Layout → Pub → Bool → List Effect)
    (t2Of : CallEnv → Layout → Pub → Bool → List Effect)
    (exitDitOf : CallEnv → Layout → Pub → Bool → Bool)
    (hExitDit : ∀ cenv loc p b, modelExitDit model cenv.dit (exitDitOf cenv loc p b))
    (Mid : CallEnv → Layout → (p : Pub) → Sec p → State → State → GroundHeap → Prop)
    (ht1_avoid : ∀ cenv loc p, traceAvoidsSites [(cutPc, .branch invert)] (t1Of cenv loc p))
    (ht2_avoid : ∀ cenv loc p b, traceAvoidsSites [(cutPc, .branch invert)] (t2Of cenv loc p b))
    (hPhase1 :
      ∀ (cenv : CallEnv) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          (enc.pre loc p s s0).holds h_pre →
          h_pre.Matches s0.mem →
          ∃ (dqDit : Dfrac) (ct1_raw : List Effect)
            (P_pre : AtomSep.SepProp)
            (P_reg1 : BitVec 64 → MachineRegs → Prop)
            (R_mid : BitVec 64 → MachineRegs → AtomSep.SepProp),
            (dqDit = .full ∨ dqDit = .discarded) ∧
            projectTrace model fmovPcs ct1_raw = t1Of cenv loc p ∧
            noSvcEffects ct1_raw ∧
            (∀ pc0, Effect.pc pc0 ∈ ct1_raw →
              isRxWord s0.mem pc0 = true ∧
              ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
                isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
            (∀ ditPol, model = .armFeatDitPlusFmov ditPol →
              ditValidAtFmov s0.mem fmovPcs s0.dit ct1_raw = true ∧
              ∀ pc0, Effect.pc pc0 ∈ ct1_raw →
                isRxWord s0.mem pc0 = true ∧
                isBitwiseFmovStatic s0.mem pc0 = fmovPcs.contains pc0) ∧
            (∀ pc' rb', SepNoStop (R_mid pc' rb')) ∧
            GroundHoldsExactBupd (toGroundHeap h_pre) P_pre ∧
            ReachesEff (fun _ _ => False) entry_pc
              (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
                (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit))
              (fun pc' => ∃ₛ rb',
                ⌜pc' = cutPc ∧ P_reg1 pc' rb'⌝ ∗
                regsOwn rb' ∗ R_mid pc' rb' ∗
                (ctUnboundedCtx ∗ ctTraceOwn ct1_raw ∗ ditOwn dqDit (dit1Of cenv loc p))) ∧
            (∀ (s1 : State) (h1 : GroundHeap),
              s1.status = .Running →
              s1.pc = cutPc →
              s1.dit = dit1Of cenv loc p →
              P_reg1 cutPc (MachineRegs.ofState s1) →
              KeepsFrozen s0.mem s1.mem →
              s1.sve.pendingMovprfx = none →
              GroundHoldsAt s1 h1 (R_mid cutPc (MachineRegs.ofState s1)) →
              (∃ inst actual offset,
                prog.fetchMem s1.mem cutPc = some inst ∧
                condBranchInfo? s1 inst = some (actual, offset) ∧
                actual = (bOf p s != invert)) ∧
              Mid cenv loc p s s0 s1 h1))
    (hPhase2 :
      ∀ (cenv : CallEnv) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∀ (b : Bool), (∃ s : Sec p, bOf p s = b) →
        ∀ (s : Sec p) (s0 s1 : State) (h1 : GroundHeap)
          (inst : Instr) (actual : Bool) (offset : BitVec 64),
          CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
          Mid cenv loc p s s0 s1 h1 →
          s1.status = .Running →
          s1.pc = cutPc →
          s1.dit = dit1Of cenv loc p →
          KeepsFrozen s0.mem s1.mem →
          prog.fetchMem s1.mem cutPc = some inst →
          condBranchInfo? s1 inst = some (actual, offset) →
          actual = (bOf p s != invert) →
          let taken := b != invert
          let st_after := if taken then s1.setPC (cutPc + offset) else s1.advancePC
          let eff_cut := forcedBranchEffects model s1 st_after inst taken
          ctTrace? eff_cut = some (tCutOf cenv loc p b) ∧
          ∃ (dqDit : Dfrac) (ct2_raw : List Effect)
            (h1_use : GroundHeap)
            (P_mid : AtomSep.SepProp)
            (R_post : BitVec 64 → MachineRegs → AtomSep.SepProp),
            (dqDit = .full ∨ dqDit = .discarded) ∧
            projectTrace model fmovPcs ct2_raw = t2Of cenv loc p b ∧
            noSvcEffects ct2_raw ∧
            (∀ pc0, Effect.pc pc0 ∈ ct2_raw →
              isRxWord s0.mem pc0 = true ∧
              ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
                isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
            (∀ ditPol, model = .armFeatDitPlusFmov ditPol →
              ditValidAtFmov s0.mem fmovPcs (dit1Of cenv loc p) ct2_raw = true ∧
              ∀ pc0, Effect.pc pc0 ∈ ct2_raw →
                isRxWord s0.mem pc0 = true ∧
                isBitwiseFmovStatic s0.mem pc0 = fmovPcs.contains pc0) ∧
            (∀ pc' rb', SepNoStop (R_post pc' rb')) ∧
            h1_use.Sub h1 ∧
            GroundHoldsExactBupd h1_use P_mid ∧
            ReachesEff (fun _ _ => False) st_after.pc
              (ctx ∗ regsOwn (MachineRegs.ofState st_after) ∗ P_mid ∗
                (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit (dit1Of cenv loc p)))
              (fun pc' => ∃ₛ rb',
                ⌜pc' = s0.readReg64 Reg.lr ∧
                  AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
                  (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
                regsOwn rb' ∗ R_post pc' rb' ∗
                (ctUnboundedCtx ∗ ctTraceOwn ct2_raw ∗ ditOwn dqDit (exitDitOf cenv loc p b))) ∧
            (∀ (sf : State) (h_post : GroundHeap),
              bOf p s = b →
              sf.pc = s0.readReg64 Reg.lr →
              sf.status = .Running →
              sf.dit = exitDitOf cenv loc p b →
              sf.exclFails = s0.exclFails →
              Specs.Dsl.CallingConventionPreserved s0 sf →
              abi.x18.Preserved s0 sf →
              GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
              ∃ h_dsl : Specs.Dsl.Heap,
                (toGroundHeap h_dsl).Sub h_post ∧
                (enc.post loc p s (f p s) s0 sf).holds h_dsl)) :
    ComputesCTDeclass model (EnvModel.ofProgram prog) codeLoaded entry_pc f
      (fun p s => [.bit (bOf p s)]) enc abi entryInv := by
  let CutInv : Unit → CallEnv → Unit → Layout → (p : Pub) →
      Sec p → Specs.Dsl.SepProp → State → State → Prop :=
    fun _ cenv _ loc p s R s0 s1 =>
      CtEntryOk model codeLoaded entry_pc entryInv cenv s0 ∧
      s1.dit = dit1Of cenv loc p ∧
      s1.tpidrEl0 = s0.tpidrEl0 ∧
      s1.exclFails = s0.exclFails ∧
      s1.fpsr = s0.fpsr ∧
      KeepsFrozen s0.mem s1.mem ∧
      UserVaMappedMem s1.mem ∧
      SigStateInvState s1 ∧
      s1.fpcr = 0#32 ∧
      s1.sve.pendingMovprfx = none ∧
      (∀ a, s0.icache a = .synced → s1.icache a = .synced) ∧
      ∃ (h1 : GroundHeap) (h_fr : Specs.Dsl.Heap),
        R.holds h_fr ∧
        h1.Disjoint (toGroundHeap h_fr) ∧
        (h1.union (toGroundHeap h_fr)).Matches s1.mem ∧
        Mid cenv loc p s s0 s1 h1
  refine computesCTDeclass_of_single_branch cutPc invert htotal CutInv ?_
  intro () _ cenv () loc p hvloc
  refine ⟨t1Of cenv loc p, ht1_avoid cenv loc p, ?_, ?_⟩
  · -- Phase 1
    intro s R s0 hentry _ hsep
    rcases hsep with ⟨_, ⟨h_pre, h_fr, hd_dsl, rfl, hpre_dsl, hfr_dsl⟩, hm_all⟩
    have hd_pf : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
      (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd_dsl
    have hm_pf : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
      rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_all
    have hm_pre : h_pre.Matches s0.mem :=
      (toGroundHeap_matches_iff h_pre _).mp (GroundHeap.matches_union_left hd_pf hm_pf)
    have ⟨hva0, hsig0, hfpcr0⟩ := wellFormedEntry_to_va_sig' (hEntryWf s0 hentry.2.2.2.1)
    obtain ⟨dq1, ct1_raw, P_pre, P_reg1, R_mid, hdq1, hproj1, hnoSvc1, hnoStxr1, hfmov1,
      hns1, hpre_ex, hreach1, hmid_extract⟩ :=
      hPhase1 cenv loc p hvloc s s0 h_pre hentry hpre_dsl hm_pre
    have hreach1' :
        ReachesEff (fun _ _ => False) s0.pc
          (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
            (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dq1 s0.dit))
          (fun pc' => ∃ₛ rb',
            ⌜pc' = cutPc ∧ P_reg1 pc' rb'⌝ ∗
            regsOwn rb' ∗ R_mid pc' rb' ∗
            (ctUnboundedCtx ∗ ctTraceOwn ct1_raw ∗ ditOwn dq1 (dit1Of cenv loc p))) := by
      rwa [hentry.1.1]
    have hm1 := reachesEff_to_modelStepReaches_ofProgram model prog fmovPcs (s0 := s0) (s := s0)
      (h_own := toGroundHeap h_pre) (h_fr := toGroundHeap h_fr) (pfx := []) (ct_pfx := [])
      hdq1 hentry.1.2.1 hva0 hsig0 hfpcr0 hentry.1.2.2.2 (keepsFrozen_refl s0.mem)
      (fun a hdom _ => codeIcacheSynced_of_frozenDom hfrozen hentry.2.2.2.2.2 a hdom)
      rfl hd_pf hm_pf
      (hfrozen s0.mem hentry.2.2.2.2.1) (hctx s0.mem s0.mem hentry.2.2.2.2.1 (keepsFrozen_refl s0.mem))
      hpre_ex hnoSvc1 hnoStxr1 hfmov1 hns1 hreach1'
    refine hm1.mono fun s1 tr1 ⟨h1, hs1_run, ⟨hs1_pc, hreg1⟩, hdit1, htp1, hex1, hfpsr1, hkf1,
        hva1, hsig1, hfpcr1, hmov1, hic1, hd1, hm1_m, hRmid1, hct1⟩ => ?_
    have hRmid1' : GroundHoldsAt s1 h1 (R_mid cutPc (MachineRegs.ofState s1)) := by
      rwa [← hs1_pc]
    obtain ⟨hbr1, hmid1⟩ := hmid_extract s1 h1 hs1_run hs1_pc hdit1 (hs1_pc ▸ hreg1) hkf1 hmov1 hRmid1'
    have hbr1_state : ∃ inst actual offset,
        (EnvModel.ofProgram prog).prog.fetchState s1 = some inst ∧
        condBranchInfo? s1 inst = some (actual, offset) ∧
        actual = (bOf p s != invert) := by
      rcases hbr1 with ⟨inst, actual, offset, hf, hcb, hact⟩
      have hsync1 : ∀ i, i < 4 → s1.icache (s1.pc + BitVec.ofNat 64 i) = .synced := fun i hi => by
        rw [hs1_pc]
        exact hic1 _ (codeIcacheSynced_word_of_isRxWord hentry.2.2.2.2.2 hcut_rx i hi)
      exact ⟨inst, actual, offset,
        by rw [fetchState_eq_fetchMem_of_word_synced hsync1, hs1_pc]; exact hf,
        hcb, hact⟩
    refine ⟨⟨hentry, hdit1, htp1, hex1, hfpsr1, hkf1, hva1, hsig1, hfpcr1, hmov1, hic1, h1, h_fr, hfr_dsl, hd1, hm1_m, hmid1⟩,
      hs1_run, hs1_pc, hbr1_state, ?_⟩
    simpa [hproj1] using hct1
  · -- Phase 2
    intro b hb
    refine ⟨tCutOf cenv loc p b, t2Of cenv loc p b,
      ⟨cenv.tpidrEl0, exitDitOf cenv loc p b, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
      ht2_avoid cenv loc p b, ?_⟩
    intro s R s0 s1 tr1 inst actual offset hCut hs1_run hs1_pc hfetch1 hbr1 hact1 hct1
    obtain ⟨hentry, hdit1, htp1, hex1, hfpsr1, hkf1, hva1, hsig1, hfpcr1, hmov1, hic1, h1, h_fr, hfr_dsl, hd1, hm1_m, hmid1⟩ := hCut
    have hfetch1_mem : prog.fetchMem s1.mem cutPc = some inst :=
      hs1_pc ▸ fetchMem_of_fetchState_some_alloc hfetch1
    obtain ⟨hct_cut, dq2, ct2_raw, h1_use, P_mid, R_post, hdq2, hproj2, hnoSvc2, hnoStxr2, hfmov2,
      hns2, hsub1, hmid_ex, hreach2, hpost_extract⟩ :=
      hPhase2 cenv loc p hvloc b hb s s0 s1 h1 inst actual offset hentry hmid1 hs1_run hs1_pc
        hdit1 hkf1 hfetch1_mem hbr1 hact1
    refine ⟨hct_cut, ?_⟩
    let taken := b != invert
    let st_after := if taken then s1.setPC (cutPc + offset) else s1.advancePC
    let eff_cut := forcedBranchEffects model s1 st_after inst taken
    have hst_fields : st_after.status = s1.status ∧ st_after.mem = s1.mem ∧ st_after.os = s1.os ∧
        st_after.dit = s1.dit ∧ st_after.tpidrEl0 = s1.tpidrEl0 ∧ st_after.exclFails = s1.exclFails ∧
        st_after.icache = s1.icache ∧ st_after.fpcr = s1.fpcr ∧ st_after.fpsr = s1.fpsr ∧
        st_after.sve.pendingMovprfx = s1.sve.pendingMovprfx := by
      dsimp only [st_after]; cases taken <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hdit_after : st_after.dit = dit1Of cenv loc p := hst_fields.2.2.2.1.trans hdit1
    have hct_pfx2 : ctTrace? (tr1 ++ eff_cut) = some (t1Of cenv loc p ++ tCutOf cenv loc p b) :=
      ctTrace?_append_some hct1 hct_cut
    have hreach2' :
        ReachesEff (fun _ _ => False) st_after.pc
          (ctx ∗ regsOwn (MachineRegs.ofState st_after) ∗ P_mid ∗
            (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dq2 st_after.dit))
          (fun pc' => ∃ₛ rb',
            ⌜pc' = s0.readReg64 Reg.lr ∧
              AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
              (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
            regsOwn rb' ∗ R_post pc' rb' ∗
            (ctUnboundedCtx ∗ ctTraceOwn ct2_raw ∗ ditOwn dq2 (exitDitOf cenv loc p b))) := by
      rwa [hdit_after]
    have hkf_after : KeepsFrozen s0.mem st_after.mem := hst_fields.2.1.symm ▸ hkf1
    have hva_after : UserVaMappedMem st_after.mem := hst_fields.2.1.symm ▸ hva1
    have hsig_after : SigStateInvState st_after := by
      simpa only [SigStateInvState, CpuState.sigPending, CpuState.sigMask, hst_fields.2.2.1] using hsig1
    have hfpcr_after : st_after.fpcr = 0#32 := hst_fields.2.2.2.2.2.2.2.1.trans hfpcr1
    have hmov_after : st_after.sve.pendingMovprfx = none := hst_fields.2.2.2.2.2.2.2.2.2.trans hmov1
    have hd1_use : h1_use.Disjoint (toGroundHeap h_fr) :=
      GroundHeap.sub_disjoint_left hsub1 hd1
    have hm_after : (h1_use.union (toGroundHeap h_fr)).Matches st_after.mem :=
      hst_fields.2.1.symm ▸ GroundHeap.sub_union_matches_left hsub1 hd1 hm1_m
    have hfmov2' : ∀ ditPol, model = .armFeatDitPlusFmov ditPol →
        ditValidAtFmov s0.mem fmovPcs st_after.dit ct2_raw = true ∧
        ∀ pc0, Effect.pc pc0 ∈ ct2_raw →
          isRxWord s0.mem pc0 = true ∧
          isBitwiseFmovStatic s0.mem pc0 = fmovPcs.contains pc0 := by
      intro ditPol hmod; rw [hdit_after]; exact hfmov2 ditPol hmod
    have hm2 := reachesEff_to_modelStepReaches_ofProgram model prog fmovPcs (s0 := s0) (s := st_after)
      (h_own := h1_use) (h_fr := toGroundHeap h_fr) (pfx := tr1 ++ eff_cut)
      (ct_pfx := t1Of cenv loc p ++ tCutOf cenv loc p b)
      hdq2 (hst_fields.1.trans hs1_run) hva_after hsig_after hfpcr_after hmov_after hkf_after
      (fun a hdom _ => by
        rw [hst_fields.2.2.2.2.2.2.1]
        exact hic1 a (codeIcacheSynced_of_frozenDom hfrozen hentry.2.2.2.2.2 a hdom))
      hct_pfx2 hd1_use hm_after
      (hfrozen s0.mem hentry.2.2.2.2.1) (hctx s0.mem st_after.mem hentry.2.2.2.2.1 hkf_after)
      hmid_ex hnoSvc2 hnoStxr2 hfmov2' hns2 hreach2'
    refine hm2.mono fun sf tr' ⟨h_post, hsf_run, ⟨hsf_pc, hcs, hx18_raw⟩, hdit_sf, htp_sf,
        hex_sf, hfpsr_sf, _, _, _, hfpcr_sf, _, _, hd_post, hm_post, hRpost_sf, hct_sf⟩ => ?_
    have hfpcr0 : s0.fpcr = 0#32 := (hEntryWf s0 hentry.2.2.2.1).2.2.2
    have hfpcr_eq : sf.fpcr = s0.fpcr := hfpcr_sf.trans hfpcr0.symm
    have hcs_dsl : Specs.Dsl.CallingConventionPreserved s0 sf := calleeSaved_to_dsl_ct_alloc hcs hfpcr_eq
    have hx18_dsl : abi.x18.Preserved s0 sf := by
      cases hx : abi.x18 with
      | callerClobbered => trivial
      | reserved => exact hx18_raw hx
    have htp_eq : sf.tpidrEl0 = s0.tpidrEl0 := htp_sf.trans (hst_fields.2.2.2.2.1.trans htp1)
    have hex_eq : sf.exclFails = s0.exclFails := hex_sf.trans (hst_fields.2.2.2.2.2.1.trans hex1)
    have hfpsr_eq : sf.fpsr = s0.fpsr := hfpsr_sf.trans (hst_fields.2.2.2.2.2.2.2.2.1.trans hfpsr1)
    have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
      cases abi.tpidr with
      | unconstrained => trivial
      | preserved => exact htp_eq
    have hret : Returned s0 sf := ⟨hsf_pc, hcs_dsl.1, hsf_run⟩
    have hcenv := hentry.2.1
    have hdit0 : s0.dit = cenv.dit := congrArg CallEnv.dit hcenv
    have htp0 : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv
    have hex0 : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv
    have hfpcr_cenv : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv
    have hfpsr0 : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv
    refine ⟨⟨Or.inl hret, fun hbeq => ?_⟩, hsf_run, ?_, by simpa [hproj2] using hct_sf⟩
    · obtain ⟨h_dsl, hsub_dsl, hdsl_post⟩ :=
        hpost_extract sf h_post hbeq hsf_pc hsf_run hdit_sf hex_eq hcs_dsl hx18_dsl hRpost_sf
      have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
        GroundHeap.sub_disjoint_left hsub_dsl hd_post
      have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
        GroundHeap.sub_union_matches_left hsub_dsl hd_post hm_post
      have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
        (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
      exact Or.inl ⟨hret, ⟨hcs_dsl, hx18_dsl, htpidr_dsl⟩,
        ⟨h_dsl.union h_fr,
          ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
          hm_dsl_fr⟩⟩
    · intro _
      refine ⟨leakageModel_exit_of_dit hdit0 hdit_sf (hExitDit cenv loc p b), ?_⟩
      unfold ExitEnv.ofState
      rw [htp_eq, htp0, hdit_sf, hex_eq, hex0, hfpcr_eq, hfpcr_cenv, hfpsr_eq, hfpsr0]

end AtomSep.Effects

