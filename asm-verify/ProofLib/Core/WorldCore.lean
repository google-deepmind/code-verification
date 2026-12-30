/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.CacheLine
public import AsmCore.Linux.State
public import AsmCore.Linux.Effects
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.WorldBase
public import ProofLib.Core.LinuxWorld
public import ProofLib.Core.VaSlotsCore

/-!
# ISA-Neutral Machine Resource Algebra & View Relations (`ProofLib.Core.WorldCore`)

- **Layer / Role**: Internal engine algebra (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Factors the ISA-independent separation-logic resource algebra and view relations
  backing `SepProp` so concrete ISA backends (such as `ProofLib.Core.World`) only supply their
  register-file type `Regs`, division-width tag `DivW`, virtual-address configuration `VaSlotConfig`,
  and state projection record `LinuxCpuView State Regs`:
  1. Virtual-address slot geometry (`vaSlotBaseAt`, `VaSlotUnmappedAt`, `VaSlotUnmappedOutsideAt`).
  2. Generic architectural CPU fragment camera (`CpuFragFor Regs`) and OS-parameterized machine
     fragment camera (`MachineFragCore Regs OsUR`), plus `MachineFragCore Regs LinuxUR ↔ LinuxMemFrag`
     homomorphisms (`toLinuxCore`, `ofLinuxCore`) and `O(1)` range constructors.
  3. Generic Linux user-space view relation (`LinuxCpuView`, `MachineRelPropCore`,
     `MachineViewRelCore`, `MachineURCore`).
  4. Orthogonal stop-predicate, trace-history, and effect/CT/syscall/DIT/memory-access cameras
     (`TrackSlot`, `MemCredit`, `EffAuthCore`, `EffFragCore`, `EffFragRelCore`,
     `StopTraceViewRelCore`, `StopTraceURCore`, `WorldURCore`, `NoStopUPredCore`).
  5. Complete `CoreId` persistence witnesses, dynamic ghost allocation/updates, cell/slot frame
     helpers, fragment splitting/joining algebra, `ownFragCore` pure extraction/persistence/
     agreement/disjointness lemmas, and OS-independent `CpuDataCellRel` / `CpuRelPropCore` /
     `LinuxRelPropCore`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Virtual-Address Slot Geometry Helpers -/

/-- Base virtual address `g.slotBytes * (j + 1)` of virtual-address slot `j < g.numSlots` at
    granularity `g`. -/
@[expose] def vaSlotBaseAt (g : VaGranularity) (j : Nat) : Nat := g.slotBytes * (j + 1)

/-- Base virtual address `(2 ^ 36) * (j + 1)` (`64 GiB` aligned) of 64 GiB virtual-address slot
    `j < 4094`. -/
abbrev vaSlotBase (j : Nat) : Nat := vaSlotBaseAt .gib64 j

/-- Virtual-address slot `j < g.numSlots` is completely unmapped in `m` across all `g.slotBytes`
    bytes `[vaSlotBaseAt g j, vaSlotBaseAt g j + g.slotBytes)`. -/
@[expose] def VaSlotUnmappedAt (g : VaGranularity) (m : Memory) (j : Nat) : Prop :=
  j < g.numSlots ∧ ∀ off < g.slotBytes, m.perm (BitVec.ofNat 64 (vaSlotBaseAt g j + off)) = none

/-- Virtual-address slot `j < 4094` is completely unmapped in `m` across all `2 ^ 36` (`64 GiB`)
    bytes `[vaSlotBase j, vaSlotBase j + 2 ^ 36)`. -/
abbrev VaSlotUnmapped (m : Memory) (j : Nat) : Prop := VaSlotUnmappedAt .gib64 m j

/-- Virtual-address slot `j < g.numSlots` is unmapped in `m` everywhere outside the tracked VMA
    token ranges `entries`. -/
@[expose] def VaSlotUnmappedOutsideAt (g : VaGranularity) (m : Memory)
    (entries : List (BitVec 64 × Nat)) (j : Nat) : Prop :=
  j < g.numSlots ∧
  ∀ off < g.slotBytes,
    (∀ e ∈ entries, vaSlotBaseAt g j + off < e.1.toNat ∨ e.1.toNat + e.2 ≤ vaSlotBaseAt g j + off) →
    m.perm (BitVec.ofNat 64 (vaSlotBaseAt g j + off)) = none

/-- Virtual-address slot `j < 4094` is unmapped in `m` everywhere outside the tracked VMA token
    ranges `entries`. -/
abbrev VaSlotUnmappedOutside (m : Memory) (entries : List (BitVec 64 × Nat)) (j : Nat) : Prop :=
  VaSlotUnmappedOutsideAt .gib64 m entries j

/-! ## 2. Generic CPU Fragment Camera (`CpuFragFor`) -/

private theorem core_mono_total {α : Type} [Iris.UCMRA α] {x y : α} (h : x ≼ y) :
    Iris.ORA.core x ≼ Iris.ORA.core y := by
  have hx : Iris.ORA.pcore x = some (Iris.ORA.core x) := Iris.ORA.pcore_eq_core x
  obtain ⟨cy, hcy, hinc⟩ := Iris.ORA.pcore_mono' h hx
  have hcy' : cy = Iris.ORA.core y := by
    rw [Iris.ORA.pcore_eq_core y] at hcy
    exact (Option.some.inj hcy).symm
  subst hcy'
  exact hinc

/-- Auxiliary hardware-monitor & immutable cache-granule fragment camera:
    - `exclMonAddr`: exclusive token tracking exact local reservation `Option (BitVec 64 × Nat)`.
    - `zvaGranule`: persistent `Agree` token recording hardware `DC ZVA` granule.
    - `cacheLine`: persistent `Agree` token recording hardware minimum cache-line granule.
    - `cpuBits`: persistent `Agree` token recording packed immutable CPU feature/profile bits. -/
structure HwMonFrag where
  exclMonAddr : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) := none
  zvaGranule  : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize)) := none
  cacheLine   : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize)) := none
  cpuBits     : Option (Iris.Agree (DiscreteVal (BitVec 64))) := none

namespace HwMonFrag

@[ext] theorem ext {a b : HwMonFrag}
    (h1 : a.exclMonAddr = b.exclMonAddr := by rfl)
    (h2 : a.zvaGranule = b.zvaGranule := by rfl)
    (h3 : a.cacheLine = b.cacheLine := by rfl)
    (h4 : a.cpuBits = b.cpuBits := by rfl) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

instance : Inhabited HwMonFrag := ⟨{}⟩
instance : Iris.COFE HwMonFrag := Iris.COFE.ofDiscrete HwMonFrag
instance : Iris.OFE.Discrete HwMonFrag := ⟨fun h => h⟩
instance (x : HwMonFrag) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def ValidProp (f : HwMonFrag) : Prop :=
  ✓ f.exclMonAddr ∧ ✓ f.zvaGranule ∧ ✓ f.cacheLine ∧ ✓ f.cpuBits

@[expose] def coreVal (f : HwMonFrag) : HwMonFrag where
  exclMonAddr := Iris.ORA.core f.exclMonAddr
  zvaGranule  := Iris.ORA.core f.zvaGranule
  cacheLine   := Iris.ORA.core f.cacheLine
  cpuBits     := Iris.ORA.core f.cpuBits

@[expose] def opVal (a b : HwMonFrag) : HwMonFrag where
  exclMonAddr := a.exclMonAddr • b.exclMonAddr
  zvaGranule  := a.zvaGranule • b.zvaGranule
  cacheLine   := a.cacheLine • b.cacheLine
  cpuBits     := a.cpuBits • b.cpuBits

instance : Iris.CMRA HwMonFrag :=
  Iris.CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (by intro x y z; apply HwMonFrag.ext <;> exact Iris.ORA.assoc)
    (by intro x y; apply HwMonFrag.ext <;> exact Iris.ORA.comm)
    (by intro x; apply HwMonFrag.ext <;> exact Iris.ORA.core_op _)
    (fun x => HwMonFrag.ext
      (Iris.ORA.core_idem x.exclMonAddr)
      (Iris.ORA.core_idem x.zvaGranule)
      (Iris.ORA.core_idem x.cacheLine)
      (Iris.ORA.core_idem x.cpuBits))
    (fun _ _ hv => ⟨Iris.ORA.valid_op_left hv.1, Iris.ORA.valid_op_left hv.2.1,
      Iris.ORA.valid_op_left hv.2.2.1, Iris.ORA.valid_op_left hv.2.2.2⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total (x := x.exclMonAddr) (y := (opVal x y).exclMonAddr) ⟨y.exclMonAddr, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total (x := x.zvaGranule) (y := (opVal x y).zvaGranule) ⟨y.zvaGranule, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total (x := x.cacheLine) (y := (opVal x y).cacheLine) ⟨y.cacheLine, rfl⟩
      obtain ⟨z4, hz4⟩ := core_mono_total (x := x.cpuBits) (y := (opVal x y).cpuBits) ⟨y.cpuBits, rfl⟩
      exact ⟨⟨z1, z2, z3, z4⟩, HwMonFrag.ext hz1 hz2 hz3 hz4⟩)

instance : Iris.ORA.Discrete HwMonFrag where
  discrete_valid h := h

instance : Iris.UCMRA HwMonFrag := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid := ⟨Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid⟩
  unit_left_id {x} := HwMonFrag.ext
    (Iris.UORA.unit_left_id (x := x.exclMonAddr))
    (Iris.UORA.unit_left_id (x := x.zvaGranule))
    (Iris.UORA.unit_left_id (x := x.cacheLine))
    (Iris.UORA.unit_left_id (x := x.cpuBits))
  pcore_unit := congrArg some (HwMonFrag.ext rfl rfl rfl rfl)
}

@[simp] theorem op_exclMonAddr (a b : HwMonFrag) : (a • b).exclMonAddr = a.exclMonAddr • b.exclMonAddr := rfl
@[simp] theorem op_zvaGranule (a b : HwMonFrag) : (a • b).zvaGranule = a.zvaGranule • b.zvaGranule := rfl
@[simp] theorem op_cacheLine (a b : HwMonFrag) : (a • b).cacheLine = a.cacheLine • b.cacheLine := rfl
@[simp] theorem op_cpuBits (a b : HwMonFrag) : (a • b).cpuBits = a.cpuBits • b.cpuBits := rfl
@[simp] theorem unit_eq : (Iris.UORA.unit : HwMonFrag) = {} := rfl

end HwMonFrag

/-- Universal architectural CPU fragment camera (ISA- and OS-independent):
    register file (`Regs`), thread-pointer register (`tpidr`), byte-granular data memory,
    read-execute code memory, LL/SC failure-count upper bound, single-thread exclusive-monitor
    reservation token, I-cache stage map, and hardware monitor/granule fragment (`hwMon`). -/
structure CpuFragFor (Regs : Type) where
  regs      : Option (Iris.Excl (DiscreteVal Regs)) := none
  tpidr     : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))) := none
  dataMem   : BitVec 64 → Option DataCellUR := fun _ => none
  codeMem   : BitVec 64 → Option CodeCellUR := fun _ => none
  exclBound : ExclBound := ⟨none⟩
  exclMon   : Option (Iris.Excl (DiscreteVal (Option Bool))) := none
  rxStage   : BitVec 64 → Option RxStageUR := fun _ => none
  hwMon     : HwMonFrag := {}

namespace CpuFragFor

@[ext] theorem ext {Regs : Type} {a b : CpuFragFor Regs}
    (h1 : a.regs = b.regs) (h2 : a.tpidr = b.tpidr)
    (h3 : a.dataMem = b.dataMem) (h4 : a.codeMem = b.codeMem)
    (h5 : a.exclBound = b.exclBound)
    (h6 : a.exclMon = b.exclMon := by rfl)
    (h7 : a.rxStage = b.rxStage := by rfl)
    (h8 : a.hwMon = b.hwMon := by rfl) : a = b := by
  cases a; cases b
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; rfl

instance {Regs : Type} : Inhabited (CpuFragFor Regs) := ⟨{}⟩
instance {Regs : Type} : Iris.COFE (CpuFragFor Regs) := Iris.COFE.ofDiscrete (CpuFragFor Regs)
instance {Regs : Type} : Iris.OFE.Discrete (CpuFragFor Regs) := ⟨fun h => h⟩
instance {Regs : Type} (x : CpuFragFor Regs) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

/-- Validity of a `CpuFragFor Regs` (conjunction of componentwise discrete CMRA validities). -/
@[expose] def ValidProp {Regs : Type} (f : CpuFragFor Regs) : Prop :=
  ✓ f.regs ∧
  ✓ f.tpidr ∧
  ✓ f.dataMem ∧
  ✓ f.codeMem ∧
  ✓ f.exclBound ∧
  ✓ f.exclMon ∧
  ✓ f.rxStage ∧
  ✓ f.hwMon

/-- Total core of a `CpuFragFor Regs`. -/
@[expose] def coreVal {Regs : Type} (f : CpuFragFor Regs) : CpuFragFor Regs where
  regs      := Iris.ORA.core f.regs
  tpidr     := Iris.ORA.core f.tpidr
  dataMem   := Iris.ORA.core f.dataMem
  codeMem   := Iris.ORA.core f.codeMem
  exclBound := Iris.ORA.core f.exclBound
  exclMon   := Iris.ORA.core f.exclMon
  rxStage   := Iris.ORA.core f.rxStage
  hwMon     := Iris.ORA.core f.hwMon

/-- Composition of two `CpuFragFor Regs` fragments. -/
@[expose] def opVal {Regs : Type} (a b : CpuFragFor Regs) : CpuFragFor Regs where
  regs      := a.regs • b.regs
  tpidr     := a.tpidr • b.tpidr
  dataMem   := a.dataMem • b.dataMem
  codeMem   := a.codeMem • b.codeMem
  exclBound := a.exclBound • b.exclBound
  exclMon   := a.exclMon • b.exclMon
  rxStage   := a.rxStage • b.rxStage
  hwMon     := a.hwMon • b.hwMon

instance {Regs : Type} : Iris.CMRA (CpuFragFor Regs) :=
  Iris.CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (by intro x y z; apply CpuFragFor.ext <;> exact Iris.ORA.assoc)
    (by intro x y; apply CpuFragFor.ext <;> exact Iris.ORA.comm)
    (by intro x; apply CpuFragFor.ext <;> exact Iris.ORA.core_op _)
    (fun x => CpuFragFor.ext
      (Iris.ORA.core_idem x.regs)
      (Iris.ORA.core_idem x.tpidr)
      (Iris.ORA.core_idem x.dataMem)
      (Iris.ORA.core_idem x.codeMem)
      (Iris.ORA.core_idem x.exclBound)
      (Iris.ORA.core_idem x.exclMon)
      (Iris.ORA.core_idem x.rxStage)
      (Iris.ORA.core_idem x.hwMon))
    (fun _ _ hv =>
      ⟨Iris.ORA.valid_op_left hv.1,
       Iris.ORA.valid_op_left hv.2.1,
       Iris.ORA.valid_op_left hv.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total (x := x.regs) (y := (opVal x y).regs) ⟨y.regs, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total (x := x.tpidr) (y := (opVal x y).tpidr) ⟨y.tpidr, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total (x := x.dataMem) (y := (opVal x y).dataMem) ⟨y.dataMem, rfl⟩
      obtain ⟨z4, hz4⟩ := core_mono_total (x := x.codeMem) (y := (opVal x y).codeMem) ⟨y.codeMem, rfl⟩
      obtain ⟨z5, hz5⟩ := core_mono_total (x := x.exclBound) (y := (opVal x y).exclBound) ⟨y.exclBound, rfl⟩
      obtain ⟨z6, hz6⟩ := core_mono_total (x := x.exclMon) (y := (opVal x y).exclMon) ⟨y.exclMon, rfl⟩
      obtain ⟨z7, hz7⟩ := core_mono_total (x := x.rxStage) (y := (opVal x y).rxStage) ⟨y.rxStage, rfl⟩
      obtain ⟨z8, hz8⟩ := core_mono_total (x := x.hwMon) (y := (opVal x y).hwMon) ⟨y.hwMon, rfl⟩
      exact ⟨⟨z1, z2, z3, z4, z5, z6, z7, z8⟩, CpuFragFor.ext hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8⟩)

instance {Regs : Type} : Iris.ORA.Discrete (CpuFragFor Regs) where
  discrete_valid h := h

instance {Regs : Type} : Iris.UCMRA (CpuFragFor Regs) := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid :=
    ⟨Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid,
     Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid,
     Iris.UORA.unit_valid, Iris.UORA.unit_valid⟩
  unit_left_id {x} :=
    CpuFragFor.ext
      (Iris.UORA.unit_left_id (x := x.regs))
      (Iris.UORA.unit_left_id (x := x.tpidr))
      (Iris.UORA.unit_left_id (x := x.dataMem))
      (Iris.UORA.unit_left_id (x := x.codeMem))
      (Iris.UORA.unit_left_id (x := x.exclBound))
      (Iris.UORA.unit_left_id (x := x.exclMon))
      (Iris.UORA.unit_left_id (x := x.rxStage))
      (Iris.UORA.unit_left_id (x := x.hwMon))
  pcore_unit := congrArg some (CpuFragFor.ext rfl rfl rfl rfl rfl rfl rfl rfl)
}

@[simp] theorem op_regs {Regs : Type} (a b : CpuFragFor Regs) : (a • b).regs = a.regs • b.regs := rfl
@[simp] theorem op_tpidr {Regs : Type} (a b : CpuFragFor Regs) : (a • b).tpidr = a.tpidr • b.tpidr := rfl
@[simp] theorem op_dataMem {Regs : Type} (a b : CpuFragFor Regs) : (a • b).dataMem = a.dataMem • b.dataMem := rfl
@[simp] theorem op_codeMem {Regs : Type} (a b : CpuFragFor Regs) : (a • b).codeMem = a.codeMem • b.codeMem := rfl
@[simp] theorem op_exclBound {Regs : Type} (a b : CpuFragFor Regs) : (a • b).exclBound = a.exclBound • b.exclBound := rfl
@[simp] theorem op_exclMon {Regs : Type} (a b : CpuFragFor Regs) : (a • b).exclMon = a.exclMon • b.exclMon := rfl
@[simp] theorem op_rxStage {Regs : Type} (a b : CpuFragFor Regs) : (a • b).rxStage = a.rxStage • b.rxStage := rfl
@[simp] theorem op_hwMon {Regs : Type} (a b : CpuFragFor Regs) : (a • b).hwMon = a.hwMon • b.hwMon := rfl
@[simp] theorem unit_eq {Regs : Type} : (Iris.UORA.unit : CpuFragFor Regs) = {} := rfl

end CpuFragFor

/-- Universal CPU fragment owning architectural registers `rb` (without exclusive monitor token). -/
@[expose] def cpuFragRegsRawFor {Regs : Type} (rb : Regs) : CpuFragFor Regs :=
  { regs := some (.excl ⟨rb⟩) }

/-- Universal CPU fragment owning the exclusive monitor token in state `x` (`none` = unknown,
    `some b` = known `mon = b`). -/
@[expose] def cpuFragExclMonFor {Regs : Type} (x : Option Bool) : CpuFragFor Regs :=
  { exclMon := some (.excl ⟨x⟩), hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }

/-- Universal CPU fragment owning the exclusive monitor token pinned to `(ea, sz)`. -/
@[expose] def cpuFragExclMonAtFor {Regs : Type} (ea : BitVec 64) (sz : Nat) : CpuFragFor Regs :=
  { exclMon := some (.excl ⟨some true⟩), hwMon := { exclMonAddr := some (.excl ⟨some (ea, sz)⟩) } }

/-- Universal CPU fragment owning architectural registers `rb` bundled with exclusive monitor
    ownership (in arbitrary/unknown monitor state). -/
@[expose] def cpuFragRegsFor {Regs : Type} (rb : Regs) : CpuFragFor Regs :=
  { regs := some (.excl ⟨rb⟩), exclMon := some (.excl ⟨none⟩),
    hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }

/-- Universal CPU fragment owning architectural registers `rb` with an active exclusive-monitor
    reservation (`mon = true`, arbitrary address). -/
@[expose] def cpuFragRegsExclFor {Regs : Type} (rb : Regs) : CpuFragFor Regs :=
  { regs := some (.excl ⟨rb⟩), exclMon := some (.excl ⟨some true⟩),
    hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }

/-- Universal CPU fragment owning architectural registers `rb` with an active exclusive-monitor
    reservation pinned to `(ea, sz)`. -/
@[expose] def cpuFragRegsExclAtFor {Regs : Type} (rb : Regs) (ea : BitVec 64) (sz : Nat) :
    CpuFragFor Regs :=
  { regs := some (.excl ⟨rb⟩), exclMon := some (.excl ⟨some true⟩),
    hwMon := { exclMonAddr := some (.excl ⟨some (ea, sz)⟩) } }

/-- Universal CPU fragment owning the thread-pointer register with share `dq`. -/
@[expose] def cpuFragTpidrFor {Regs : Type} (dq : Iris.DFrac) (tp : BitVec 64) : CpuFragFor Regs :=
  { tpidr := some (dq, Iris.toAgree ⟨tp⟩) }

/-- Universal `O(1)` range `CpuFragFor` for initialized data bytes `[addr, addr + bs.length)`. -/
@[expose] def cpuFragPtsToFor {Regs : Type} (addr : BitVec 64) (dq : Iris.DFrac)
    (bs : List (BitVec 8)) : CpuFragFor Regs :=
  { dataMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩))
        else
          none
      else
        if a == 0#64 then some (.inr (.discard, badAgreeByte)) else none }

/-- Universal `O(1)` range `CpuFragFor` for uninitialized writable data bytes. -/
@[expose] def cpuFragPtsToUninitFor {Regs : Type} (addr : BitVec 64) (len : Nat) :
    CpuFragFor Regs :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.uninit⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

/-- Universal `O(1)` range `CpuFragFor` for `PROT_NONE` reserved bytes. -/
@[expose] def cpuFragProtNoneFor {Regs : Type} (addr : BitVec 64) (len : Nat) :
    CpuFragFor Regs :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.protNone⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

/-- Universal `O(1)` range `CpuFragFor` for lazy-free writable bytes. -/
@[expose] def cpuFragLazyFreeFor {Regs : Type} (addr : BitVec 64) (len : Nat) :
    CpuFragFor Regs :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.lazyFree⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

/-- Universal `O(1)` range `CpuFragFor` for frozen read-execute code bytes. -/
@[expose] def cpuFragCodeAtFor {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8)) :
    CpuFragFor Regs :=
  { codeMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩)
        else
          none
      else
        if a == 0#64 then some badAgreeByte else none }

/-- Universal `O(1)` range `CpuFragFor` for frozen read-execute bytes at an I-cache stage rank. -/
@[expose] def cpuFragRxStageFor {Regs : Type} (rank : Nat) (addr : BitVec 64) (bs : List (BitVec 8)) :
    CpuFragFor Regs :=
  { rxStage := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩, ⟨rank⟩)
        else
          none
      else
        if a == 0#64 then some (badAgreeByte, ⟨rank⟩) else none }

/-- Universal `CpuFragFor` owning LL/SC failure-count bound `k`. -/
@[expose] def cpuFragExclFuelFor {Regs : Type} (k : Nat) : CpuFragFor Regs :=
  { exclBound := ⟨some k⟩ }

/-! ## 3. Generic Machine Fragment Camera (`MachineFragCore`) -/

/-- Generic ISA- and OS-parameterized machine-fragment camera pairing `CpuFragFor Regs` with
    any discrete unital OS resource algebra `OsUR`. -/
structure MachineFragCore (Regs OsUR : Type) where
  regs      : Option (Iris.Excl (DiscreteVal Regs)) := none
  tpidr     : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))) := none
  dataMem   : BitVec 64 → Option DataCellUR := fun _ => none
  codeMem   : BitVec 64 → Option CodeCellUR := fun _ => none
  exclBound : ExclBound := {}
  os        : OsUR
  exclMon   : Option (Iris.Excl (DiscreteVal (Option Bool))) := none
  rxStage   : BitVec 64 → Option RxStageUR := fun _ => none
  hwMon     : HwMonFrag := {}

namespace MachineFragCore

@[ext] theorem ext {Regs OsUR : Type} {a b : MachineFragCore Regs OsUR}
    (h1 : a.regs = b.regs) (h2 : a.tpidr = b.tpidr)
    (h3 : a.dataMem = b.dataMem) (h4 : a.codeMem = b.codeMem)
    (h5 : a.exclBound = b.exclBound) (h6 : a.os = b.os)
    (h7 : a.exclMon = b.exclMon := by rfl)
    (h8 : a.rxStage = b.rxStage := by rfl)
    (h9 : a.hwMon = b.hwMon := by rfl) : a = b := by
  cases a; cases b
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; rfl

/-- Project the universal CPU fields as a `CpuFragFor Regs`. -/
@[expose, simp] def cpu {Regs OsUR : Type} (f : MachineFragCore Regs OsUR) : CpuFragFor Regs :=
  ⟨f.regs, f.tpidr, f.dataMem, f.codeMem, f.exclBound, f.exclMon, f.rxStage, f.hwMon⟩

/-- Combine a universal `CpuFragFor Regs` with an OS fragment `os : OsUR`. -/
@[expose, simp] def ofCpuOs {Regs OsUR : Type} (c : CpuFragFor Regs) (o : OsUR) :
    MachineFragCore Regs OsUR :=
  ⟨c.regs, c.tpidr, c.dataMem, c.codeMem, c.exclBound, o, c.exclMon, c.rxStage, c.hwMon⟩

theorem ext_cpu_os {Regs OsUR : Type} {a b : MachineFragCore Regs OsUR}
    (hc : a.cpu = b.cpu) (ho : a.os = b.os) : a = b := by
  cases a; cases b
  cases hc; cases ho; rfl

instance {Regs OsUR : Type} [Inhabited OsUR] : Inhabited (MachineFragCore Regs OsUR) :=
  ⟨ofCpuOs {} default⟩
instance {Regs OsUR : Type} : Iris.COFE (MachineFragCore Regs OsUR) :=
  Iris.COFE.ofDiscrete (MachineFragCore Regs OsUR)
instance {Regs OsUR : Type} : Iris.OFE.Discrete (MachineFragCore Regs OsUR) := ⟨fun h => h⟩
instance {Regs OsUR : Type} (x : MachineFragCore Regs OsUR) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

/-- Validity of a `MachineFragCore Regs OsUR` (preserving `.2.2.1` for `dataMem` and `.2.2.2.1`
    for `codeMem`). -/
@[expose] def ValidProp {Regs OsUR : Type} [Iris.UCMRA OsUR]
    (f : MachineFragCore Regs OsUR) : Prop :=
  ✓ f.regs ∧ ✓ f.tpidr ∧ (∀ a, ✓ f.dataMem a) ∧ (∀ a, ✓ f.codeMem a) ∧ ✓ f.os ∧
    ✓ f.exclMon ∧ (∀ a, ✓ f.rxStage a) ∧ ✓ f.hwMon

theorem validProp_of_cpu_os {Regs OsUR : Type} [Iris.UCMRA OsUR] {f : MachineFragCore Regs OsUR}
    (hc : ✓ f.cpu) (ho : ✓ f.os) : ValidProp f :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ho, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

theorem validProp_to_cpu {Regs OsUR : Type} [Iris.UCMRA OsUR] {f : MachineFragCore Regs OsUR}
    (hv : ValidProp f) : ✓ f.cpu :=
  ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, trivial, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩

/-- Total core of a `MachineFragCore Regs OsUR`. -/
@[expose] def coreVal {Regs OsUR : Type} [Iris.UCMRA OsUR]
    (f : MachineFragCore Regs OsUR) : MachineFragCore Regs OsUR where
  regs      := Iris.ORA.core f.regs
  tpidr     := Iris.ORA.core f.tpidr
  dataMem   := fun a => Iris.ORA.core (f.dataMem a)
  codeMem   := fun a => Iris.ORA.core (f.codeMem a)
  exclBound := f.exclBound
  os        := Iris.ORA.core f.os
  exclMon   := Iris.ORA.core f.exclMon
  rxStage   := fun a => Iris.ORA.core (f.rxStage a)
  hwMon     := Iris.ORA.core f.hwMon

/-- Composition of two `MachineFragCore Regs OsUR` fragments. -/
@[expose] def opVal {Regs OsUR : Type} [Iris.UCMRA OsUR]
    (a b : MachineFragCore Regs OsUR) : MachineFragCore Regs OsUR where
  regs      := a.regs • b.regs
  tpidr     := a.tpidr • b.tpidr
  dataMem   := fun addr => a.dataMem addr • b.dataMem addr
  codeMem   := fun addr => a.codeMem addr • b.codeMem addr
  exclBound := a.exclBound • b.exclBound
  os        := a.os • b.os
  exclMon   := a.exclMon • b.exclMon
  rxStage   := fun addr => a.rxStage addr • b.rxStage addr
  hwMon     := a.hwMon • b.hwMon

instance {Regs OsUR : Type} [Iris.UCMRA OsUR] : Iris.CMRA (MachineFragCore Regs OsUR) :=
  Iris.CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (fun x y z => ext_cpu_os (Iris.ORA.assoc (x := x.cpu) (y := y.cpu) (z := z.cpu)) Iris.ORA.assoc)
    (fun x y => ext_cpu_os (Iris.ORA.comm (x := x.cpu) (y := y.cpu)) Iris.ORA.comm)
    (fun x => ext_cpu_os (Iris.ORA.core_op x.cpu) (Iris.ORA.core_op x.os))
    (fun x => ext_cpu_os (Iris.ORA.core_idem x.cpu) (Iris.ORA.core_idem x.os))
    (fun _ _ hv =>
      ⟨Iris.ORA.valid_op_left hv.1,
       Iris.ORA.valid_op_left hv.2.1,
       fun a => Iris.ORA.valid_op_left (hv.2.2.1 a),
       fun a => Iris.ORA.valid_op_left (hv.2.2.2.1 a),
       Iris.ORA.valid_op_left hv.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.1,
       fun a => Iris.ORA.valid_op_left (hv.2.2.2.2.2.2.1 a),
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2⟩)
    (by
      intro x y
      obtain ⟨zc, hzc⟩ := core_mono_total (x := x.cpu) (y := (opVal x y).cpu) ⟨y.cpu, rfl⟩
      obtain ⟨zo, hzo⟩ := core_mono_total (x := x.os) (y := (opVal x y).os) ⟨y.os, rfl⟩
      exact ⟨ofCpuOs zc zo, ext_cpu_os hzc hzo⟩)

instance {Regs OsUR : Type} [Iris.UCMRA OsUR] :
    Iris.ORA.Discrete (MachineFragCore Regs OsUR) where
  discrete_valid h := h

instance {Regs OsUR : Type} [Iris.UCMRA OsUR] :
    Iris.UCMRA (MachineFragCore Regs OsUR) := Iris.UORA.ofUCMRAData {
  unit := ofCpuOs {} Iris.UORA.unit
  unit_valid := ⟨trivial, trivial, fun _ => trivial, fun _ => trivial, Iris.UORA.unit_valid,
    trivial, fun _ => trivial, Iris.UORA.unit_valid⟩
  unit_left_id {x} :=
    ext_cpu_os (Iris.UORA.unit_left_id (x := x.cpu)) (Iris.UORA.unit_left_id (x := x.os))
  pcore_unit := by
    have hos : Iris.ORA.core (Iris.UORA.unit : OsUR) = Iris.UORA.unit := by
      have h1 := Iris.ORA.pcore_eq_core (Iris.UORA.unit : OsUR)
      have h2 := Iris.UORA.pcore_unit (α := OsUR)
      exact Option.some.inj (h1.symm.trans h2)
    exact congrArg some (ext_cpu_os rfl hos)
}

instance {Regs OsUR : Type} [Iris.UCMRA OsUR] : EmptyCollection (MachineFragCore Regs OsUR) :=
  ⟨ofCpuOs {} Iris.UORA.unit⟩

@[simp] theorem op_cpu {Regs OsUR : Type} [Iris.UCMRA OsUR]
    (a b : MachineFragCore Regs OsUR) : (a • b).cpu = a.cpu • b.cpu := rfl
@[simp] theorem op_os {Regs OsUR : Type} [Iris.UCMRA OsUR]
    (a b : MachineFragCore Regs OsUR) : (a • b).os = a.os • b.os := rfl
@[simp] theorem unit_cpu {Regs OsUR : Type} [Iris.UCMRA OsUR] :
    (Iris.UORA.unit : MachineFragCore Regs OsUR).cpu = {} := rfl
@[simp] theorem unit_os {Regs OsUR : Type} [Iris.UCMRA OsUR] :
    (Iris.UORA.unit : MachineFragCore Regs OsUR).os = Iris.UORA.unit := rfl

-- Linux-specific field projections via dot notation on `MachineFragCore Regs LinuxUR`:
@[simp] abbrev anonMem {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.anonMem
@[simp] abbrev brk {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.brk
@[simp] abbrev physBudget {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.physBudget
@[simp] abbrev fds {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.fds
@[simp] abbrev fdCredit {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.fdCredit
@[simp] abbrev stdin {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.stdin
@[simp] abbrev stdout {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.stdout
@[simp] abbrev stderr {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.stderr
@[simp] abbrev fsEntries {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.fsEntries
@[simp] abbrev vaSlots {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.vaSlots
@[simp] abbrev sigActions {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.sigActions
@[simp] abbrev sigAltStack {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.sigAltStack
@[simp] abbrev sigMask {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.sigMask
@[simp] abbrev sigPending {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.sigPending
@[simp] abbrev oomMode {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.oomMode
@[simp] abbrev mappedPages {Regs : Type} (f : MachineFragCore Regs LinuxUR) := f.os.mappedPages

/-- 24-field extensionality lemma for `MachineFragCore Regs LinuxUR` (`h20`..`h24` default to `rfl`). -/
theorem extLinux {Regs : Type} {a b : MachineFragCore Regs LinuxUR}
    (h1 : a.regs = b.regs) (h2 : a.tpidr = b.tpidr)
    (h3 : a.dataMem = b.dataMem) (h4 : a.codeMem = b.codeMem)
    (h5 : a.anonMem = b.anonMem) (h6 : a.brk = b.brk)
    (h7 : a.physBudget = b.physBudget) (h8 : a.fds = b.fds)
    (h9 : a.fdCredit = b.fdCredit) (h10 : a.stdin = b.stdin)
    (h11 : a.stdout = b.stdout) (h12 : a.stderr = b.stderr)
    (h13 : a.fsEntries = b.fsEntries) (h14 : a.vaSlots = b.vaSlots)
    (h15 : a.sigActions = b.sigActions) (h16 : a.sigAltStack = b.sigAltStack)
    (h17 : a.exclBound = b.exclBound) (h18 : a.sigMask = b.sigMask)
    (h19 : a.sigPending = b.sigPending) (h20 : a.oomMode = b.oomMode := by rfl)
    (h21 : a.exclMon = b.exclMon := by rfl) (h22 : a.rxStage = b.rxStage := by rfl)
    (h23 : a.hwMon = b.hwMon := by rfl)
    (h24 : a.mappedPages = b.mappedPages := by rfl) : a = b :=
  MachineFragCore.ext h1 h2 h3 h4 h17
    (LinuxUR.ext h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h18 h19 h20 h24) h21 h22 h23

end MachineFragCore

/-! ## 4. `MachineFragCore Regs LinuxUR` ↔ `LinuxMemFrag` Homomorphisms & Constructors -/

/-- Project `MachineFragCore Regs LinuxUR` onto its architecture-neutral `LinuxMemFrag`. -/
@[expose] def toLinuxCore {Regs : Type} (f : MachineFragCore Regs LinuxUR) : LinuxMemFrag :=
  { dataMem := f.dataMem, codeMem := f.codeMem, os := f.os }

/-- Inject an architecture-neutral `LinuxMemFrag` into `MachineFragCore Regs LinuxUR`. -/
@[expose] def ofLinuxCore {Regs : Type} (l : LinuxMemFrag) : MachineFragCore Regs LinuxUR :=
  { dataMem := l.dataMem, codeMem := l.codeMem, os := l.os }

@[simp] theorem toLinuxCore_unit {Regs : Type} :
    toLinuxCore ({} : MachineFragCore Regs LinuxUR) = {} := rfl
@[simp] theorem toLinuxCore_op {Regs : Type} (a b : MachineFragCore Regs LinuxUR) :
    toLinuxCore (a • b) = toLinuxCore a • toLinuxCore b := rfl
@[simp] theorem ofLinuxCore_unit {Regs : Type} :
    (ofLinuxCore ({} : LinuxMemFrag) : MachineFragCore Regs LinuxUR) = {} := rfl
@[simp] theorem ofLinuxCore_op {Regs : Type} (a b : LinuxMemFrag) :
    (ofLinuxCore (a • b) : MachineFragCore Regs LinuxUR) = ofLinuxCore a • ofLinuxCore b := rfl
@[simp] theorem toLinuxCore_ofLinuxCore {Regs : Type} (l : LinuxMemFrag) :
    toLinuxCore (ofLinuxCore (Regs := Regs) l) = l := rfl

@[expose] def fragRegsRawCore {Regs : Type} (rb : Regs) : MachineFragCore Regs LinuxUR :=
  { regs := some (.excl ⟨rb⟩), os := {} }

@[expose] def fragExclMonCore {Regs : Type} (x : Option Bool) : MachineFragCore Regs LinuxUR :=
  { os := {}, exclMon := some (.excl ⟨x⟩), hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }

@[expose] def fragExclMonAtCore {Regs : Type} (ea : BitVec 64) (sz : Nat) :
    MachineFragCore Regs LinuxUR :=
  { os := {}, exclMon := some (.excl ⟨some true⟩), hwMon := { exclMonAddr := some (.excl ⟨some (ea, sz)⟩) } }

@[expose] def fragRegsCore {Regs : Type} (rb : Regs) : MachineFragCore Regs LinuxUR :=
  { regs := some (.excl ⟨rb⟩), os := {}, exclMon := some (.excl ⟨none⟩),
    hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }

@[expose] def fragRegsExclCore {Regs : Type} (rb : Regs) : MachineFragCore Regs LinuxUR :=
  { regs := some (.excl ⟨rb⟩), os := {}, exclMon := some (.excl ⟨some true⟩),
    hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }

@[expose] def fragRegsExclAtCore {Regs : Type} (rb : Regs) (ea : BitVec 64) (sz : Nat) :
    MachineFragCore Regs LinuxUR :=
  { regs := some (.excl ⟨rb⟩), os := {}, exclMon := some (.excl ⟨some true⟩),
    hwMon := { exclMonAddr := some (.excl ⟨some (ea, sz)⟩) } }

@[expose] def fragZvaGranuleCore {Regs : Type} (g : AsmCore.CacheLineSize) :
    MachineFragCore Regs LinuxUR :=
  { os := {}, hwMon := { zvaGranule := some (Iris.toAgree ⟨g⟩) } }

@[expose] def fragCacheLineCore {Regs : Type} (c : AsmCore.CacheLineSize) :
    MachineFragCore Regs LinuxUR :=
  { os := {}, hwMon := { cacheLine := some (Iris.toAgree ⟨c⟩) } }

@[expose] def fragCpuBitsCore {Regs : Type} (b : BitVec 64) :
    MachineFragCore Regs LinuxUR :=
  { os := {}, hwMon := { cpuBits := some (Iris.toAgree ⟨b⟩) } }

theorem fragRegsCore_eq_raw_op_exclMon {Regs : Type} (rb : Regs) :
    fragRegsCore rb = fragRegsRawCore rb • fragExclMonCore none :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem fragRegsExclCore_eq_raw_op_exclMon {Regs : Type} (rb : Regs) :
    fragRegsExclCore rb = fragRegsRawCore rb • fragExclMonCore (some true) :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem fragRegsExclAtCore_eq_raw_op_exclMonAt {Regs : Type} (rb : Regs) (ea : BitVec 64) (sz : Nat) :
    fragRegsExclAtCore rb ea sz = fragRegsRawCore rb • fragExclMonAtCore ea sz :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

@[expose] def fragTpidrCore {Regs : Type} (dq : Iris.DFrac) (tp : BitVec 64) :
    MachineFragCore Regs LinuxUR :=
  { tpidr := some (dq, Iris.toAgree ⟨tp⟩), os := {} }

@[expose] def fragPtsToCore {Regs : Type} (addr : BitVec 64) (dq : Iris.DFrac)
    (bs : List (BitVec 8)) : MachineFragCore Regs LinuxUR :=
  { dataMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩))
        else
          none
      else
        if a == 0#64 then some (.inr (.discard, badAgreeByte)) else none
    os := {} }

@[expose] def fragPtsToUninitCore {Regs : Type} (addr : BitVec 64) (len : Nat) :
    MachineFragCore Regs LinuxUR :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.uninit⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none
    os := {} }

@[expose] def fragProtNoneCore {Regs : Type} (addr : BitVec 64) (len : Nat) :
    MachineFragCore Regs LinuxUR :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.protNone⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none
    os := {} }

@[expose] def fragLazyFreeCore {Regs : Type} (addr : BitVec 64) (len : Nat) :
    MachineFragCore Regs LinuxUR :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.lazyFree⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none
    os := {} }

@[expose] def fragCodeAtCore {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8)) :
    MachineFragCore Regs LinuxUR :=
  { codeMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩)
        else
          none
      else
        if a == 0#64 then some badAgreeByte else none
    os := {} }

@[expose] def fragRxStageCore {Regs : Type} (rank : Nat) (addr : BitVec 64) (bs : List (BitVec 8)) :
    MachineFragCore Regs LinuxUR :=
  { rxStage := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩, ⟨rank⟩)
        else
          none
      else
        if a == 0#64 then some (badAgreeByte, ⟨rank⟩) else none
    os := {} }

@[expose] def fragAnonRangeCore {Regs : Type} (addr : BitVec 64) (len : Nat) :
    MachineFragCore Regs LinuxUR :=
  { os := { anonMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (Iris.toAgree (DiscreteVal.mk true))
        else
          none
      else
        if a == 0#64 then some badAgreeAnon else none } }

@[expose] def fragMappedPageTokCore {Regs : Type} (p : Nat) :
    MachineFragCore Regs LinuxUR :=
  ofLinuxCore (LinuxMemFrag.fragMappedPageTok p)

@[expose] def fragMappedPageRangeCore {Regs : Type} (basePage count : Nat) :
    MachineFragCore Regs LinuxUR :=
  ofLinuxCore (LinuxMemFrag.fragMappedPageRange basePage count)

/-- Pure data-memory machine fragment carrying `dm : BitVec 64 → Option DataCellUR`. -/
@[expose] def fragDataMemCore {Regs : Type} (dm : BitVec 64 → Option DataCellUR) :
    MachineFragCore Regs LinuxUR :=
  { dataMem := dm, os := {} }

/-- Pointwise agreement between an `AsmCore.Memory` and a `DataCellUR` data-memory map. -/
@[expose] def DataMemRel (m : Memory) (dm : BitVec 64 → Option DataCellUR) : Prop :=
  ∀ a c, dm a = some c → DataCellRel m a c

theorem fragDataMemCore_empty {Regs : Type} :
    fragDataMemCore (Regs := Regs) (fun _ => none) = (Iris.UORA.unit : MachineFragCore Regs LinuxUR) :=
  rfl

theorem dataMemRel_empty (m : Memory) : DataMemRel m (fun _ => none) :=
  fun _ _ h => nomatch h

@[expose] def fragBrkCore {Regs : Type} (brkStart brk : BitVec 64) :
    MachineFragCore Regs LinuxUR :=
  { os := { brk := some (.excl ⟨(brkStart, brk)⟩) } }

@[expose] def fragBrkUnmappedCore {Regs : Type} (lo hi : Nat) : MachineFragCore Regs LinuxUR :=
  { os := { vaSlots := { brkWin := some (.excl ⟨(lo, hi)⟩) } } }

@[expose] def fragPhysMemCore {Regs : Type} (bytes : Nat) : MachineFragCore Regs LinuxUR :=
  { os := { physBudget := ⟨bytes⟩ } }

@[expose] def fragVaSlotsAtCore {Regs : Type} (g : VaGranularity) (k : Nat) :
    MachineFragCore Regs LinuxUR :=
  { os := { vaSlots := VaAccount.ofPool g { val := k } } }

abbrev fragVaSlotsCore {Regs : Type} (k : Nat) : MachineFragCore Regs LinuxUR :=
  fragVaSlotsAtCore .gib64 k

@[expose] def fragVmaTokenAtCore {Regs : Type} (g : VaGranularity) (addr : BitVec 64)
    (size : Nat) : MachineFragCore Regs LinuxUR :=
  let tok : VaPool :=
    { tokens := fun a sz => if (size != 0) && (a == addr && sz == size) then 1 else 0 }
  { os := { vaSlots := VaAccount.ofPool g tok } }

abbrev fragVmaTokenCore {Regs : Type} (addr : BitVec 64) (size : Nat) :
    MachineFragCore Regs LinuxUR :=
  fragVmaTokenAtCore .gib64 addr size

@[expose] def fragSigActionsCore {Regs : Type} (acts : BitVec 32 → SigAction) :
    MachineFragCore Regs LinuxUR :=
  { os := { sigActions := some (.excl ⟨acts⟩) } }

@[expose] def fragSigAltStackCore {Regs : Type} (sas : SigAltStack) :
    MachineFragCore Regs LinuxUR :=
  { os := { sigAltStack := some (.excl ⟨sas⟩) } }

@[expose] def fragExclFuelCore {Regs : Type} (k : Nat) : MachineFragCore Regs LinuxUR :=
  { exclBound := ⟨some k⟩, os := {} }

@[expose] def fragFdOwnCore {Regs : Type} (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) :
    MachineFragCore Regs LinuxUR :=
  { os := { fds := fun k =>
      if fd == 0#64 then
        if k == 0#64 then some (.discard, badAgreeFd) else none
      else
        if k == fd then some (dq, Iris.toAgree ⟨entry⟩) else none } }

@[expose] def fragFdCreditCore {Regs : Type} (k : Nat) : MachineFragCore Regs LinuxUR :=
  { os := { fdCredit := ⟨k⟩ } }

@[expose] def fragStdinCore {Regs : Type} (bs : List (BitVec 8)) : MachineFragCore Regs LinuxUR :=
  { os := { stdin := some (.excl ⟨.batch bs⟩) } }

@[expose] def fragStdinInteractiveCore {Regs : Type} (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) :
    MachineFragCore Regs LinuxUR :=
  { os := { stdin := some (.excl ⟨.interactive pos avail queue kIn kOut kErr closed allBytes⟩) } }

@[expose] def fragStdoutCore {Regs : Type} (bs : List (BitVec 8)) : MachineFragCore Regs LinuxUR :=
  { os := { stdout := some (.excl ⟨.batch bs⟩) } }

@[expose] def fragStderrCore {Regs : Type} (bs : List (BitVec 8)) : MachineFragCore Regs LinuxUR :=
  { os := { stderr := some (.excl ⟨.batch bs⟩) } }

@[expose] def fragChannelTraceCore {Regs : Type} (evs : List StdioChannelEvent) :
    MachineFragCore Regs LinuxUR :=
  { os := { stdout := some (.excl ⟨.channel evs⟩), stderr := some (.excl ⟨.inChannel⟩) } }

@[expose] def fragFsEntriesCore {Regs : Type} (dq : Iris.DFrac)
    (entries : FsPath → Option FsEntry) : MachineFragCore Regs LinuxUR :=
  { os := { fsEntries := some (dq, Iris.toAgree ⟨.plain entries⟩) } }

@[expose] def fragFsTreeCore {Regs : Type} (dq : Iris.DFrac)
    (tree : FsTree) : MachineFragCore Regs LinuxUR :=
  { os := { fsEntries := some (dq, Iris.toAgree ⟨.tree tree⟩) } }

@[expose] def fragSigMaskCore {Regs : Type} (mask : BitVec 64) : MachineFragCore Regs LinuxUR :=
  { os := { sigMask := some (.excl ⟨mask⟩) } }

@[expose] def fragSigPendingCore {Regs : Type} (pend : BitVec 64) : MachineFragCore Regs LinuxUR :=
  { os := { sigPending := some (.excl ⟨pend⟩) } }

@[expose] def fragOomAllowedCore {Regs : Type} : MachineFragCore Regs LinuxUR :=
  { os := { oomMode := some (Iris.toAgree (DiscreteVal.mk true)) } }

@[expose] def fragStrictModeCore {Regs : Type} : MachineFragCore Regs LinuxUR :=
  { os := { oomMode := some (Iris.toAgree (DiscreteVal.mk false)) } }

/-- Typeclass witnessing that a `MachineFragCore Regs LinuxUR` carries no `physBudget`,
    `vaSlots`, or `oomMode`, so strict `MachineRelPropCore` extraction, invalidity, and
    frame-preserving update lemmas automatically lift to OOM-polymorphic `MachineRelPropOomCore`. -/
class FragOomNeutral {Regs : Type} (b : MachineFragCore Regs LinuxUR) : Prop where
  physBudget_eq : b.physBudget = ⟨0⟩ := by rfl
  vaSlots_eq : b.vaSlots = {} := by rfl
  oomMode_eq : b.oomMode = none := by rfl

instance instFragOomNeutral_unit {Regs : Type} :
    FragOomNeutral ({} : MachineFragCore Regs LinuxUR) := {}
instance instFragOomNeutral_op {Regs : Type} (a b : MachineFragCore Regs LinuxUR)
    [ha : FragOomNeutral a] [hb : FragOomNeutral b] :
    FragOomNeutral (a • b) where
  physBudget_eq := by
    change a.physBudget • b.physBudget = ⟨0⟩; rw [ha.physBudget_eq, hb.physBudget_eq]; rfl
  vaSlots_eq := by
    change a.vaSlots • b.vaSlots = {}; rw [ha.vaSlots_eq, hb.vaSlots_eq]; exact Iris.UORA.unit_left_id
  oomMode_eq := by
    change a.oomMode • b.oomMode = none; rw [ha.oomMode_eq, hb.oomMode_eq]; rfl
instance instFragOomNeutral_regs {Regs : Type} (rb : Regs) :
    FragOomNeutral (fragRegsCore rb) := {}
instance instFragOomNeutral_regsRaw {Regs : Type} (rb : Regs) :
    FragOomNeutral (fragRegsRawCore rb) := {}
instance instFragOomNeutral_exclMon {Regs : Type} (x : Option Bool) :
    FragOomNeutral (fragExclMonCore (Regs := Regs) x) := {}
instance instFragOomNeutral_exclMonAt {Regs : Type} (ea : BitVec 64) (sz : Nat) :
    FragOomNeutral (fragExclMonAtCore (Regs := Regs) ea sz) := {}
instance instFragOomNeutral_regsExcl {Regs : Type} (rb : Regs) :
    FragOomNeutral (fragRegsExclCore rb) := {}
instance instFragOomNeutral_regsExclAt {Regs : Type} (rb : Regs) (ea : BitVec 64) (sz : Nat) :
    FragOomNeutral (fragRegsExclAtCore rb ea sz) := {}
instance instFragOomNeutral_zvaGranule {Regs : Type} (g : AsmCore.CacheLineSize) :
    FragOomNeutral (fragZvaGranuleCore (Regs := Regs) g) := {}
instance instFragOomNeutral_cacheLine {Regs : Type} (c : AsmCore.CacheLineSize) :
    FragOomNeutral (fragCacheLineCore (Regs := Regs) c) := {}
instance instFragOomNeutral_cpuBits {Regs : Type} (b : BitVec 64) :
    FragOomNeutral (fragCpuBitsCore (Regs := Regs) b) := {}
instance instFragOomNeutral_tpidr {Regs : Type} (dq : Iris.DFrac) (v : BitVec 64) :
    FragOomNeutral (fragTpidrCore (Regs := Regs) dq v) := {}
instance instFragOomNeutral_ptsTo {Regs : Type} (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    FragOomNeutral (fragPtsToCore (Regs := Regs) addr dq bs) := {}
instance instFragOomNeutral_ptsToUninit {Regs : Type} (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragPtsToUninitCore (Regs := Regs) addr len) := {}
instance instFragOomNeutral_protNone {Regs : Type} (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragProtNoneCore (Regs := Regs) addr len) := {}
instance instFragOomNeutral_lazyFree {Regs : Type} (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragLazyFreeCore (Regs := Regs) addr len) := {}
instance instFragOomNeutral_codeAt {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8)) :
    FragOomNeutral (fragCodeAtCore (Regs := Regs) addr bs) := {}
instance instFragOomNeutral_rxStage {Regs : Type} (rank : Nat) (addr : BitVec 64) (bs : List (BitVec 8)) :
    FragOomNeutral (fragRxStageCore (Regs := Regs) rank addr bs) := {}
instance instFragOomNeutral_anonRange {Regs : Type} (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragAnonRangeCore (Regs := Regs) addr len) := {}
instance instFragOomNeutral_mappedPageTok {Regs : Type} (p : Nat) :
    FragOomNeutral (fragMappedPageTokCore (Regs := Regs) p) := {}
instance instFragOomNeutral_mappedPageRange {Regs : Type} (basePage count : Nat) :
    FragOomNeutral (fragMappedPageRangeCore (Regs := Regs) basePage count) := {}
instance instFragOomNeutral_brk {Regs : Type} (bs bc : BitVec 64) :
    FragOomNeutral (fragBrkCore (Regs := Regs) bs bc) := {}
instance instFragOomNeutral_fdOwn {Regs : Type} (fd : BitVec 64) (dq : Iris.DFrac) (e : FdEntry) :
    FragOomNeutral (fragFdOwnCore (Regs := Regs) fd dq e) := {}
instance instFragOomNeutral_fdCredit {Regs : Type} (k : Nat) :
    FragOomNeutral (fragFdCreditCore (Regs := Regs) k) := {}
instance instFragOomNeutral_stdin {Regs : Type} (bs : List (BitVec 8)) :
    FragOomNeutral (fragStdinCore (Regs := Regs) bs) := {}
instance instFragOomNeutral_stdinInteractive {Regs : Type} (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8))) :
    FragOomNeutral (fragStdinInteractiveCore (Regs := Regs) pos avail queue kIn kOut kErr closed allBytes) := {}
instance instFragOomNeutral_stdout {Regs : Type} (bs : List (BitVec 8)) :
    FragOomNeutral (fragStdoutCore (Regs := Regs) bs) := {}
instance instFragOomNeutral_stderr {Regs : Type} (bs : List (BitVec 8)) :
    FragOomNeutral (fragStderrCore (Regs := Regs) bs) := {}
instance instFragOomNeutral_channelTrace {Regs : Type} (evs : List StdioChannelEvent) :
    FragOomNeutral (fragChannelTraceCore (Regs := Regs) evs) := {}
instance instFragOomNeutral_fsEntries {Regs : Type} (dq : Iris.DFrac) (e : FsPath → Option FsEntry) :
    FragOomNeutral (fragFsEntriesCore (Regs := Regs) dq e) := {}
instance instFragOomNeutral_fsTree {Regs : Type} (dq : Iris.DFrac) (t : FsTree) :
    FragOomNeutral (fragFsTreeCore (Regs := Regs) dq t) := {}
instance instFragOomNeutral_sigActions {Regs : Type} (a : BitVec 32 → SigAction) :
    FragOomNeutral (fragSigActionsCore (Regs := Regs) a) := {}
instance instFragOomNeutral_sigAltStack {Regs : Type} (s : SigAltStack) :
    FragOomNeutral (fragSigAltStackCore (Regs := Regs) s) := {}
instance instFragOomNeutral_sigMask {Regs : Type} (m : BitVec 64) :
    FragOomNeutral (fragSigMaskCore (Regs := Regs) m) := {}
instance instFragOomNeutral_sigPending {Regs : Type} (p : BitVec 64) :
    FragOomNeutral (fragSigPendingCore (Regs := Regs) p) := {}
instance instFragOomNeutral_exclFuel {Regs : Type} (k : Nat) :
    FragOomNeutral (fragExclFuelCore (Regs := Regs) k) := {}

/-! ## 5. Generic Linux Machine View Relation (`LinuxCpuView`, `MachineViewRelCore`) -/

/-- Minimal ISA-to-Linux state projection needed to instantiate `MachineRelPropCore`,
    `MachineViewRelCore`, and `WorldURCore` for any concrete Linux user-space ISA backend. -/
structure LinuxCpuView (State Regs : Type) where
  vaCfg          : VaSlotConfig
  stateRegs      : State → Regs
  stateTpidr     : State → BitVec 64
  stateMem       : State → Memory
  stateOs        : State → LinuxOsState
  stateStatus    : State → ExecStatus
  stateExclFails  : State → List Bool := fun _ => []
  stateIcacheRank : State → BitVec 64 → Nat := fun _ _ => 5
  stateExclMon    : State → Option (BitVec 64 × Nat) := fun _ => none
  stateZvaGranule : State → AsmCore.CacheLineSize := fun _ => .b64
  stateCacheLine  : State → AsmCore.CacheLineSize := fun _ => .b64
  stateCpuBits    : State → BitVec 64 := fun _ => 0#64
  /-- Optional architecture-specific state invariant threaded through `MachineViewRelCore`
      (for example `EL0` control-register pins such as `s.fpcr = 0#32`). -/
  stateInv       : State → Prop := fun _ => True
  initState      : State
  initState_va   : UserVaMappedCore vaCfg.vaLimit (stateMem initState)
  initState_sig  : SigStateInvCore (stateOs initState)
  initState_inv  : stateInv initState := by trivial

/-- Architecture-parameterized I-cache coherency relation for frozen executable bytes:
    - Every `codeMem` byte requires `5 ≤ V.stateIcacheRank s a` (fully synced; always `5 ≤ 5` on
      coherent architectures such as x86-64, and `s.icache a = .synced` on AArch64).
    - Every `rxStage` byte records frozen `Perm.rx` non-lazy-free byte value agreement together
      with a monotonic lower bound `r.2.val ≤ V.stateIcacheRank s a` on the architectural
      I-cache synchronization stage. -/
@[expose] def IcacheRelCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (s : State) (f : MachineFragCore Regs LinuxUR) : Prop :=
  (∀ a ag, f.codeMem a = some ag → 5 ≤ V.stateIcacheRank s a) ∧
  (∀ a r, f.rxStage a = some r →
    ∃ b : BitVec 8,
      r.1 = Iris.toAgree ⟨b⟩ ∧
      (V.stateMem s).perm a = some Perm.rx ∧
      (V.stateMem s).isLazyFree a = false ∧
      (V.stateMem s).read8 a = b ∧
      r.2.val ≤ V.stateIcacheRank s a)

theorem icacheRelCore_unit {State Regs : Type} (V : LinuxCpuView State Regs) (s : State) :
    IcacheRelCore V s ({} : MachineFragCore Regs LinuxUR) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem icacheRelCore_valid {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    (h : IcacheRelCore V s f) : ∀ a, ✓ f.rxStage a := by
  intro a
  cases hr : f.rxStage a with
  | none => trivial
  | some r =>
    obtain ⟨b, hag, _, _, _, _⟩ := h.2 a r hr
    exact ⟨by rw [hag]; exact Iris.Agree.toAgree_valid, trivial⟩

theorem icacheRelCore_mono_left {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {b1 b2 : MachineFragCore Regs LinuxUR}
    (h : IcacheRelCore V s (b1 • b2)) : IcacheRelCore V s b1 := by
  refine ⟨fun a ag h1 => ?_, fun a r h1 => ?_⟩
  · cases h2 : b2.codeMem a with
    | none =>
      have htot : (b1 • b2).codeMem a = some ag := by
        change b1.codeMem a • b2.codeMem a = some ag; rw [h1, h2]; rfl
      exact h.1 a ag htot
    | some ag2 =>
      have htot : (b1 • b2).codeMem a = some (ag • ag2) := by
        change b1.codeMem a • b2.codeMem a = some (ag • ag2); rw [h1, h2]; rfl
      exact h.1 a (ag • ag2) htot
  · cases h2 : b2.rxStage a with
    | none =>
      have htot : (b1 • b2).rxStage a = some r := by
        change b1.rxStage a • b2.rxStage a = some r; rw [h1, h2]; rfl
      exact h.2 a r htot
    | some r2 =>
      have htot : (b1 • b2).rxStage a = some (r • r2) := by
        change b1.rxStage a • b2.rxStage a = some (r • r2); rw [h1, h2]; rfl
      obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := h.2 a (r • r2) htot
      refine ⟨b, agree_eq_of_op_eq_toAgree hag, hperm, hlf, hrd, ?_⟩
      exact Nat.le_trans (Nat.le_max_left r.2.val r2.2.val) hrank

/-- `FdsRel` depends only on the six filesystem fields of `LinuxUR` (`fdCredit`, `stdin`,
    `stdout`, `stderr`, `fsEntries`, `fds`). -/
theorem fdsRel_of_fs_fields_eq {fs : FsState} {f1 f2 : LinuxUR}
    (hfc : f1.fdCredit = f2.fdCredit) (hsi : f1.stdin = f2.stdin)
    (hso : f1.stdout = f2.stdout) (hse : f1.stderr = f2.stderr)
    (hfe : f1.fsEntries = f2.fsEntries) (hfds : f1.fds = f2.fds)
    (h : FdsRel fs f1) : FdsRel fs f2 := by
  refine ⟨fun h2 => h.1 ?_, fun fd x hx => h.2 fd x (by rw [hfds]; exact hx)⟩
  unfold LinuxUR.hasFsRes at h2 ⊢
  rw [hfc, hsi, hso, hse, hfe, hfds]
  exact h2

/-- `FdsRel` is invariant under left-combining a `LinuxUR` carrying no filesystem resources. -/
theorem fdsRel_op_left_no_fs {fs : FsState} {f0 f : LinuxUR}
    (hfc : f0.fdCredit = ⟨0⟩) (hsi : f0.stdin = none) (hso : f0.stdout = none)
    (hse : f0.stderr = none) (hfe : f0.fsEntries = none) (hfds : f0.fds = fun _ => none)
    (h : FdsRel fs f) : FdsRel fs (f0 • f) := by
  apply fdsRel_of_fs_fields_eq (f1 := f) (f2 := f0 • f)
  · change f.fdCredit = NatAdd.mk (f0.fdCredit.val + f.fdCredit.val)
    rw [hfc]; simp
  · change f.stdin = f0.stdin • f.stdin; rw [hsi]; cases f.stdin <;> rfl
  · change f.stdout = f0.stdout • f.stdout; rw [hso]; cases f.stdout <;> rfl
  · change f.stderr = f0.stderr • f.stderr; rw [hse]; cases f.stderr <;> rfl
  · change f.fsEntries = f0.fsEntries • f.fsEntries; rw [hfe]; cases f.fsEntries <;> rfl
  · funext k; change f.fds k = f0.fds k • f.fds k; rw [hfds]; cases f.fds k <;> rfl
  · exact h

/-- `FdsRel` is invariant under right-combining a `LinuxUR` carrying no filesystem resources. -/
theorem fdsRel_op_right_no_fs {fs : FsState} {f f0 : LinuxUR}
    (hfc : f0.fdCredit = ⟨0⟩) (hsi : f0.stdin = none) (hso : f0.stdout = none)
    (hse : f0.stderr = none) (hfe : f0.fsEntries = none) (hfds : f0.fds = fun _ => none)
    (h : FdsRel fs f) : FdsRel fs (f • f0) := by
  rw [Iris.ORA.comm]
  exact fdsRel_op_left_no_fs hfc hsi hso hse hfe hfds h

/-- Generic OOM-mode-parameterized authoritative-fragment relation between a Linux user-space state
    `s : State` (viewed through `V : LinuxCpuView State Regs`), `allowOom : Bool`, and
    `MachineFragCore Regs LinuxUR`. -/
@[expose] def MachineRelPropOomCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (allowOom : Bool) (s : State) (f : MachineFragCore Regs LinuxUR) : Prop :=
  ExclOptRel (fun rb => V.stateRegs s = rb) f.regs ∧
  DfracAgreeOptRel (V.stateTpidr s) f.tpidr ∧
  (∀ a c, f.dataMem a = some c → DataCellRel (V.stateMem s) a c) ∧
  (∀ a ag, f.codeMem a = some ag →
    ∃ b : BitVec 8,
      ag = Iris.toAgree ⟨b⟩ ∧
      (V.stateMem s).perm a = some Perm.rx ∧
      (V.stateMem s).isLazyFree a = false ∧
      (V.stateMem s).read8 a = b) ∧
  (∀ a ag, f.anonMem a = some ag →
    ag = Iris.toAgree ⟨true⟩ ∧
      (((V.stateMem s).perm a).mapped = true → (V.stateMem s).isAnon a = true) ∧
      (V.stateOs s).isStackByte a = false) ∧
  ExclOptRel (fun p => (V.stateOs s).brkStart = p.1 ∧ (V.stateOs s).brk = p.2) f.brk ∧
  (if allowOom then True else f.physBudget.val ≤ (V.stateOs s).physMemAvail) ∧
  FdsRel (V.stateOs s).fs f.os ∧
  (f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs) ∧
  ExclOptRel (StdinViewRel (V.stateOs s) f.stdout) f.stdin ∧
  ExclOptRel (StdoutViewRel (V.stateOs s) f.stderr) f.stdout ∧
  ExclOptRel (StderrViewRel (V.stateOs s)) f.stderr ∧
  DfracAgreePredOptRel (FsViewRel (V.stateOs s)) f.fsEntries ∧
  (if allowOom then VaSlotsRelOomCore V.vaCfg (V.stateMem s) f.vaSlots
   else VaSlotsRelCore V.vaCfg (V.stateMem s) f.vaSlots) ∧
  ExclOptRel (fun acts => (V.stateOs s).sigActions = acts) f.sigActions ∧
  ExclOptRel (fun sas => (V.stateOs s).sigAltStack = sas) f.sigAltStack ∧
  (∀ k, f.exclBound.bound = some k → (V.stateExclFails s).length ≤ k) ∧
  ExclOptRel (fun mask => (V.stateOs s).sigMask = mask) f.sigMask ∧
  ExclOptRel (fun pend => (V.stateOs s).sigPending = pend) f.sigPending ∧
  (∀ ag, f.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk allowOom)) ∧
  IcacheRelCore V s f ∧
  (∀ p : Nat, MappedPageOptRel (V.stateMem s) p (f.mappedPages p))

/-- Strict (`allowOom = false`) authoritative-fragment relation between a Linux user-space state
    `s : State` and `MachineFragCore Regs LinuxUR`. -/
abbrev MachineRelPropCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (s : State) (f : MachineFragCore Regs LinuxUR) : Prop :=
  MachineRelPropOomCore V false s f

/-- Decomposition of `MachineRelPropOomCore` into CPU-only clauses plus `LinuxMemRelOom`. -/
theorem machineRelPropOomCore_iff_linux {State Regs : Type} (V : LinuxCpuView State Regs)
    (allowOom : Bool) (s : State) (f : MachineFragCore Regs LinuxUR) :
    MachineRelPropOomCore V allowOom s f ↔
      ExclOptRel (fun rb => V.stateRegs s = rb) f.regs ∧
      DfracAgreeOptRel (V.stateTpidr s) f.tpidr ∧
      (∀ k, f.exclBound.bound = some k → (V.stateExclFails s).length ≤ k) ∧
      IcacheRelCore V s f ∧
      LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s) (toLinuxCore f) := by
  unfold MachineRelPropOomCore LinuxMemRelOom toLinuxCore
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    exact ⟨h1, h2, h17, h21, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h19, h20, h22⟩
  · rintro ⟨h1, h2, h17, h21, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h19, h20, h22⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

/-- Decomposition of `MachineRelPropCore` into CPU-only clauses plus `LinuxMemRel`. -/
theorem machineRelPropCore_iff_linux {State Regs : Type} (V : LinuxCpuView State Regs)
    (s : State) (f : MachineFragCore Regs LinuxUR) :
    MachineRelPropCore V s f ↔
      ExclOptRel (fun rb => V.stateRegs s = rb) f.regs ∧
      DfracAgreeOptRel (V.stateTpidr s) f.tpidr ∧
      (∀ k, f.exclBound.bound = some k → (V.stateExclFails s).length ≤ k) ∧
      IcacheRelCore V s f ∧
      LinuxMemRel V.vaCfg (V.stateMem s) (V.stateOs s) (toLinuxCore f) :=
  machineRelPropOomCore_iff_linux V false s f

/-- Authoritative-fragment relation for the single-thread exclusive-monitor reservation token:
    `none` = unowned (`True`), `some (.excl ⟨none⟩)` = exclusively owned in arbitrary state (`True`),
    `some (.excl ⟨some b⟩)` = exclusively owned with known monitor state `mon = b`,
    `some .invalid` = `False`. -/
@[expose] def ExclMonOptRel (mon : Bool) :
    Option (Iris.Excl (DiscreteVal (Option Bool))) → Prop
  | none => True
  | some (.excl ⟨none⟩) => True
  | some (.excl ⟨some b⟩) => mon = b
  | some .invalid => False

theorem exclMonOptRel_valid {mon : Bool} {x : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonOptRel mon x) : ✓ x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

theorem exclMonOptRel_mono_left {mon : Bool}
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonOptRel mon (a • b)) : ExclMonOptRel mon a := by
  cases a with
  | none => trivial
  | some ea =>
    cases b with
    | none => exact h
    | some eb =>
      change ExclMonOptRel mon (some Iris.Excl.invalid) at h
      exact False.elim h

theorem exclMonOptRel_op_some_frame_none {mon : Bool}
    {x : Option Bool} {bf : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonOptRel mon (some (Iris.Excl.excl ⟨x⟩) • bf)) :
    bf = none ∧ ExclMonOptRel mon (some (Iris.Excl.excl ⟨x⟩)) := by
  cases bf with
  | none => exact ⟨rfl, h⟩
  | some _ =>
    change ExclMonOptRel mon (some Iris.Excl.invalid) at h
    exact False.elim h

/-- Authoritative-fragment relation for exact local exclusive-monitor `(addr, size)` ownership. -/
@[expose] def ExclMonAddrRel (sMon : Option (BitVec 64 × Nat)) :
    Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) → Prop
  | none => True
  | some (.excl ⟨none⟩) => True
  | some (.excl ⟨some p⟩) => sMon = some p
  | some .invalid => False

theorem exclMonAddrRel_valid {sMon : Option (BitVec 64 × Nat)}
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRel sMon x) : ✓ x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

theorem exclMonAddrRel_mono_left {sMon : Option (BitVec 64 × Nat)}
    {a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRel sMon (a • b)) : ExclMonAddrRel sMon a := by
  cases a with
  | none => trivial
  | some ea =>
    cases b with
    | none => exact h
    | some _ =>
      change ExclMonAddrRel sMon (some Iris.Excl.invalid) at h
      exact False.elim h

theorem exclMonAddrRel_op_some_frame_none {sMon : Option (BitVec 64 × Nat)}
    {x : Option (BitVec 64 × Nat)} {bf : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRel sMon (some (Iris.Excl.excl ⟨x⟩) • bf)) :
    bf = none ∧ ExclMonAddrRel sMon (some (Iris.Excl.excl ⟨x⟩)) := by
  cases bf with
  | none => exact ⟨rfl, h⟩
  | some _ =>
    change ExclMonAddrRel sMon (some Iris.Excl.invalid) at h
    exact False.elim h

/-- Authoritative-fragment relation for `HwMonFrag` (exact `exclMon` + persistent `zvaGranule`,
    `cacheLine`, and `cpuBits` agreement). -/
@[expose] def HwMonRel {State Regs : Type} (V : LinuxCpuView State Regs)
    (s : State) (h : HwMonFrag) : Prop :=
  ExclMonAddrRel (V.stateExclMon s) h.exclMonAddr ∧
  (∀ ag, h.zvaGranule = some ag → ag = Iris.toAgree ⟨V.stateZvaGranule s⟩) ∧
  (∀ ag, h.cacheLine = some ag → ag = Iris.toAgree ⟨V.stateCacheLine s⟩) ∧
  (∀ ag, h.cpuBits = some ag → ag = Iris.toAgree ⟨V.stateCpuBits s⟩)

theorem hwMonRel_valid {State Regs : Type} (V : LinuxCpuView State Regs) {s : State} {h : HwMonFrag}
    (hr : HwMonRel V s h) : ✓ h := by
  refine ⟨exclMonAddrRel_valid hr.1, ?_, ?_, ?_⟩
  · cases hz : h.zvaGranule with
    | none => trivial
    | some ag => rw [hr.2.1 ag hz]; exact Iris.Agree.toAgree_valid
  · cases hc : h.cacheLine with
    | none => trivial
    | some ag => rw [hr.2.2.1 ag hc]; exact Iris.Agree.toAgree_valid
  · cases hb : h.cpuBits with
    | none => trivial
    | some ag => rw [hr.2.2.2 ag hb]; exact Iris.Agree.toAgree_valid

theorem hwMonRel_mono_left {State Regs : Type} (V : LinuxCpuView State Regs) {s : State}
    {a b : HwMonFrag} (hr : HwMonRel V s (a • b)) : HwMonRel V s a := by
  refine ⟨exclMonAddrRel_mono_left hr.1, ?_, ?_, ?_⟩
  · intro ag hag
    cases h2 : b.zvaGranule with
    | none =>
      have htot : (a • b).zvaGranule = some ag := by
        change a.zvaGranule • b.zvaGranule = some ag; rw [hag, h2]; rfl
      exact hr.2.1 ag htot
    | some ag2 =>
      have htot : (a • b).zvaGranule = some (ag • ag2) := by
        change a.zvaGranule • b.zvaGranule = some (ag • ag2); rw [hag, h2]; rfl
      exact agree_eq_of_op_eq_toAgree (hr.2.1 (ag • ag2) htot)
  · intro ag hag
    cases h2 : b.cacheLine with
    | none =>
      have htot : (a • b).cacheLine = some ag := by
        change a.cacheLine • b.cacheLine = some ag; rw [hag, h2]; rfl
      exact hr.2.2.1 ag htot
    | some ag2 =>
      have htot : (a • b).cacheLine = some (ag • ag2) := by
        change a.cacheLine • b.cacheLine = some (ag • ag2); rw [hag, h2]; rfl
      exact agree_eq_of_op_eq_toAgree (hr.2.2.1 (ag • ag2) htot)
  · intro ag hag
    cases h2 : b.cpuBits with
    | none =>
      have htot : (a • b).cpuBits = some ag := by
        change a.cpuBits • b.cpuBits = some ag; rw [hag, h2]; rfl
      exact hr.2.2.2 ag htot
    | some ag2 =>
      have htot : (a • b).cpuBits = some (ag • ag2) := by
        change a.cpuBits • b.cpuBits = some (ag • ag2); rw [hag, h2]; rfl
      exact agree_eq_of_op_eq_toAgree (hr.2.2.2 (ag • ag2) htot)

theorem hwMonRel_unit {State Regs : Type} (V : LinuxCpuView State Regs) (s : State) :
    HwMonRel V s {} :=
  ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem machineRelPropOomCore_valid_parts {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR}
    (h : MachineRelPropOomCore V allowOom s f) :
    ✓ f.regs ∧ ✓ f.tpidr ∧ (∀ a, ✓ f.dataMem a) ∧ (∀ a, ✓ f.codeMem a) ∧ ✓ f.os ∧
      (∀ a, ✓ f.rxStage a) := by
  obtain ⟨hregs, htpidr, _, hic, hlin⟩ := (machineRelPropOomCore_iff_linux V allowOom s f).mp h
  have hvLin := linuxMemRelOom_valid hlin
  exact ⟨exclOptRel_valid hregs, dfracAgreeOptRel_valid htpidr, hvLin.1, hvLin.2.1, hvLin.2.2,
    icacheRelCore_valid V hic⟩

theorem machineRelPropOomCore_valid {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR}
    (h : MachineRelPropOomCore V allowOom s f)
    (hmon : ✓ f.exclMon := by trivial)
    (hhw : ✓ f.hwMon := by first | assumption | trivial) : ✓ f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := machineRelPropOomCore_valid_parts V h
  exact ⟨h1, h2, h3, h4, h5, hmon, h6, hhw⟩

theorem machineRelPropCore_valid {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    (h : MachineRelPropCore V s f)
    (hmon : ✓ f.exclMon := by trivial)
    (hhw : ✓ f.hwMon := by first | assumption | trivial) : ✓ f :=
  machineRelPropOomCore_valid V h hmon hhw

theorem machineRelPropCore_to_oom_true {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {f : MachineFragCore Regs LinuxUR}
    (hstrict : MachineRelPropCore V s f) (hnone : f.oomMode = none) :
    MachineRelPropOomCore V true s f := by
  rcases hstrict with ⟨hr, htp, hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, hvas, hsa, hsas, hex, hsm, hsp, _, hic⟩
  exact ⟨hr, htp, hd, hc, ha, hbrk, trivial, hfds, hfdc, hsi, hso, hse, hfs,
    vaSlotsRelCore_to_oom hvas, hsa, hsas, hex, hsm, hsp,
    (fun ag hag => by rw [hnone] at hag; exact nomatch hag), hic⟩

theorem machineRelPropOomCore_mono {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {b1 b2 : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropOomCore V allowOom s b1) (hinc : b2 ≼ b1) :
    MachineRelPropOomCore V allowOom s b2 := by
  rcases hinc with ⟨bf, rfl⟩
  obtain ⟨hregs, htpidr, hexcl, hic, hlin⟩ := (machineRelPropOomCore_iff_linux V allowOom s (b2 • bf)).mp hrel
  rw [machineRelPropOomCore_iff_linux]
  refine ⟨exclOptRel_mono_left hregs, dfracAgreeOptRel_mono_left htpidr, ?_,
    icacheRelCore_mono_left V hic,
    linuxMemRelOom_mono_left (by simpa only [toLinuxCore_op] using hlin)⟩
  intro k hk
  have hcomb : (b2.exclBound • bf.exclBound).bound = ExclBound.opOpt b2.exclBound.bound bf.exclBound.bound := rfl
  cases hbfx : bf.exclBound.bound with
  | none =>
    rw [hk, hbfx] at hcomb
    exact hexcl k hcomb
  | some k2 =>
    rw [hk, hbfx] at hcomb
    have hmin := hexcl (Nat.min k k2) hcomb
    exact Nat.le_trans hmin (Nat.min_le_left k k2)

theorem machineRelPropCore_mono {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {b1 b2 : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropCore V s b1) (hinc : b2 ≼ b1) : MachineRelPropCore V s b2 :=
  machineRelPropOomCore_mono V hrel hinc

/-- Erase `physBudget`, `vaSlots`, and `oomMode` on a `MachineFragCore Regs LinuxUR`. -/
@[expose] def MachineFragCore.stripOom {Regs : Type} (f : MachineFragCore Regs LinuxUR) :
    MachineFragCore Regs LinuxUR :=
  { f with os := { f.os with physBudget := ⟨0⟩, vaSlots := {}, oomMode := none } }

theorem machineRelPropOomCore_stripOom {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s : State} {f : MachineFragCore Regs LinuxUR}
    (h : MachineRelPropOomCore V allowOom s f) :
    MachineRelPropCore V s f.stripOom := by
  obtain ⟨hregs, htpidr, hexcl, hic, hlin⟩ := (machineRelPropOomCore_iff_linux V allowOom s f).mp h
  rw [machineRelPropCore_iff_linux]
  exact ⟨hregs, htpidr, hexcl, hic, linuxMemRelOom_stripOom hlin⟩

/-- Lift a strict `MachineRelPropCore` frame-preserving update whose pre/post fragments carry no
    `physBudget`, `vaSlots`, or `oomMode` (and whose memory transition preserves unmapped cells)
    to `MachineRelPropOomCore V allowOom`. -/
theorem machineRelPropOomCore_of_strict_upd {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s s' : State} {b b' : MachineFragCore Regs LinuxUR}
    (hb_phys : b.physBudget = ⟨0⟩) (hb_va : b.vaSlots = {}) (hb_oom : b.oomMode = none)
    (hb'_va : b'.vaSlots = {}) (hb'_oom : b'.oomMode = none)
    (hperm : ∀ a, (V.stateMem s).perm a = none → (V.stateMem s').perm a = none)
    (hupd : ∀ bf, MachineRelPropCore V s (b • bf) → MachineRelPropCore V s' (b' • bf))
    {bf : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropOomCore V allowOom s (b • bf)) :
    MachineRelPropOomCore V allowOom s' (b' • bf) := by
  cases allowOom with
  | false => exact hupd bf hrel
  | true =>
    have hb_strip : (b • bf).stripOom = b • bf.stripOom :=
      MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl
        (by change NatAdd.mk 0 = Iris.ORA.op b.physBudget (NatAdd.mk 0); rw [hb_phys]; rfl)
        rfl rfl rfl rfl rfl rfl
        (by change ({} : VaAccount) = Iris.ORA.op b.vaSlots ({} : VaAccount); rw [hb_va]; exact (Iris.UORA.unit_left_id).symm)
        rfl rfl rfl rfl rfl
        (by change (none : Option (Iris.Agree (DiscreteVal Bool))) = Iris.ORA.op b.oomMode none; rw [hb_oom]; rfl)
    have hstrict_in : MachineRelPropCore V s (b • bf.stripOom) := by
      rw [← hb_strip]; exact machineRelPropOomCore_stripOom V hrel
    have hstrict_out := hupd bf.stripOom hstrict_in
    obtain ⟨hregs, htpidr, hexcl, hic_out, hlin_out⟩ := (machineRelPropCore_iff_linux V s' (b' • bf.stripOom)).mp hstrict_out
    obtain ⟨_, _, _, _, hlin_in⟩ := (machineRelPropOomCore_iff_linux V true s (b • bf)).mp hrel
    rw [machineRelPropOomCore_iff_linux]
    refine ⟨hregs, htpidr, hexcl, hic_out, ?_⟩
    have hva_in : VaSlotsRelOomCore V.vaCfg (V.stateMem s) bf.vaSlots := by
      have h := hlin_in.2.2.2.2.2.2.2.2.2.2.2.1
      change VaSlotsRelOomCore V.vaCfg (V.stateMem s) (b.vaSlots • bf.vaSlots) at h
      rw [hb_va] at h
      rwa [show ({} : VaAccount) • bf.vaSlots = bf.vaSlots from Iris.UORA.unit_left_id] at h
    have hoom_in : ∀ ag, bf.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true) := by
      intro ag hag
      exact hlin_in.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ag
        (by change b.oomMode • bf.oomMode = some ag; rw [hb_oom, hag]; rfl)
    rcases hlin_out with ⟨hdata, hcode, hanon, hbrk, _, hfds, hfdC, hstdin, hstdout, hstderr,
      hfs, _, hsigA, hsigAlt, hsigM, hsigP, _, hmp⟩
    refine ⟨hdata, hcode, hanon, hbrk, trivial, hfds, hfdC, hstdin, hstdout, hstderr, hfs, ?_,
      hsigA, hsigAlt, hsigM, hsigP, (fun ag hag => ?_), hmp⟩
    · change VaSlotsRelOomCore V.vaCfg (V.stateMem s') (b'.vaSlots • bf.vaSlots)
      rw [hb'_va, show ({} : VaAccount) • bf.vaSlots = bf.vaSlots from Iris.UORA.unit_left_id]
      exact vaSlotsRelOomCore_mono_perm hva_in hperm
    · change b'.oomMode • bf.oomMode = some ag at hag
      rw [hb'_oom] at hag
      exact hoom_in ag hag

/-- Lift an architecture-neutral `LinuxMemRelOom V.vaCfg allowOom` frame-preserving update to
    `MachineRelPropOomCore V allowOom` with updated registers and preserved thread-pointer /
    `exclFails` / I-cache coherency. -/
theorem machineRelPropOomCore_upd_linux {State Regs : Type} (V : LinuxCpuView State Regs)
    {allowOom : Bool} {s s' : State} {rb rb' : Regs} {fPre fPost : LinuxMemFrag}
    (hregs' : V.stateRegs s' = rb')
    (htpidr : V.stateTpidr s' = V.stateTpidr s)
    (hexcl : V.stateExclFails s' = V.stateExclFails s)
    (hupd : ∀ lbf : LinuxMemFrag,
      LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s) (fPre • lbf) →
      LinuxMemRelOom V.vaCfg allowOom (V.stateMem s') (V.stateOs s') (fPost • lbf))
    (hicache : ∀ a, V.stateIcacheRank s a ≤ V.stateIcacheRank s' a := by
      intro _; exact Nat.le_refl _)
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag →
      fPre.codeMem a = some ag ∨ 5 ≤ V.stateIcacheRank s' a := by
      intro _ _ _; exact Or.inr (Nat.le_refl 5)) :
    ∀ bf : MachineFragCore Regs LinuxUR,
      MachineRelPropOomCore V allowOom s ((fragRegsCore rb • ofLinuxCore fPre) • bf) →
      MachineRelPropOomCore V allowOom s' ((fragRegsCore rb' • ofLinuxCore fPost) • bf) := by
  intro bf hrel
  rw [machineRelPropOomCore_iff_linux] at hrel ⊢
  rcases hrel with ⟨hregs, htpidrRel, hexclRel, hicRel, hlin⟩
  have hlin_in : LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s)
      (fPre • toLinuxCore bf) := by
    simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore] at hlin
    have hfr : toLinuxCore (fragRegsCore rb) = {} := rfl
    rwa [hfr, LinuxMemFrag.empty_op] at hlin
  have hlin_out : LinuxMemRelOom V.vaCfg allowOom (V.stateMem s') (V.stateOs s')
      (fPost • toLinuxCore bf) := hupd (toLinuxCore bf) hlin_in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel (fun r => V.stateRegs s = r)
      ((some (.excl ⟨rb⟩) : Option (Iris.Excl (DiscreteVal Regs))) • bf.regs) at hregs
    cases hbf : bf.regs with
    | none =>
      change ExclOptRel (fun r => V.stateRegs s' = r)
        ((some (.excl ⟨rb'⟩) : Option (Iris.Excl (DiscreteVal Regs))) • bf.regs)
      rw [hbf]
      exact hregs'
    | some e =>
      rw [hbf] at hregs
      cases e <;> exact False.elim hregs
  · rw [htpidr]; exact htpidrRel
  · rw [hexcl]; exact hexclRel
  · refine ⟨fun a ag hag => ?_, fun a r hr => ?_⟩
    · change ((none : Option CodeCellUR) • fPost.codeMem a) • bf.codeMem a = some ag at hag
      cases hfp : fPost.codeMem a with
      | none =>
        rw [hfp] at hag
        have hbf_c : bf.codeMem a = some ag := by
          simpa only [show (none : Option CodeCellUR) • none = none from rfl,
            show (none : Option CodeCellUR) • bf.codeMem a = bf.codeMem a from Iris.UORA.unit_left_id] using hag
        have hpre_some : ∃ ag0, ((fragRegsCore rb • ofLinuxCore fPre) • bf).codeMem a = some ag0 := by
          cases hpre_a : fPre.codeMem a with
          | none =>
            refine ⟨ag, ?_⟩
            change ((none : Option CodeCellUR) • fPre.codeMem a) • bf.codeMem a = some ag
            rw [hpre_a, hbf_c]; rfl
          | some agp =>
            refine ⟨agp • ag, ?_⟩
            change ((none : Option CodeCellUR) • fPre.codeMem a) • bf.codeMem a = some (agp • ag)
            rw [hpre_a, hbf_c]; rfl
        obtain ⟨ag0, hag0⟩ := hpre_some
        exact Nat.le_trans (hicRel.1 a ag0 hag0) (hicache a)
      | some agp =>
        rcases hcodePost a agp hfp with hpre_a | hsync
        · have hpre_some : ∃ ag0, ((fragRegsCore rb • ofLinuxCore fPre) • bf).codeMem a = some ag0 := by
            cases hbf_a : bf.codeMem a with
            | none =>
              refine ⟨agp, ?_⟩
              change ((none : Option CodeCellUR) • fPre.codeMem a) • bf.codeMem a = some agp
              rw [hpre_a, hbf_a]; rfl
            | some agb =>
              refine ⟨agp • agb, ?_⟩
              change ((none : Option CodeCellUR) • fPre.codeMem a) • bf.codeMem a = some (agp • agb)
              rw [hpre_a, hbf_a]; rfl
          obtain ⟨ag0, hag0⟩ := hpre_some
          exact Nat.le_trans (hicRel.1 a ag0 hag0) (hicache a)
        · exact hsync
    · have hbf_r : bf.rxStage a = some r := by
        change ((none : Option RxStageUR) • (none : Option RxStageUR)) • bf.rxStage a = some r at hr
        have hnone2 : ((none : Option RxStageUR) • (none : Option RxStageUR)) = none := rfl
        rw [hnone2] at hr
        have hlu : (none : Option RxStageUR) • bf.rxStage a = bf.rxStage a := Iris.UORA.unit_left_id
        rwa [hlu] at hr
      have hpre_r : ((fragRegsCore rb • ofLinuxCore fPre) • bf).rxStage a = some r := by
        change ((none : Option RxStageUR) • (none : Option RxStageUR)) • bf.rxStage a = some r
        have hnone2 : ((none : Option RxStageUR) • (none : Option RxStageUR)) = none := rfl
        rw [hnone2]
        have hlu : (none : Option RxStageUR) • bf.rxStage a = bf.rxStage a := Iris.UORA.unit_left_id
        rw [hlu, hbf_r]
      obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hicRel.2 a r hpre_r
      -- Use `hupd` with a frame carrying `LinuxMemFrag.fragCodeAt a [b]` to derive preservation of
      -- frozen `Perm.rx` byte `b` at `a` in `V.stateMem s'`.
      have hlin_code : LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s)
          (fPre • (toLinuxCore bf • LinuxMemFrag.fragCodeAt a [b])) := by
        have hassoc : fPre • (toLinuxCore bf • LinuxMemFrag.fragCodeAt a [b]) =
            (fPre • toLinuxCore bf) • LinuxMemFrag.fragCodeAt a [b] := Iris.ORA.assoc
        rw [hassoc]
        rcases hlin_in with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
        have hunit_os : ((fPre • toLinuxCore bf) • LinuxMemFrag.fragCodeAt a [b]).os =
            (fPre • toLinuxCore bf).os := by
          change Iris.ORA.op (fPre • toLinuxCore bf).os (Iris.UORA.unit : LinuxUR) = (fPre • toLinuxCore bf).os
          exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
        have hunit_data : ((fPre • toLinuxCore bf) • LinuxMemFrag.fragCodeAt a [b]).dataMem =
            (fPre • toLinuxCore bf).dataMem := by
          funext x
          change Iris.ORA.op ((fPre • toLinuxCore bf).dataMem x) (none : Option DataCellUR) =
            (fPre • toLinuxCore bf).dataMem x
          exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
        refine ⟨by rw [hunit_data]; exact h1, fun x agx hcx => ?_,
          by rw [hunit_os]; exact h3, by rw [hunit_os]; exact h4,
          by rw [hunit_os]; exact h5, by rw [hunit_os]; exact h6,
          by rw [hunit_os]; exact h7, by rw [hunit_os]; exact h8,
          by rw [hunit_os]; exact h9, by rw [hunit_os]; exact h10,
          by rw [hunit_os]; exact h11, by rw [hunit_os]; exact h12,
          by rw [hunit_os]; exact h13, by rw [hunit_os]; exact h14,
          by rw [hunit_os]; exact h15, by rw [hunit_os]; exact h16,
          by rw [hunit_os]; exact h17⟩
        change Iris.ORA.op ((fPre • toLinuxCore bf).codeMem x) ((LinuxMemFrag.fragCodeAt a [b]).codeMem x) = some agx at hcx
        by_cases hxa : x = a
        · subst hxa
          have hfa : (LinuxMemFrag.fragCodeAt x [b]).codeMem x = some (Iris.toAgree ⟨b⟩) := by
            have h1 : (1 : Nat) ≤ 2 ^ 64 := by decide
            have h0 : (x - x).toNat < 1 := by rw [BitVec.sub_self]; decide
            simp only [LinuxMemFrag.fragCodeAt, List.length_singleton, h1, h0, ↓reduceIte, ↓reduceDIte]
            congr 1; congr 1; congr 1
            have hz : (x - x).toNat = 0 := by rw [BitVec.sub_self]; rfl
            simp only [hz]; rfl
          rw [hfa] at hcx
          cases hprev : (fPre • toLinuxCore bf).codeMem x with
          | none =>
            rw [hprev] at hcx
            exact ⟨b, (Option.some.inj hcx).symm, hperm, hlf, hrd⟩
          | some ag0 =>
            rw [hprev] at hcx
            obtain ⟨b0, hag0, _, _, hrd0⟩ := h2 x ag0 hprev
            have hb0 : b0 = b := hrd0.symm.trans hrd
            subst hb0; subst hag0
            have hid : Iris.ORA.op (Iris.toAgree (DiscreteVal.mk b0)) (Iris.toAgree (DiscreteVal.mk b0)) =
                Iris.toAgree (DiscreteVal.mk b0) := Iris.Agree.idemp
            have hagx : agx = Iris.toAgree ⟨b0⟩ := by
              have h1 := Option.some.inj hcx
              rw [← h1]; exact hid
            exact ⟨b0, hagx, hperm, hlf, hrd⟩
        · have hfa : (LinuxMemFrag.fragCodeAt a [b]).codeMem x = none := by
            have hne : (x - a).toNat ≠ 0 := by
              intro hz
              apply hxa
              have h0 : x - a = 0#64 := BitVec.eq_of_toNat_eq hz
              calc x = (x - a) + a := by rw [BitVec.sub_add_cancel]
                _ = 0#64 + a := by rw [h0]
                _ = a := BitVec.zero_add a
            have h1 : (1 : Nat) ≤ 2 ^ 64 := by decide
            have hlt : ¬ (x - a).toNat < 1 := by omega
            simp only [LinuxMemFrag.fragCodeAt, List.length_singleton, h1, hlt, ↓reduceIte, ↓reduceDIte]
          rw [hfa] at hcx
          have hprev : (fPre • toLinuxCore bf).codeMem x = some agx := by
            have hru : Iris.ORA.op ((fPre • toLinuxCore bf).codeMem x) (none : Option CodeCellUR) =
                (fPre • toLinuxCore bf).codeMem x := Iris.ORA.comm.trans Iris.UORA.unit_left_id
            rwa [hru] at hcx
          exact h2 x agx hprev
      have hlin_code' := hupd (toLinuxCore bf • LinuxMemFrag.fragCodeAt a [b]) hlin_code
      have hfa : (LinuxMemFrag.fragCodeAt a [b]).codeMem a = some (Iris.toAgree ⟨b⟩) := by
        have h1 : (1 : Nat) ≤ 2 ^ 64 := by decide
        have h0 : (a - a).toNat < 1 := by rw [BitVec.sub_self]; decide
        simp only [LinuxMemFrag.fragCodeAt, List.length_singleton, h1, h0, ↓reduceIte, ↓reduceDIte]
        congr 1; congr 1; congr 1
        have hz : (a - a).toNat = 0 := by rw [BitVec.sub_self]; rfl
        simp only [hz]; rfl
      have hcode'_some : ∃ ag', (fPost • (toLinuxCore bf • LinuxMemFrag.fragCodeAt a [b])).codeMem a =
          some ag' ∧ ∃ ag_rest : CodeCellUR,
            ag' = Iris.ORA.op (Iris.toAgree ⟨b⟩) ag_rest ∨ ag' = Iris.toAgree ⟨b⟩ := by
        cases hf1 : fPost.codeMem a with
        | none =>
          cases hf2 : (toLinuxCore bf).codeMem a with
          | none =>
            refine ⟨Iris.toAgree ⟨b⟩, ?_, Iris.toAgree ⟨b⟩, Or.inr rfl⟩
            change Iris.ORA.op (fPost.codeMem a) (Iris.ORA.op ((toLinuxCore bf).codeMem a)
              ((LinuxMemFrag.fragCodeAt a [b]).codeMem a)) = some (Iris.toAgree ⟨b⟩)
            rw [hf1, hf2, hfa]; rfl
          | some ag2 =>
            refine ⟨Iris.ORA.op ag2 (Iris.toAgree ⟨b⟩), ?_, ag2, Or.inl Iris.ORA.comm⟩
            change Iris.ORA.op (fPost.codeMem a) (Iris.ORA.op ((toLinuxCore bf).codeMem a)
              ((LinuxMemFrag.fragCodeAt a [b]).codeMem a)) = some (Iris.ORA.op ag2 (Iris.toAgree ⟨b⟩))
            rw [hf1, hf2, hfa]; rfl
        | some ag1 =>
          cases hf2 : (toLinuxCore bf).codeMem a with
          | none =>
            refine ⟨Iris.ORA.op ag1 (Iris.toAgree ⟨b⟩), ?_, ag1, Or.inl Iris.ORA.comm⟩
            change Iris.ORA.op (fPost.codeMem a) (Iris.ORA.op ((toLinuxCore bf).codeMem a)
              ((LinuxMemFrag.fragCodeAt a [b]).codeMem a)) = some (Iris.ORA.op ag1 (Iris.toAgree ⟨b⟩))
            rw [hf1, hf2, hfa]; rfl
          | some ag2 =>
            refine ⟨Iris.ORA.op ag1 (Iris.ORA.op ag2 (Iris.toAgree ⟨b⟩)), ?_, Iris.ORA.op ag1 ag2,
              Or.inl (by rw [Iris.ORA.comm (x := ag2), Iris.ORA.assoc, Iris.ORA.comm (x := ag1), ← Iris.ORA.assoc])⟩
            change Iris.ORA.op (fPost.codeMem a) (Iris.ORA.op ((toLinuxCore bf).codeMem a)
              ((LinuxMemFrag.fragCodeAt a [b]).codeMem a)) = some (Iris.ORA.op ag1 (Iris.ORA.op ag2 (Iris.toAgree ⟨b⟩)))
            rw [hf1, hf2, hfa]; rfl
      obtain ⟨ag', hca', ag_rest, hshape⟩ := hcode'_some
      obtain ⟨b', hag', hperm', hlf', hrd'⟩ := hlin_code'.2.1 a ag' hca'
      have hb_eq : b = b' := by
        have htag : Iris.toAgree (DiscreteVal.mk b) = Iris.toAgree (DiscreteVal.mk b') := by
          rcases hshape with h1 | h1
          · rw [h1] at hag'; exact agree_eq_of_op_eq_toAgree hag'
          · rw [h1] at hag'; exact hag'
        have hdist : Iris.OFE.Dist 0 (Iris.toAgree (DiscreteVal.mk b)) (Iris.toAgree (DiscreteVal.mk b')) := by
          rw [htag]
        exact congrArg DiscreteVal.val (Iris.toAgree.inj hdist)
      subst hb_eq
      exact ⟨b, hag, hperm', hlf', hrd', Nat.le_trans hrank (hicache a)⟩
  · simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore]
    have hfr' : toLinuxCore (fragRegsCore rb') = {} := rfl
    rw [hfr', LinuxMemFrag.empty_op]
    exact hlin_out

/-- Lift an architecture-neutral `LinuxMemRel V.vaCfg` frame-preserving update to
    `MachineRelPropCore V` with updated registers and preserved thread-pointer / `exclFails` /
    I-cache coherency. -/
theorem machineRelPropCore_upd_linux {State Regs : Type} (V : LinuxCpuView State Regs)
    {s s' : State} {rb rb' : Regs} {fPre fPost : LinuxMemFrag}
    (hregs' : V.stateRegs s' = rb')
    (htpidr : V.stateTpidr s' = V.stateTpidr s)
    (hexcl : V.stateExclFails s' = V.stateExclFails s)
    (hupd : ∀ lbf : LinuxMemFrag,
      LinuxMemRel V.vaCfg (V.stateMem s) (V.stateOs s) (fPre • lbf) →
      LinuxMemRel V.vaCfg (V.stateMem s') (V.stateOs s') (fPost • lbf))
    (hicache : ∀ a, V.stateIcacheRank s a ≤ V.stateIcacheRank s' a := by
      intro _; exact Nat.le_refl _)
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag →
      fPre.codeMem a = some ag ∨ 5 ≤ V.stateIcacheRank s' a := by
      intro _ _ _; exact Or.inr (Nat.le_refl 5)) :
    ∀ bf : MachineFragCore Regs LinuxUR,
      MachineRelPropCore V s ((fragRegsCore rb • ofLinuxCore fPre) • bf) →
      MachineRelPropCore V s' ((fragRegsCore rb' • ofLinuxCore fPost) • bf) :=
  machineRelPropOomCore_upd_linux V (allowOom := false) hregs' htpidr hexcl hupd hicache hcodePost

/-- Step-indexed `Iris.ViewRel` combining `UserVaMappedCore`, `SigStateInvCore`, `V.stateInv`,
    `MachineRelPropOomCore`, and `ExclMonOptRel` over authoritative `(s, allowOom, mon)`. -/
@[expose] def MachineViewRelCore {State Regs : Type} (V : LinuxCpuView State Regs) :
    Iris.ViewRel (DiscreteVal (State × Bool × Bool)) (MachineFragCore Regs LinuxUR) :=
  fun _ a f =>
    UserVaMappedCore V.vaCfg.vaLimit (V.stateMem a.val.1) ∧
    SigStateInvCore (V.stateOs a.val.1) ∧
    V.stateInv a.val.1 ∧
    MachineRelPropOomCore V a.val.2.1 a.val.1 f ∧
    ExclMonOptRel a.val.2.2 f.exclMon ∧
    HwMonRel V a.val.1 f.hwMon

instance instIsViewRelMachineCore {State Regs : Type} (V : LinuxCpuView State Regs) :
    Iris.IsViewRel (MachineViewRelCore V) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      exact ⟨hrel.1, hrel.2.1, hrel.2.2.1,
        machineRelPropOomCore_mono V hrel.2.2.2.1 ⟨bf, hbf_eq⟩,
        exclMonOptRel_mono_left (hbf_eq ▸ hrel.2.2.2.2.1),
        hwMonRel_mono_left V (hbf_eq ▸ hrel.2.2.2.2.2)⟩)
    (rel_validN := fun _ a _ hrel =>
      (machineRelPropOomCore_valid V (s := a.val.1) hrel.2.2.2.1
        (exclMonOptRel_valid hrel.2.2.2.2.1)
        (hwMonRel_valid V hrel.2.2.2.2.2)).validN)
    (rel_unit := fun _ => by
      refine ⟨⟨(V.initState, false, false)⟩, V.initState_va, V.initState_sig, V.initState_inv,
        ?_, trivial, hwMonRel_unit V V.initState⟩
      change MachineRelPropCore V V.initState {}
      rw [machineRelPropCore_iff_linux]
      exact ⟨trivial, trivial, (fun _ h => nomatch h), icacheRelCore_unit V V.initState,
        linuxMemRel_unit V.vaCfg (V.stateMem V.initState) (V.stateOs V.initState)⟩)

instance instIsViewRelDiscreteMachineCore {State Regs : Type} (V : LinuxCpuView State Regs) :
    Iris.IsViewRelDiscrete (MachineViewRelCore V) where
  discrete _ _ _ h := h

/-- Authoritative-fragment machine camera parameterized by `V : LinuxCpuView State Regs`. -/
abbrev MachineURCore {State Regs : Type} (V : LinuxCpuView State Regs) : Type :=
  Iris.View (MachineViewRelCore V)

/-! ## 6. Orthogonal Stop-Predicate, Trace, & Effect Cameras (`TrackSlot`, `MemCredit`, `EffFragCore`, `StopTraceURCore`) -/

/-- Predicate on the execution trace so far (`List State`) and the current `State` for
    excused non-exit stops. -/
abbrev StopPredCore (State : Type) : Type := List State → State → Prop

/-- Exclusive-monitor-aware predicate on `(mon : Bool)`, the execution trace so far (`List State`),
    and the current `State` for excused non-exit stops. -/
abbrev StopPredMonCore (State : Type) : Type := Bool → List State → State → Prop

/-- Exclusive-or-discarded tracking slot camera (`none | own a | ignored | invalid`):
    - `.none` is the unit;
    - `.own a` grants exclusive ownership of the tracked channel value `a`;
    - `.ignored` is persistent (`CoreId`) and incompatible with `.own _`, guaranteeing that no
      frame holds `.own _` so authoritative updates proceed freely without touching this channel;
    - `.own a` transitions frame-preservingly to `.ignored` via a basic update (`|==>`). -/
inductive TrackSlot (α : Type) where
  | none
  | own (val : α)
  | ignored
  | invalid
  deriving DecidableEq, Repr, Inhabited, BEq

namespace TrackSlot

@[expose] def op {α : Type} : TrackSlot α → TrackSlot α → TrackSlot α
  | .none, x => x
  | x, .none => x
  | .ignored, .ignored => .ignored
  | _, _ => .invalid

@[expose] def core {α : Type} : TrackSlot α → TrackSlot α
  | .none => .none
  | .own _ => .none
  | .ignored => .ignored
  | .invalid => .invalid

@[expose] def ValidProp {α : Type} : TrackSlot α → Prop
  | .invalid => False
  | _ => True

@[expose] def Rel {α : Type} (P : α → Prop) : TrackSlot α → Prop
  | .none => True
  | .own a => P a
  | .ignored => True
  | .invalid => False

instance instCOFE (α : Type) : Iris.COFE (TrackSlot α) :=
  Iris.COFE.ofDiscrete (TrackSlot α)

instance instDiscrete (α : Type) : Iris.OFE.Discrete (TrackSlot α) := ⟨fun h => h⟩

instance instDiscreteE {α : Type} (x : TrackSlot α) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance instCMRA (α : Type) : Iris.CMRA (TrackSlot α) :=
  Iris.CMRA.ofDiscreteTotal
    core op ValidProp
    (fun x y z => by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y => by cases x <;> cases y <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x y h => by cases x <;> cases y <;> first | trivial | exact False.elim h)
    (fun x y => ⟨core (op x y), by cases x <;> cases y <;> rfl⟩)

instance instCMRADiscrete (α : Type) : Iris.ORA.Discrete (TrackSlot α) where
  discrete_valid h := h

instance instUCMRA (α : Type) : Iris.UCMRA (TrackSlot α) := Iris.UORA.ofUCMRAData {
  unit := .none
  unit_valid := trivial
  unit_left_id {x} := by cases x <;> rfl
  pcore_unit := rfl
}

instance instCoreIdNone (α : Type) : Iris.ORA.CoreId (TrackSlot.none : TrackSlot α) where
  core_id := rfl

instance instCoreIdIgnored (α : Type) : Iris.ORA.CoreId (TrackSlot.ignored : TrackSlot α) where
  core_id := rfl

theorem rel_mono {α : Type} {P : α → Prop} {b1 b2 : TrackSlot α}
    (h : Rel P (b1 • b2)) : Rel P b1 := by
  cases b1 <;> cases b2 <;> first | trivial | exact h | exact False.elim h

theorem rel_validN {α : Type} {P : α → Prop} {n : Nat} {x : TrackSlot α}
    (h : Rel P x) : ✓{n} x := by
  cases x <;> first | trivial | exact False.elim h

theorem op_own_frame_none {α : Type} {P : α → Prop} {a : α} {bf : TrackSlot α}
    (h : Rel P (TrackSlot.own a • bf)) : bf = .none ∧ P a := by
  cases bf with
  | none => exact ⟨rfl, h⟩
  | own _ | ignored | invalid => exact False.elim h

theorem op_ignored_frame {α : Type} {P : α → Prop} {bf : TrackSlot α}
    (h : Rel P (TrackSlot.ignored • bf)) : bf = .none ∨ bf = .ignored := by
  cases bf with
  | none => exact .inl rfl
  | ignored => exact .inr rfl
  | own _ | invalid => exact False.elim h

theorem op_ignored_preserved {α : Type} {P : α → Prop} {bf : TrackSlot α}
    (h : bf = .none ∨ bf = .ignored) : Rel P (TrackSlot.ignored • bf) := by
  rcases h with rfl | rfl <;> trivial

theorem op_own_update {α : Type} {P P' : α → Prop} {a a' : α} {bf : TrackSlot α}
    (h : Rel P (TrackSlot.own a • bf)) (hp' : P' a') :
    Rel P' (TrackSlot.own a' • bf) := by
  obtain ⟨rfl, _⟩ := op_own_frame_none h
  exact hp'

theorem op_own_to_ignored {α : Type} {P : α → Prop} {a : α} {bf : TrackSlot α}
    (h : Rel P (TrackSlot.own a • bf)) :
    Rel P (TrackSlot.ignored • bf) := by
  obtain ⟨rfl, _⟩ := op_own_frame_none h
  trivial

end TrackSlot

/-- Extended-`Nat` additive memory-access credit camera (`finite n | unbounded`):
    - `.finite a • .finite b = .finite (a + b)` (splittable additive credits with unit `.finite 0`);
    - `.unbounded` is persistent (`CoreId`) and absorbs any finite credit
      (`.unbounded = .unbounded • .finite k`), so memory-unbounded proofs discharge credit
      obligations without counting bytes. -/
inductive MemCredit where
  | finite (val : Nat)
  | unbounded
  deriving DecidableEq, Repr, Inhabited, BEq

namespace MemCredit

@[expose] def op : MemCredit → MemCredit → MemCredit
  | .finite a, .finite b => .finite (a + b)
  | _, _ => .unbounded

@[expose] def core : MemCredit → MemCredit
  | .finite _ => .finite 0
  | .unbounded => .unbounded

@[expose] def Rel (used : Nat) (cap : Option Nat) (c : MemCredit) : Prop :=
  match cap, c with
  | none, _ => True
  | some B, .finite k => used + k ≤ B
  | some _, .unbounded => False

instance instCOFE : Iris.COFE MemCredit := Iris.COFE.ofDiscrete MemCredit
instance instDiscrete : Iris.OFE.Discrete MemCredit := ⟨fun h => h⟩
instance instDiscreteE (x : MemCredit) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance instCMRA : Iris.CMRA MemCredit :=
  Iris.CMRA.ofDiscreteTotal
    core op (fun _ => True)
    (fun x y z => by cases x <;> cases y <;> cases z <;> simp [op, Nat.add_assoc])
    (fun x y => by cases x <;> cases y <;> simp [op, Nat.add_comm])
    (fun x => by cases x <;> simp [core, op])
    (fun x => by cases x <;> rfl)
    (fun _ _ h => h)
    (fun x y => ⟨core (op x y), by cases x <;> cases y <;> rfl⟩)

instance instCMRADiscrete : Iris.ORA.Discrete MemCredit where
  discrete_valid h := h

instance instUCMRA : Iris.UCMRA MemCredit := Iris.UORA.ofUCMRAData {
  unit := .finite 0
  unit_valid := trivial
  unit_left_id {x} := by
    cases x with
    | finite n => exact congrArg finite (Nat.zero_add n)
    | unbounded => rfl
  pcore_unit := rfl
}

instance instCoreIdZero : Iris.ORA.CoreId (MemCredit.finite 0) where
  core_id := rfl

instance instCoreIdUnbounded : Iris.ORA.CoreId MemCredit.unbounded where
  core_id := rfl

theorem rel_mono {used : Nat} {cap : Option Nat} {b1 b2 : MemCredit}
    (h : Rel used cap (b1 • b2)) : Rel used cap b1 := by
  cases cap with
  | none => trivial
  | some B =>
    cases b1 with
    | finite k1 =>
      cases b2 with
      | finite k2 => exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right k1 k2) used) h
      | unbounded => exact False.elim h
    | unbounded =>
      cases b2 <;> exact False.elim h

theorem rel_spend {used k : Nat} {cap : Option Nat} {bf : MemCredit}
    (h : Rel used cap (MemCredit.finite k • bf)) :
    Rel (used + k) cap (MemCredit.finite 0 • bf) := by
  cases cap with
  | none => trivial
  | some B =>
    cases bf with
    | finite f =>
      change used + (k + f) ≤ B at h
      change (used + k) + (0 + f) ≤ B
      omega
    | unbounded => exact False.elim h

theorem unbounded_op_finite (k : Nat) :
    MemCredit.unbounded = MemCredit.unbounded • MemCredit.finite k := rfl

theorem finite_add (a b : Nat) :
    MemCredit.finite (a + b) = MemCredit.finite a • MemCredit.finite b := rfl

end MemCredit

/-- Authoritative effect-trace, data-independent-timing mode (`dit`), optional memory-access
    cap, and state-trace synchronization state parameterized by the division-width tag `DivW`. -/
@[ext]
structure EffAuthCore (DivW : Type) where
  eff    : List (Effect DivW) := []
  dit    : Bool := false
  memCap : Option Nat := none
  synced : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Orthogonal effect-channel resource fragment inside `StopTraceFragURCore`:
    - `eff`: raw accumulated `List (Effect DivW)`
    - `ct`: projected constant-time trace `ctTrace? eff = some ct`
    - `sysc`: projected external syscall trace `syscallTrace eff = st`
    - `dit`: discardable-fraction data-independent-timing flag
    - `memCap`: persistent agreement on the active optional memory-access cap
    - `memCred`: splittable additive memory-access credits
    - `memSpent`: splittable additive lower-bound memory-access receipts
    - `erasedLock`: persistent lock forbidding tracked channels in erased mode
    - `synced`: persistent agreement that `eff` equals `traceEffectsCore` of the state trace. -/
@[ext]
structure EffFragCore (DivW : Type) where
  eff        : TrackSlot (List (Effect DivW)) := .none
  ct         : TrackSlot (List (Effect DivW)) := .none
  sysc       : TrackSlot (List SyscallEvent) := .none
  dit        : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) := none
  memCap     : Option (Iris.Agree (DiscreteVal (Option Nat))) := none
  memCred    : MemCredit := .finite 0
  memSpent   : NatAdd := ⟨0⟩
  erasedLock : Bool := false
  synced     : Option (Iris.Agree (DiscreteVal Bool)) := none

namespace EffFragCore

/-- Predicate characterizing effect fragments compatible with erased-effect execution
    (no owned effect/CT/syscall traces, no `dit` ownership, no `memCap` bound, and no `synced`
    agreement). -/
@[expose] def isErasedOnly {DivW : Type} (f : EffFragCore DivW) : Prop :=
  (f.eff = .none ∨ f.eff = .ignored) ∧
  (f.ct = .none ∨ f.ct = .ignored) ∧
  (f.sysc = .none ∨ f.sysc = .ignored) ∧
  f.dit = none ∧
  f.memCap = none ∧
  f.synced = none

@[expose] def opVal {DivW : Type} (a b : EffFragCore DivW) : EffFragCore DivW where
  eff        := a.eff • b.eff
  ct         := a.ct • b.ct
  sysc       := a.sysc • b.sysc
  dit        := a.dit • b.dit
  memCap     := a.memCap • b.memCap
  memCred    := a.memCred • b.memCred
  memSpent   := a.memSpent • b.memSpent
  erasedLock := a.erasedLock || b.erasedLock
  synced     := a.synced • b.synced

@[expose] def coreVal {DivW : Type} (f : EffFragCore DivW) : EffFragCore DivW where
  eff        := Iris.ORA.core f.eff
  ct         := Iris.ORA.core f.ct
  sysc       := Iris.ORA.core f.sysc
  dit        := Iris.ORA.core f.dit
  memCap     := Iris.ORA.core f.memCap
  memCred    := Iris.ORA.core f.memCred
  memSpent   := Iris.ORA.core f.memSpent
  erasedLock := f.erasedLock
  synced     := Iris.ORA.core f.synced

@[expose] def ValidProp {DivW : Type} (f : EffFragCore DivW) : Prop :=
  ✓ f.eff ∧ ✓ f.ct ∧ ✓ f.sysc ∧ ✓ f.dit ∧ ✓ f.memCap ∧ ✓ f.memCred ∧ ✓ f.memSpent ∧
  (f.erasedLock = true → f.isErasedOnly) ∧
  ✓ f.synced

private theorem trackSlot_erased_of_op {α : Type} {a b : TrackSlot α}
    (h : a • b = .none ∨ a • b = .ignored) : a = .none ∨ a = .ignored := by
  cases a with
  | none => exact Or.inl rfl
  | ignored => exact Or.inr rfl
  | own _ =>
    cases b with
    | none | own _ | ignored | invalid => rcases h with h | h <;> exact nomatch h
  | invalid =>
    cases b <;> rcases h with h | h <;> exact nomatch h

private theorem trackSlot_erased_op {α : Type} {a b : TrackSlot α}
    (ha : a = .none ∨ a = .ignored) (hb : b = .none ∨ b = .ignored) :
    a • b = .none ∨ a • b = .ignored := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem isErasedOnly_unit {DivW : Type} : ({} : EffFragCore DivW).isErasedOnly :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩

theorem isErasedOnly_op_left {DivW : Type} {a b : EffFragCore DivW}
    (h : (opVal a b).isErasedOnly) : a.isErasedOnly := by
  refine ⟨trackSlot_erased_of_op h.1, trackSlot_erased_of_op h.2.1,
    trackSlot_erased_of_op h.2.2.1, ?_, ?_, ?_⟩
  · cases ha : a.dit with
    | none => rfl
    | some _ => cases hb : b.dit <;> have hd := h.2.2.2.1 <;> rw [opVal, ha, hb] at hd <;> exact nomatch hd
  · cases ha : a.memCap with
    | none => rfl
    | some _ => cases hb : b.memCap <;> have hc := h.2.2.2.2.1 <;> rw [opVal, ha, hb] at hc <;> exact nomatch hc
  · cases ha : a.synced with
    | none => rfl
    | some _ => cases hb : b.synced <;> have hs := h.2.2.2.2.2 <;> rw [opVal, ha, hb] at hs <;> exact nomatch hs

theorem isErasedOnly_op {DivW : Type} {a b : EffFragCore DivW}
    (ha : a.isErasedOnly) (hb : b.isErasedOnly) : (opVal a b).isErasedOnly := by
  refine ⟨trackSlot_erased_op ha.1 hb.1, trackSlot_erased_op ha.2.1 hb.2.1,
    trackSlot_erased_op ha.2.2.1 hb.2.2.1, ?_, ?_, ?_⟩
  · show a.dit • b.dit = none; rw [ha.2.2.2.1, hb.2.2.2.1]; rfl
  · show a.memCap • b.memCap = none; rw [ha.2.2.2.2.1, hb.2.2.2.2.1]; rfl
  · show a.synced • b.synced = none; rw [ha.2.2.2.2.2, hb.2.2.2.2.2]; rfl

theorem isErasedOnly_valid {DivW : Type} {f : EffFragCore DivW}
    (h : f.isErasedOnly) : ValidProp f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial, fun _ => h, ?_⟩
  · rcases h.1 with he | he <;> (rw [he]; trivial)
  · rcases h.2.1 with hc | hc <;> (rw [hc]; trivial)
  · rcases h.2.2.1 with hs | hs <;> (rw [hs]; trivial)
  · rw [h.2.2.2.1]; trivial
  · rw [h.2.2.2.2.1]; trivial
  · rw [h.2.2.2.2.2]; trivial

instance instCOFE {DivW : Type} : Iris.COFE (EffFragCore DivW) :=
  Iris.COFE.ofDiscrete (EffFragCore DivW)
instance instDiscrete {DivW : Type} : Iris.OFE.Discrete (EffFragCore DivW) := ⟨fun h => h⟩
instance instDiscreteE {DivW : Type} (x : EffFragCore DivW) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance instCMRA {DivW : Type} : Iris.CMRA (EffFragCore DivW) :=
  Iris.CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (by
      intro x y z
      apply EffFragCore.ext
      · exact Iris.ORA.assoc
      · exact Iris.ORA.assoc
      · exact Iris.ORA.assoc
      · exact Iris.ORA.assoc
      · exact Iris.ORA.assoc
      · exact Iris.ORA.assoc
      · exact Iris.ORA.assoc
      · exact (Bool.or_assoc x.erasedLock y.erasedLock z.erasedLock).symm
      · exact Iris.ORA.assoc)
    (by
      intro x y
      apply EffFragCore.ext
      · exact Iris.ORA.comm
      · exact Iris.ORA.comm
      · exact Iris.ORA.comm
      · exact Iris.ORA.comm
      · exact Iris.ORA.comm
      · exact Iris.ORA.comm
      · exact Iris.ORA.comm
      · exact Bool.or_comm x.erasedLock y.erasedLock
      · exact Iris.ORA.comm)
    (by
      intro x
      apply EffFragCore.ext
      · exact Iris.ORA.core_op _
      · exact Iris.ORA.core_op _
      · exact Iris.ORA.core_op _
      · exact Iris.ORA.core_op _
      · exact Iris.ORA.core_op _
      · exact Iris.ORA.core_op _
      · exact Iris.ORA.core_op _
      · exact Bool.or_self x.erasedLock
      · exact Iris.ORA.core_op _)
    (fun x => EffFragCore.ext
      (Iris.ORA.core_idem x.eff)
      (Iris.ORA.core_idem x.ct)
      (Iris.ORA.core_idem x.sysc)
      (Iris.ORA.core_idem x.dit)
      (Iris.ORA.core_idem x.memCap)
      (Iris.ORA.core_idem x.memCred)
      (Iris.ORA.core_idem x.memSpent)
      rfl
      (Iris.ORA.core_idem x.synced))
    (fun _ _ h =>
      ⟨Iris.ORA.valid_op_left h.1, Iris.ORA.valid_op_left h.2.1, Iris.ORA.valid_op_left h.2.2.1,
       Iris.ORA.valid_op_left h.2.2.2.1, Iris.ORA.valid_op_left h.2.2.2.2.1,
       Iris.ORA.valid_op_left h.2.2.2.2.2.1, Iris.ORA.valid_op_left h.2.2.2.2.2.2.1,
       fun hx => isErasedOnly_op_left (h.2.2.2.2.2.2.2.1 (by simp [opVal, hx])),
       Iris.ORA.valid_op_left h.2.2.2.2.2.2.2.2⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total (x := x.eff) (y := (opVal x y).eff) ⟨y.eff, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total (x := x.ct) (y := (opVal x y).ct) ⟨y.ct, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total (x := x.sysc) (y := (opVal x y).sysc) ⟨y.sysc, rfl⟩
      obtain ⟨z4, hz4⟩ := core_mono_total (x := x.dit) (y := (opVal x y).dit) ⟨y.dit, rfl⟩
      obtain ⟨z5, hz5⟩ := core_mono_total (x := x.memCap) (y := (opVal x y).memCap) ⟨y.memCap, rfl⟩
      obtain ⟨z6, hz6⟩ := core_mono_total (x := x.memCred) (y := (opVal x y).memCred) ⟨y.memCred, rfl⟩
      obtain ⟨z7, hz7⟩ := core_mono_total (x := x.memSpent) (y := (opVal x y).memSpent) ⟨y.memSpent, rfl⟩
      obtain ⟨z8, hz8⟩ := core_mono_total (x := x.synced) (y := (opVal x y).synced) ⟨y.synced, rfl⟩
      exact ⟨⟨z1, z2, z3, z4, z5, z6, z7, y.erasedLock, z8⟩,
        EffFragCore.ext hz1 hz2 hz3 hz4 hz5 hz6 hz7 rfl hz8⟩)

instance instCMRADiscrete {DivW : Type} : Iris.ORA.Discrete (EffFragCore DivW) where
  discrete_valid h := h

instance instUCMRA {DivW : Type} : Iris.UCMRA (EffFragCore DivW) := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid :=
    ⟨Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid,
     Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, (fun h => nomatch h),
     Iris.UORA.unit_valid⟩
  unit_left_id {x} :=
    EffFragCore.ext
      (Iris.UORA.unit_left_id (x := x.eff))
      (Iris.UORA.unit_left_id (x := x.ct))
      (Iris.UORA.unit_left_id (x := x.sysc))
      (Iris.UORA.unit_left_id (x := x.dit))
      (Iris.UORA.unit_left_id (x := x.memCap))
      (Iris.UORA.unit_left_id (x := x.memCred))
      (Iris.UORA.unit_left_id (x := x.memSpent))
      (Bool.false_or x.erasedLock)
      (Iris.UORA.unit_left_id (x := x.synced))
  pcore_unit := congrArg some (EffFragCore.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl)
}

@[simp] theorem op_eff {DivW : Type} (a b : EffFragCore DivW) : (a • b).eff = a.eff • b.eff := rfl
@[simp] theorem op_ct {DivW : Type} (a b : EffFragCore DivW) : (a • b).ct = a.ct • b.ct := rfl
@[simp] theorem op_sysc {DivW : Type} (a b : EffFragCore DivW) : (a • b).sysc = a.sysc • b.sysc := rfl
@[simp] theorem op_dit {DivW : Type} (a b : EffFragCore DivW) : (a • b).dit = a.dit • b.dit := rfl
@[simp] theorem op_memCap {DivW : Type} (a b : EffFragCore DivW) : (a • b).memCap = a.memCap • b.memCap := rfl
@[simp] theorem op_memCred {DivW : Type} (a b : EffFragCore DivW) : (a • b).memCred = a.memCred • b.memCred := rfl
@[simp] theorem op_memSpent {DivW : Type} (a b : EffFragCore DivW) : (a • b).memSpent = a.memSpent • b.memSpent := rfl
@[simp] theorem op_erasedLock {DivW : Type} (a b : EffFragCore DivW) :
    (a • b).erasedLock = (a.erasedLock || b.erasedLock) := rfl
@[simp] theorem op_synced {DivW : Type} (a b : EffFragCore DivW) :
    (a • b).synced = a.synced • b.synced := rfl

theorem eq_unit_of_op_eq_unit {DivW : Type} {a b : EffFragCore DivW}
    (h : a • b = ({} : EffFragCore DivW)) : a = {} := by
  have heff : a.eff • b.eff = .none := congrArg EffFragCore.eff h
  have hct : a.ct • b.ct = .none := congrArg EffFragCore.ct h
  have hsysc : a.sysc • b.sysc = .none := congrArg EffFragCore.sysc h
  have hdit : a.dit • b.dit = none := congrArg EffFragCore.dit h
  have hcap : a.memCap • b.memCap = none := congrArg EffFragCore.memCap h
  have hcred : a.memCred • b.memCred = .finite 0 := congrArg EffFragCore.memCred h
  have hspent : a.memSpent • b.memSpent = ⟨0⟩ := congrArg EffFragCore.memSpent h
  have hlock : (a.erasedLock || b.erasedLock) = false := congrArg EffFragCore.erasedLock h
  have hsync : a.synced • b.synced = none := congrArg EffFragCore.synced h
  apply EffFragCore.ext
  · cases ha : a.eff <;> cases hb : b.eff <;> rw [ha, hb] at heff <;> first | rfl | exact nomatch heff
  · cases ha : a.ct <;> cases hb : b.ct <;> rw [ha, hb] at hct <;> first | rfl | exact nomatch hct
  · cases ha : a.sysc <;> cases hb : b.sysc <;> rw [ha, hb] at hsysc <;> first | rfl | exact nomatch hsysc
  · cases ha : a.dit <;> cases hb : b.dit <;> rw [ha, hb] at hdit <;> first | rfl | exact nomatch hdit
  · cases ha : a.memCap <;> cases hb : b.memCap <;> rw [ha, hb] at hcap <;> first | rfl | exact nomatch hcap
  · cases ha : a.memCred with
    | finite ka =>
      cases hb : b.memCred with
      | finite kb =>
        rw [ha, hb] at hcred
        have hk : ka + kb = 0 := by injection hcred
        exact congrArg MemCredit.finite (by omega)
      | unbounded => rw [ha, hb] at hcred; exact nomatch hcred
    | unbounded => rw [ha] at hcred; cases hb : b.memCred <;> rw [hb] at hcred <;> exact nomatch hcred
  · have hs : a.memSpent.val + b.memSpent.val = 0 := congrArg NatAdd.val hspent
    exact NatAdd.ext (show a.memSpent.val = 0 by omega)
  · cases ha : a.erasedLock <;> cases hb : b.erasedLock <;> rw [ha, hb] at hlock <;> first | rfl | exact nomatch hlock
  · cases ha : a.synced <;> cases hb : b.synced <;> rw [ha, hb] at hsync <;> first | rfl | exact nomatch hsync

end EffFragCore

/-- View relation tying `EffAuthCore DivW` to `EffFragCore DivW` when effect tracking is active. -/
@[expose] def EffFragRelCore {DivW : Type} (a : EffAuthCore DivW) (f : EffFragCore DivW) : Prop :=
  TrackSlot.Rel (fun e => a.eff = e) f.eff ∧
  TrackSlot.Rel (fun ct => ctTrace? a.eff = some ct) f.ct ∧
  TrackSlot.Rel (fun st => syscallTrace a.eff = st) f.sysc ∧
  DfracAgreeOptRel a.dit f.dit ∧
  (∀ ag, f.memCap = some ag → Iris.OFE.Dist 0 ag (Iris.toAgree (DiscreteVal.mk a.memCap))) ∧
  MemCredit.Rel (memAccessBytes a.eff) a.memCap f.memCred ∧
  f.memSpent.val ≤ memAccessBytes a.eff ∧
  (f.erasedLock = true → f.isErasedOnly) ∧
  (∀ ag, f.synced = some ag → Iris.OFE.Dist 0 ag (Iris.toAgree (DiscreteVal.mk a.synced)))

/-- Fragment carrier for `StopTraceURCore State DivW`. -/
abbrev StopTraceFragURCore (State DivW : Type) : Type :=
  ((Option (Iris.Agree (DiscreteVal (Sum (StopPredMonCore State) (Bool → State → Prop)))) ×
    Option (Iris.Agree (DiscreteVal (Sum Nat (BitVec 64 → Option DataCellUR))))) ×
    (Nat → Option (Iris.Agree (DiscreteVal State)))) ×
  EffFragCore DivW

private theorem optAgree_dist0_mono {α : Type}
    {m1 m2 mf : Option (Iris.Agree (DiscreteVal α))} {v : α}
    (h1 : ∀ ag1, m1 = some ag1 → Iris.OFE.Dist 0 ag1 (Iris.toAgree (DiscreteVal.mk v)))
    (hinc : Iris.OFE.Dist 0 m1 (m2 • mf)) :
    ∀ ag2, m2 = some ag2 → Iris.OFE.Dist 0 ag2 (Iris.toAgree (DiscreteVal.mk v)) := by
  intro ag2 hm2
  subst hm2
  cases mf with
  | none =>
    cases hm1 : m1 with
    | none =>
      rw [hm1] at hinc
      exact nomatch hinc
    | some ag1 =>
      have h1_ag := h1 ag1 hm1
      rw [hm1] at hinc
      have hag1 : Iris.OFE.Dist 0 ag1 ag2 := hinc
      exact hag1.symm.trans h1_ag
  | some agf =>
    cases hm1 : m1 with
    | none =>
      rw [hm1] at hinc
      exact nomatch hinc
    | some ag1 =>
      have h1_ag := h1 ag1 hm1
      rw [hm1] at hinc
      have hinc' : Iris.OFE.Dist 0 ag1 (ag2 • agf) := hinc
      have hop : Iris.OFE.Dist 0 (ag2 • agf) (Iris.toAgree (DiscreteVal.mk v)) :=
        hinc'.symm.trans h1_ag
      have hop_eq : ag2 • agf = Iris.toAgree (DiscreteVal.mk v) :=
        Iris.OFE.Discrete.discrete_0 hop
      rw [agree_eq_of_op_eq_toAgree hop_eq]

private theorem optAgree_validN_of_dist0 {α : Type} {n : Nat}
    {m : Option (Iris.Agree (DiscreteVal α))} {v : α}
    (h : ∀ ag, m = some ag → Iris.OFE.Dist 0 ag (Iris.toAgree (DiscreteVal.mk v))) :
    ✓{n} m := by
  cases hm : m with
  | none => trivial
  | some ag =>
    have heq : ag = Iris.toAgree (DiscreteVal.mk v) :=
      Iris.OFE.Discrete.discrete_0 (h ag hm)
    rw [heq]
    exact Iris.Agree.toAgree_validN (n := n) (a := DiscreteVal.mk v)

/-- View relation tying `((onStop, horizonOrOomDm), tr, trackEff, effAuth)` to stop-predicate,
    optional trace-length horizon (in strict/partial mode) or OOM-preserved frame data-memory map
    (in OOM mode), trace-index, and orthogonal effect/CT/syscall/DIT/memory-access fragments. -/
@[expose] def StopTraceViewRelCore (State DivW : Type) :
    Iris.ViewRel (DiscreteVal (((Sum (StopPredMonCore State) (Bool → State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore DivW)))
      (StopTraceFragURCore State DivW) :=
  fun _ auth frag =>
    (∀ ag, frag.1.1.1 = some ag →
      Iris.OFE.Dist 0 ag (Iris.toAgree ⟨auth.val.1.1.1⟩)) ∧
    (∀ ag, frag.1.1.2 = some ag →
      ∃ v : Sum Nat (BitVec 64 → Option DataCellUR),
        auth.val.1.1.2 = some v ∧ Iris.OFE.Dist 0 ag (Iris.toAgree ⟨v⟩)) ∧
    (∀ idx ag, frag.1.2 idx = some ag →
      ∃ st : State, Iris.OFE.Dist 0 ag (Iris.toAgree ⟨st⟩) ∧ auth.val.1.2[idx]? = some st) ∧
    (if auth.val.2.1 then
      EffFragRelCore auth.val.2.2 frag.2
     else
      frag.2.isErasedOnly)

private theorem dfracAgreeOptRel_validN {α : Type} {target : α} {n : Nat}
    {o : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))} (h : DfracAgreeOptRel target o) :
    ✓{n} o := by
  cases o with
  | none => trivial
  | some p =>
    rcases p with ⟨dq, ag⟩
    rcases h with ⟨hdq, hag⟩
    subst hag
    exact ⟨hdq.validN, Iris.Agree.toAgree_validN (n := n) (a := DiscreteVal.mk target)⟩

theorem effFragRelCore_mono {DivW : Type} {a : EffAuthCore DivW} {b2 bf : EffFragCore DivW}
    (h : EffFragRelCore a (b2 • bf)) : EffFragRelCore a b2 := by
  refine ⟨TrackSlot.rel_mono h.1, TrackSlot.rel_mono h.2.1, TrackSlot.rel_mono h.2.2.1,
    dfracAgreeOptRel_mono_left h.2.2.2.1, ?_, MemCredit.rel_mono h.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · exact optAgree_dist0_mono h.2.2.2.2.1 .rfl
  · have hsp : b2.memSpent.val + bf.memSpent.val ≤ memAccessBytes a.eff := h.2.2.2.2.2.2.1
    omega
  · intro hb2
    exact EffFragCore.isErasedOnly_op_left (h.2.2.2.2.2.2.2.1 (by simp [EffFragCore.op_erasedLock, hb2]))
  · exact optAgree_dist0_mono h.2.2.2.2.2.2.2.2 .rfl

private theorem effFragRelCore_validN {DivW : Type} {a : EffAuthCore DivW} {n : Nat}
    {f : EffFragCore DivW} (h : EffFragRelCore a f) : ✓{n} f :=
  ⟨TrackSlot.rel_validN (n := n) h.1,
   TrackSlot.rel_validN (n := n) h.2.1,
   TrackSlot.rel_validN (n := n) h.2.2.1,
   Iris.ORA.Discrete.discrete_valid (dfracAgreeOptRel_validN (n := 0) h.2.2.2.1),
   Iris.ORA.Discrete.discrete_valid (optAgree_validN_of_dist0 (n := 0) h.2.2.2.2.1),
   trivial,
   trivial,
   h.2.2.2.2.2.2.2.1,
   Iris.ORA.Discrete.discrete_valid (optAgree_validN_of_dist0 (n := 0) h.2.2.2.2.2.2.2.2)⟩

instance instIsViewRelStopTraceCore (State DivW : Type) :
    Iris.IsViewRel (StopTraceViewRelCore State DivW) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 n2 a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf0 : Iris.OFE.Dist 0 b1 (b2 • bf) := hbf.le (Nat.zero_le n2)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact optAgree_dist0_mono hrel.1 hbf0.1.1.1
      · intro ag2 hb2
        have hh0 : Iris.OFE.Dist 0 b1.1.1.2 (b2.1.1.2 • bf.1.1.2) := hbf0.1.1.2
        cases hbf_h : bf.1.1.2 with
        | none =>
          rw [hbf_h] at hh0
          cases hb1_h : b1.1.1.2 with
          | none =>
            rw [hb1_h, hb2] at hh0
            exact nomatch hh0
          | some ag1 =>
            obtain ⟨M, hM, hM_ag⟩ := hrel.2.1 ag1 hb1_h
            rw [hb1_h, hb2] at hh0
            have hag : Iris.OFE.Dist 0 ag1 ag2 := hh0
            exact ⟨M, hM, hag.symm.trans hM_ag⟩
        | some agf =>
          rw [hbf_h] at hh0
          cases hb1_h : b1.1.1.2 with
          | none =>
            rw [hb1_h, hb2] at hh0
            exact nomatch hh0
          | some ag1 =>
            obtain ⟨M, hM, hM_ag⟩ := hrel.2.1 ag1 hb1_h
            refine ⟨M, hM, ?_⟩
            exact optAgree_dist0_mono (m1 := some ag1) (m2 := b2.1.1.2) (mf := some agf)
              (fun _ h => by injection h with h'; subst h'; exact hM_ag)
              (by simpa [hb1_h] using hh0) ag2 hb2
      · intro idx ag2 hb2
        have hidx0 : Iris.OFE.Dist 0 (b1.1.2 idx) (b2.1.2 idx • bf.1.2 idx) := hbf0.1.2 idx
        cases hbf_idx : bf.1.2 idx with
        | none =>
          rw [hbf_idx] at hidx0
          cases hb1_idx : b1.1.2 idx with
          | none =>
            rw [hb1_idx, hb2] at hidx0
            exact nomatch hidx0
          | some ag1 =>
            obtain ⟨st, hst_ag, hst_get⟩ := hrel.2.2.1 idx ag1 hb1_idx
            rw [hb1_idx, hb2] at hidx0
            have hag : Iris.OFE.Dist 0 ag1 ag2 := hidx0
            exact ⟨st, hag.symm.trans hst_ag, hst_get⟩
        | some agf =>
          rw [hbf_idx] at hidx0
          cases hb1_idx : b1.1.2 idx with
          | none =>
            rw [hb1_idx, hb2] at hidx0
            exact nomatch hidx0
          | some ag1 =>
            obtain ⟨st, hst_ag, hst_get⟩ := hrel.2.2.1 idx ag1 hb1_idx
            refine ⟨st, ?_, hst_get⟩
            exact optAgree_dist0_mono (m1 := some ag1) (m2 := b2.1.2 idx) (mf := some agf)
              (fun _ h => by injection h with h'; subst h'; exact hst_ag)
              (by simpa [hb1_idx] using hidx0) ag2 hb2
      · have hf_eq : b1.2 = b2.2 • bf.2 := Iris.OFE.Discrete.discrete_0 hbf0.2
        cases htr : a1.val.2.1 with
        | true =>
          have hr := hrel.2.2.2
          simp only [htr, ↓reduceIte, hf_eq] at hr ⊢
          exact effFragRelCore_mono hr
        | false =>
          have hr := hrel.2.2.2
          simp only [htr, Bool.false_eq_true, ↓reduceIte, hf_eq] at hr ⊢
          exact EffFragCore.isErasedOnly_op_left hr)
    (rel_validN := fun n a b hrel => by
      refine ⟨⟨⟨?_, ?_⟩, fun idx => ?_⟩, ?_⟩
      · exact optAgree_validN_of_dist0 hrel.1
      · cases hb : b.1.1.2 with
        | none => trivial
        | some ag =>
          obtain ⟨M, _, hM⟩ := hrel.2.1 ag hb
          exact optAgree_validN_of_dist0 (m := some ag) (v := M)
            (fun _ h => by injection h with h'; subst h'; exact hM)
      · cases hb : b.1.2 idx with
        | none => trivial
        | some ag =>
          obtain ⟨st, hst, _⟩ := hrel.2.2.1 idx ag hb
          exact optAgree_validN_of_dist0 (m := some ag) (v := st)
            (fun _ h => by injection h with h'; subst h'; exact hst)
      · cases htr : a.val.2.1 with
        | true =>
          have hr := hrel.2.2.2
          simp only [htr, ↓reduceIte] at hr
          exact effFragRelCore_validN hr
        | false =>
          have hr := hrel.2.2.2
          simp only [htr, Bool.false_eq_true, ↓reduceIte] at hr
          exact EffFragCore.isErasedOnly_valid hr)
    (rel_unit := fun _ => by
      refine Exists.intro
        (DiscreteVal.mk (((Sum.inl (fun _ _ _ => False), none), ([] : List State)), (false, ({} : EffAuthCore DivW)))) ?_
      exact And.intro (fun _ h => nomatch h)
        (And.intro (fun _ h => nomatch h) (And.intro (fun _ _ h => nomatch h) EffFragCore.isErasedOnly_unit)))

instance instIsViewRelDiscreteStopTraceCore (State DivW : Type) :
    Iris.IsViewRelDiscrete (StopTraceViewRelCore State DivW) where
  discrete _ _ _ h := h

/-- Authoritative-fragment stop-predicate, state-trace, and effect-trace camera. -/
abbrev StopTraceURCore (State DivW : Type) : Type := Iris.View (StopTraceViewRelCore State DivW)

/-- Full separation-logic world camera (`MachineURCore V × (StopTraceURCore State DivW × GhostUR)`). -/
abbrev WorldURCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) : Type :=
  MachineURCore V × (StopTraceURCore State DivW × GhostUR)

/-- Strip the `StopTraceURCore` component of a `WorldURCore` element to `unit`. -/
@[expose] def stripStopCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w : WorldURCore V DivW) : WorldURCore V DivW :=
  (w.1, (Iris.UORA.unit, w.2.2))

@[expose] def authStateOomMonCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (allowOom : Bool) (mon : Bool) (s : State) : MachineURCore V :=
  ●V (DiscreteVal.mk (s, allowOom, mon))

abbrev authStateOomCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (allowOom : Bool) (s : State) : MachineURCore V :=
  authStateOomMonCore V allowOom false s

abbrev authStateMonCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (mon : Bool) (s : State) : MachineURCore V :=
  authStateOomMonCore V false mon s

abbrev authStateCore {State Regs : Type} (V : LinuxCpuView State Regs) (s : State) :
    MachineURCore V :=
  authStateOomMonCore V false false s

@[expose] def authStopTraceEffMonCore {State DivW : Type} (onStop : StopPredMonCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) (synced : Bool := false) :
    StopTraceURCore State DivW :=
  ●V (DiscreteVal.mk (((Sum.inl onStop, horizon.map Sum.inl), tr), (trackEff, ⟨eff, dit, memCap, synced⟩)))

@[expose] def authStopTraceEffCore {State DivW : Type} (onStop : StopPredCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) (synced : Bool := false) :
    StopTraceURCore State DivW :=
  authStopTraceEffMonCore (fun _ => onStop) tr trackEff eff dit memCap horizon synced

@[expose] def authStopTraceEffOomMonCore {State DivW : Type} (onOomStop : Bool → State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none)
    (synced : Bool := false) : StopTraceURCore State DivW :=
  ●V (DiscreteVal.mk (((Sum.inr onOomStop, some (Sum.inr oomDm)), ([] : List State)), (trackEff, ⟨eff, dit, memCap, synced⟩)))

@[expose] def authStopTraceEffOomCore {State DivW : Type} (onOomStop : State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none)
    (synced : Bool := false) : StopTraceURCore State DivW :=
  authStopTraceEffOomMonCore (fun _ => onOomStop) trackEff eff dit memCap oomDm synced

abbrev authStopTraceOomMonCore {State DivW : Type} (onOomStop : Bool → State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    StopTraceURCore State DivW :=
  authStopTraceEffOomMonCore onOomStop false [] false none oomDm

abbrev authStopTraceOomCore {State DivW : Type} (onOomStop : State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    StopTraceURCore State DivW :=
  authStopTraceEffOomCore onOomStop false [] false none oomDm

abbrev authStopTraceHMonCore {State DivW : Type} (onStop : StopPredMonCore State)
    (horizon : Option Nat) (tr : List State) : StopTraceURCore State DivW :=
  authStopTraceEffMonCore onStop tr false [] false none horizon

abbrev authStopTraceHCore {State DivW : Type} (onStop : StopPredCore State)
    (horizon : Option Nat) (tr : List State) : StopTraceURCore State DivW :=
  authStopTraceEffCore onStop tr false [] false none horizon

abbrev authStopTraceMonCore {State DivW : Type} (onStop : StopPredMonCore State) (tr : List State) :
    StopTraceURCore State DivW :=
  authStopTraceHMonCore onStop none tr

abbrev authStopTraceCore {State DivW : Type} (onStop : StopPredCore State) (tr : List State) :
    StopTraceURCore State DivW :=
  authStopTraceHCore onStop none tr

@[expose] def fragStopTraceMonCore {State DivW : Type} (onStop : StopPredMonCore State) :
    StopTraceURCore State DivW :=
  ◯V (((some (Iris.toAgree ⟨Sum.inl onStop⟩), none), fun _ => none), {})

@[expose] def fragStopTraceCore {State DivW : Type} (onStop : StopPredCore State) :
    StopTraceURCore State DivW :=
  fragStopTraceMonCore (fun _ => onStop)

@[expose] def fragOomStopMonCore {State DivW : Type} (onOomStop : Bool → State → Prop) :
    StopTraceURCore State DivW :=
  ◯V (((some (Iris.toAgree ⟨Sum.inr onOomStop⟩), none), fun _ => none), {})

@[expose] def fragOomStopCore {State DivW : Type} (onOomStop : State → Prop) :
    StopTraceURCore State DivW :=
  fragOomStopMonCore (fun _ => onOomStop)

@[expose] def fragStopAllowedCore {State DivW : Type} (onStop : State → Prop) :
    StopTraceURCore State DivW :=
  fragStopTraceCore (fun _ s => onStop s)

@[expose] def fragHorizonCore {State DivW : Type} (M : Nat) : StopTraceURCore State DivW :=
  ◯V (((none, some (Iris.toAgree ⟨Sum.inl M⟩)), fun _ => none), {})

@[expose] def fragOomDmCore {State DivW : Type} (dm : BitVec 64 → Option DataCellUR) :
    StopTraceURCore State DivW :=
  ◯V (((none, some (Iris.toAgree ⟨Sum.inr dm⟩)), fun _ => none), {})

@[expose] def fragTraceAtCore {State DivW : Type} (idx : Nat) (st : State) :
    StopTraceURCore State DivW :=
  ◯V (((none, none), fun k => if k == idx then some (Iris.toAgree ⟨st⟩) else none), {})

@[expose] def fragEffCore {State DivW : Type} (f : EffFragCore DivW) : StopTraceURCore State DivW :=
  ◯V (((none, none), fun _ => none), f)

@[expose] def fragEffectsCore {State DivW : Type} (eff : List (Effect DivW)) :
    StopTraceURCore State DivW :=
  fragEffCore { eff := .own eff }

@[expose] def fragEffectsIgnoredCore {State DivW : Type} : StopTraceURCore State DivW :=
  fragEffCore { eff := .ignored }

@[expose] def fragCtTraceCore {State DivW : Type} (ct : List (Effect DivW)) :
    StopTraceURCore State DivW :=
  fragEffCore { ct := .own ct }

@[expose] def fragCtTraceIgnoredCore {State DivW : Type} : StopTraceURCore State DivW :=
  fragEffCore { ct := .ignored }

@[expose] def fragSyscallTraceCore {State DivW : Type} (st : List SyscallEvent) :
    StopTraceURCore State DivW :=
  fragEffCore { sysc := .own st }

@[expose] def fragSyscallTraceIgnoredCore {State DivW : Type} : StopTraceURCore State DivW :=
  fragEffCore { sysc := .ignored }

@[expose] def fragDitCore {State DivW : Type} (dq : Iris.DFrac) (d : Bool) :
    StopTraceURCore State DivW :=
  fragEffCore { dit := some (dq, Iris.toAgree ⟨d⟩) }

@[expose] def fragMemCapCore {State DivW : Type} (cap : Option Nat) : StopTraceURCore State DivW :=
  fragEffCore { memCap := some (Iris.toAgree ⟨cap⟩) }

@[expose] def fragMemCreditsCore {State DivW : Type} (k : Nat) : StopTraceURCore State DivW :=
  fragEffCore { memCred := .finite k }

@[expose] def fragMemCreditsUnboundedCore {State DivW : Type} : StopTraceURCore State DivW :=
  fragEffCore { memCred := .unbounded }

@[expose] def fragMemSpentCore {State DivW : Type} (k : Nat) : StopTraceURCore State DivW :=
  fragEffCore { memSpent := ⟨k⟩ }

/-- Persistent erased-mode effect fragment: ignores raw/CT/syscall traces, provides unbounded
    memory-access credits, and locks the effect world against tracked-only channels. -/
@[expose] def erasedEffFragCore {DivW : Type} : EffFragCore DivW where
  eff := .ignored
  ct := .ignored
  sysc := .ignored
  dit := none
  memCap := none
  memCred := .unbounded
  memSpent := ⟨0⟩
  erasedLock := true

@[expose] def fragEffErasedCore {State DivW : Type} : StopTraceURCore State DivW :=
  fragEffCore erasedEffFragCore

@[expose] def fragEffSyncedCore {State DivW : Type} (synced : Bool := true) :
    StopTraceURCore State DivW :=
  fragEffCore { synced := some (Iris.toAgree ⟨synced⟩) }

@[expose] def machineFragWorldCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f : MachineFragCore Regs LinuxUR) : WorldURCore V DivW :=
  (◯V f, Iris.UORA.unit)

@[expose] def stopTraceWorldCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (x : StopTraceURCore State DivW) : WorldURCore V DivW :=
  (Iris.UORA.unit, (x, Iris.UORA.unit))

@[expose] def ghostWorldCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (g : GhostUR) : WorldURCore V DivW :=
  (Iris.UORA.unit, (Iris.UORA.unit, g))

@[expose] def StateInterpOomMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (allowOom : Bool) (mon : Bool) (s : State) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (authStateOomMonCore V allowOom mon s, Iris.UORA.unit)

abbrev StateInterpOomCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (allowOom : Bool) (s : State) : Iris.UPred (WorldURCore V DivW) :=
  StateInterpOomMonCore V DivW allowOom false s

abbrev StateInterpMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (mon : Bool) (s : State) : Iris.UPred (WorldURCore V DivW) :=
  StateInterpOomMonCore V DivW false mon s

abbrev StateInterpCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) : Iris.UPred (WorldURCore V DivW) :=
  StateInterpOomMonCore V DivW false false s

@[expose] def StopTraceEffInterpMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredMonCore State) (tr : List State)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) (synced : Bool := false) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon synced))

@[expose] def StopTraceEffInterpCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) (tr : List State)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) (synced : Bool := false) :
    Iris.UPred (WorldURCore V DivW) :=
  StopTraceEffInterpMonCore V DivW (fun _ => onStop) tr trackEff eff dit memCap horizon synced

@[expose] def StopTraceEffInterpOomMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onOomStop : Bool → State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none)
    (synced : Bool := false) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (authStopTraceEffOomMonCore onOomStop trackEff eff dit memCap oomDm synced))

@[expose] def StopTraceEffInterpOomCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onOomStop : State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none)
    (synced : Bool := false) :
    Iris.UPred (WorldURCore V DivW) :=
  StopTraceEffInterpOomMonCore V DivW (fun _ => onOomStop) trackEff eff dit memCap oomDm synced

@[expose] def StopTraceInterpOomMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onOomStop : Bool → State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    Iris.UPred (WorldURCore V DivW) :=
  StopTraceEffInterpOomMonCore V DivW onOomStop false [] false none oomDm

@[expose] def StopTraceInterpOomCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onOomStop : State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    Iris.UPred (WorldURCore V DivW) :=
  StopTraceEffInterpOomCore V DivW onOomStop false [] false none oomDm

@[expose] def StopTraceInterpHMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredMonCore State) (horizon : Option Nat) (tr : List State) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (authStopTraceHMonCore onStop horizon tr))

@[expose] def StopTraceInterpHCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) (horizon : Option Nat) (tr : List State) :
    Iris.UPred (WorldURCore V DivW) :=
  StopTraceInterpHMonCore V DivW (fun _ => onStop) horizon tr

@[expose] def StopTraceInterpMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredMonCore State) (tr : List State) : Iris.UPred (WorldURCore V DivW) :=
  StopTraceInterpHMonCore V DivW onStop none tr

@[expose] def StopTraceInterpCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) (tr : List State) : Iris.UPred (WorldURCore V DivW) :=
  StopTraceInterpHCore V DivW onStop none tr

@[expose] def ownStopTraceMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredMonCore State) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragStopTraceMonCore onStop))

@[expose] def ownStopTraceCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) : Iris.UPred (WorldURCore V DivW) :=
  ownStopTraceMonCore V DivW (fun _ => onStop)

@[expose] def ownOomStopMonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onOomStop : Bool → State → Prop) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragOomStopMonCore onOomStop))

@[expose] def ownOomStopCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onOomStop : State → Prop) : Iris.UPred (WorldURCore V DivW) :=
  ownOomStopMonCore V DivW (fun _ => onOomStop)

@[expose] def ownStopAllowedCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : State → Prop) : Iris.UPred (WorldURCore V DivW) :=
  ownStopTraceCore V DivW (fun _ s => onStop s)

@[expose] def ownHorizonCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (M : Nat) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragHorizonCore M))

@[expose] def ownTraceAtCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (idx : Nat) (st : State) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragTraceAtCore idx st))

@[expose] def ownEffFragCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f : EffFragCore DivW) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragEffCore f))

@[expose] def ownEffectsCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (eff : List (Effect DivW)) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragEffectsCore eff))

@[expose] def ownEffectsIgnoredCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW fragEffectsIgnoredCore)

@[expose] def ownCtTraceCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (ct : List (Effect DivW)) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragCtTraceCore ct))

@[expose] def ownCtTraceIgnoredCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW fragCtTraceIgnoredCore)

@[expose] def ownSyscallTraceCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (st : List SyscallEvent) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragSyscallTraceCore st))

@[expose] def ownSyscallTraceIgnoredCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW fragSyscallTraceIgnoredCore)

@[expose] def ownDitCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (dq : Iris.DFrac) (d : Bool) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragDitCore dq d))

@[expose] def ownMemCapCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (cap : Option Nat) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragMemCapCore cap))

@[expose] def ownMemCreditsCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (k : Nat) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragMemCreditsCore k))

@[expose] def ownMemCreditsUnboundedCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW fragMemCreditsUnboundedCore)

@[expose] def ownMemSpentCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (k : Nat) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragMemSpentCore k))

/-- Persistent erased-effect context token enabling exact equivalence between untracked
    `ExecAt` and traced `ExecAtEff`. -/
@[expose] def ownEffErasedCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW fragEffErasedCore)

/-- Persistent agreement witness tying the authoritative effect trace in `StopTraceEffInterpCore`
    to `traceEffectsCore` of the state trace. -/
@[expose] def ownEffSyncedCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (synced : Bool := true) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (stopTraceWorldCore V DivW (fragEffSyncedCore synced))

@[expose] def ownFragCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f : MachineFragCore Regs LinuxUR) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (machineFragWorldCore V DivW f)

@[expose] def ownGhostSlotCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) : Iris.UPred (WorldURCore V DivW) :=
  UPred.ownM (ghostWorldCore V DivW (ghostSingleton s γ x))

theorem machineFragWorldCore_unit {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    machineFragWorldCore V DivW ({} : MachineFragCore Regs LinuxUR) = Iris.UORA.unit :=
  Prod.ext rfl rfl

theorem machineFragWorldCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f1 f2 : MachineFragCore Regs LinuxUR) :
    machineFragWorldCore V DivW (f1 • f2) =
      machineFragWorldCore V DivW f1 • machineFragWorldCore V DivW f2 := by
  refine Prod.ext ?_ (Iris.UORA.unit_left_id.symm)
  rfl

theorem ownFragCore_unit {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    ownFragCore V DivW ({} : MachineFragCore Regs LinuxUR) = iprop(emp) := by
  rw [ownFragCore, machineFragWorldCore_unit]
  exact UPred.ownM_unit'.to_eq.trans Iris.BI.true_emp.to_eq

theorem ownFragCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f1 f2 : MachineFragCore Regs LinuxUR) :
    ownFragCore V DivW (f1 • f2) = iprop(ownFragCore V DivW f1 ∗ ownFragCore V DivW f2) := by
  rw [ownFragCore, machineFragWorldCore_op]
  exact (UPred.ownM_op _ _).to_eq

/-! ## 7. `CoreId` (Persistence) & Frame-Preserving Updates on `WorldURCore` -/

theorem coreValCore_eq_self_of_fields {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {f : MachineFragCore Regs LinuxUR}
    (h1 : Iris.ORA.core f.regs = f.regs)
    (h2 : Iris.ORA.core f.tpidr = f.tpidr)
    (h3 : ∀ a, Iris.ORA.core (f.dataMem a) = f.dataMem a)
    (h4 : ∀ a, Iris.ORA.core (f.codeMem a) = f.codeMem a)
    (h5 : ∀ a, Iris.ORA.core (f.anonMem a) = f.anonMem a)
    (h6 : Iris.ORA.core f.brk = f.brk)
    (h7 : f.physBudget = ⟨0⟩)
    (h8 : ∀ fd, Iris.ORA.core (f.fds fd) = f.fds fd)
    (h9 : f.fdCredit = ⟨0⟩)
    (h10 : Iris.ORA.core f.stdin = f.stdin)
    (h11 : Iris.ORA.core f.stdout = f.stdout)
    (h12 : Iris.ORA.core f.stderr = f.stderr)
    (h13 : Iris.ORA.core f.fsEntries = f.fsEntries)
    (h14 : f.vaSlots = {})
    (h15 : Iris.ORA.core f.sigActions = f.sigActions)
    (h16 : Iris.ORA.core f.sigAltStack = f.sigAltStack)
    (h17 : Iris.ORA.core f.sigMask = f.sigMask)
    (h18 : Iris.ORA.core f.sigPending = f.sigPending)
    (h19 : Iris.ORA.core f.oomMode = f.oomMode := by rfl)
    (h20 : Iris.ORA.core f.exclMon = f.exclMon := by rfl)
    (h21 : ∀ a, Iris.ORA.core (f.rxStage a) = f.rxStage a := by intro _; rfl)
    (h22 : Iris.ORA.core f.hwMon = f.hwMon := by rfl)
    (h23 : ∀ p, Iris.ORA.core (f.mappedPages p) = f.mappedPages p := by intro _; rfl) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW f) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragCore.coreVal f) : MachineURCore V) = some (◯V f)
    congr 1
    congr 1
    exact MachineFragCore.extLinux h1 h2 (funext h3) (funext h4) (funext h5) h6
      (by rw [h7]; rfl) (funext h8) (by rw [h9]; rfl) h10 h11 h12 h13
      (by rw [h14]; rfl) h15 h16 rfl h17 h18 h19 h20 (funext h21) h22 (funext h23)

theorem coreId_fragCodeAtCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragCodeAtCore addr bs)) := by
  refine coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun a => ?_) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  cases (fragCodeAtCore (Regs := Regs) addr bs).codeMem a <;> rfl

theorem coreId_fragRxStageCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (rank : Nat) (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragRxStageCore rank addr bs)) := by
  refine coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun a => ?_)
  cases (fragRxStageCore (Regs := Regs) rank addr bs).rxStage a <;> rfl

theorem coreId_fragPtsToCore_discard {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragPtsToCore addr .discard bs)) := by
  refine coreValCore_eq_self_of_fields V DivW rfl rfl (fun a => ?_) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fragPtsToCore]
  split
  · split <;> rfl
  · split <;> rfl

theorem coreId_fragTpidrCore_discard {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (tp : BitVec 64) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragTpidrCore .discard tp)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragFsEntriesCore_discard {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (entries : FsPath → Option FsEntry) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragFsEntriesCore .discard entries)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragFsTreeCore_discard {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (tree : FsTree) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragFsTreeCore .discard tree)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragFdOwnCore_discard {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (fd : BitVec 64) (entry : FdEntry) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragFdOwnCore fd .discard entry)) := by
  refine coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun k => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fragFdOwnCore, MachineFragCore.fds]
  split <;> split <;> rfl

theorem coreId_fragExclFuelCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (k : Nat) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragExclFuelCore k)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragAnonRangeCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (addr : BitVec 64) (len : Nat) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragAnonRangeCore addr len)) := by
  refine coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => ?_)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fragAnonRangeCore, MachineFragCore.anonMem]
  split <;> split <;> rfl

theorem coreId_fragOomAllowedCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragOomAllowedCore (Regs := Regs))) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragZvaGranuleCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (g : AsmCore.CacheLineSize) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragZvaGranuleCore g)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragCacheLineCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (c : AsmCore.CacheLineSize) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragCacheLineCore c)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem coreId_fragCpuBitsCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (b : BitVec 64) :
    Iris.ORA.CoreId (machineFragWorldCore V DivW (fragCpuBitsCore b)) :=
  coreValCore_eq_self_of_fields V DivW rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Lift an OOM-polymorphic `MachineViewRelCore` fragment update to `UPred (WorldURCore V DivW)`
    when the `exclMon` and `hwMon` fields are unchanged (default `rfl`). -/
theorem ownFragCore_bupd_update_oom {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b b' : MachineFragCore Regs LinuxUR}
    (hupd : ∀ s allowOom bf,
      MachineRelPropOomCore V allowOom s (b • bf) →
      MachineRelPropOomCore V allowOom s (b' • bf))
    (hmon : b'.exclMon = b.exclMon := by rfl)
    (hhw : b'.hwMon = b.hwMon := by rfl) :
    ownFragCore V DivW b ⊢ |==> ownFragCore V DivW b' := by
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  exact Iris.View.frag_update fun a _ bf hr =>
    ⟨hr.1, hr.2.1, hr.2.2.1, hupd a.val.1 a.val.2.1 bf hr.2.2.2.1,
      by change ExclMonOptRel a.val.2.2 (b'.exclMon • bf.exclMon); rw [hmon]; exact hr.2.2.2.2.1,
      by change HwMonRel V a.val.1 (b'.hwMon • bf.hwMon); rw [hhw]; exact hr.2.2.2.2.2⟩

/-- Pure frame-preserving ghost weakening: forget a known exclusive-monitor state (`some b`)
    to arbitrary owned exclusive-monitor ownership (`none`). -/
theorem ownFragCore_exclMon_forget {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (b : Bool) :
    ownFragCore V DivW (fragExclMonCore (some b)) ⊢ |==> ownFragCore V DivW (fragExclMonCore none) := by
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  refine Iris.View.frag_update fun a _ bf hr => ?_
  have hbf_none : bf.exclMon = none :=
    (exclMonOptRel_op_some_frame_none hr.2.2.2.2.1).1
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, ?_, hr.2.2.2.2.2⟩
  · have hr' := hr.2.2.2.1
    rw [machineRelPropOomCore_iff_linux] at hr' ⊢
    rcases hr' with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · change ExclMonOptRel a.val.2.2 (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
    rw [hbf_none]; trivial

/-- Pure frame-preserving ghost weakening: forget an exact exclusive-monitor address `(ea, sz)`
    to arbitrary owned exclusive-monitor ownership (`fragExclMonCore none`). -/
theorem ownFragCore_exclMonAt_forget {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (ea : BitVec 64) (sz : Nat) :
    ownFragCore V DivW (fragExclMonAtCore ea sz) ⊢ |==> ownFragCore V DivW (fragExclMonCore none) := by
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  refine Iris.View.frag_update fun a _ bf hr => ?_
  have hbf_none : bf.exclMon = none :=
    (exclMonOptRel_op_some_frame_none hr.2.2.2.2.1).1
  have hbf_addr_none : bf.hwMon.exclMonAddr = none :=
    (exclMonAddrRel_op_some_frame_none hr.2.2.2.2.2.1).1
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, ?_, ?_⟩
  · have hr' := hr.2.2.2.1
    rw [machineRelPropOomCore_iff_linux] at hr' ⊢
    rcases hr' with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · change ExclMonOptRel a.val.2.2 (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
    rw [hbf_none]; trivial
  · refine ⟨?_, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
    change ExclMonAddrRel (V.stateExclMon a.val.1) (some (Iris.Excl.excl ⟨none⟩) • bf.hwMon.exclMonAddr)
    rw [hbf_addr_none]; trivial

/-- Pure frame-preserving ghost weakening: downgrade `fragRegsExclCore rb` (`mon = true`)
    to `fragRegsCore rb` (owned monitor, arbitrary state). -/
theorem ownFragCore_regsExcl_to_regs {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (rb : Regs) :
    ownFragCore V DivW (fragRegsExclCore rb) ⊢ |==> ownFragCore V DivW (fragRegsCore rb) := by
  rw [fragRegsExclCore_eq_raw_op_exclMon, fragRegsCore_eq_raw_op_exclMon,
      ownFragCore_op, ownFragCore_op]
  refine (Iris.BI.sep_mono .rfl (ownFragCore_exclMon_forget V DivW true)).trans ?_
  exact Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))

/-- Lift a strict `MachineRelPropCore` fragment update (whose pre/post fragments carry no
    `physBudget`, `vaSlots`, or `oomMode`) to `UPred (WorldURCore V DivW)`. -/
theorem ownFragCore_bupd_update {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b b' : MachineFragCore Regs LinuxUR}
    [hb : FragOomNeutral b] [hb' : FragOomNeutral b']
    (hupd : ∀ s bf, MachineRelPropCore V s (b • bf) → MachineRelPropCore V s (b' • bf))
    (hmon : b'.exclMon = b.exclMon := by rfl)
    (hhw : b'.hwMon = b.hwMon := by rfl) :
    ownFragCore V DivW b ⊢ |==> ownFragCore V DivW b' :=
  ownFragCore_bupd_update_oom V DivW (fun s _ _ hr =>
    machineRelPropOomCore_of_strict_upd V hb.physBudget_eq hb.vaSlots_eq hb.oomMode_eq
      hb'.vaSlots_eq hb'.oomMode_eq (fun _ h => h) (hupd s) hr) hmon hhw

/-- Under `fragOomAllowedCore`, mint arbitrary `fragPhysMemCore n` frame-preservingly. -/
theorem ownFragCore_oomAllowed_mint_physMem {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (n : Nat) :
    ownFragCore V DivW fragOomAllowedCore ⊢
      |==> iprop(ownFragCore V DivW fragOomAllowedCore ∗ ownFragCore V DivW (fragPhysMemCore n)) := by
  rw [← ownFragCore_op]
  refine ownFragCore_bupd_update_oom V DivW fun s allowOom bf hrel => ?_
  rw [machineRelPropOomCore_iff_linux] at hrel ⊢
  rcases hrel with ⟨hregs, htpidr, hexcl, hic, hlin⟩
  have h1 : LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s)
      (LinuxMemFrag.fragOomAllowed • toLinuxCore bf) := by
    rw [toLinuxCore_op] at hlin; exact hlin
  have hall : allowOom = true := linuxMemRelOom_oomAllowed_eq_true h1
  subst hall
  refine ⟨hregs, htpidr, hexcl, hic, ?_⟩
  rw [toLinuxCore_op, toLinuxCore_op]
  exact linuxMemRelOom_true_mint_physMem n h1

/-- Under `fragOomAllowedCore ∗ fragVaSlotsCore k` (`0 < k`), mint arbitrary additional `.gib64`
    VA slots `fragVaSlotsCore (k + n)` frame-preservingly. -/
theorem ownFragCore_oomAllowed_mint_vaSlots {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {k : Nat} (hk : 0 < k) (n : Nat) :
    iprop(ownFragCore V DivW fragOomAllowedCore ∗ ownFragCore V DivW (fragVaSlotsCore k)) ⊢
      |==> iprop(ownFragCore V DivW fragOomAllowedCore ∗ ownFragCore V DivW (fragVaSlotsCore (k + n))) := by
  rw [← ownFragCore_op, ← ownFragCore_op]
  refine ownFragCore_bupd_update_oom V DivW fun s allowOom bf hrel => ?_
  rw [machineRelPropOomCore_iff_linux] at hrel ⊢
  rcases hrel with ⟨hregs, htpidr, hexcl, hic, hlin⟩
  have h1 : LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s)
      ((LinuxMemFrag.fragOomAllowed • LinuxMemFrag.fragVaSlots k) • toLinuxCore bf) := by
    rw [toLinuxCore_op, toLinuxCore_op] at hlin; exact hlin
  have hall : allowOom = true := by
    have h2 : LinuxMemRelOom V.vaCfg allowOom (V.stateMem s) (V.stateOs s)
        (LinuxMemFrag.fragOomAllowed • (LinuxMemFrag.fragVaSlots k • toLinuxCore bf)) := by
      rwa [Iris.ORA.assoc]
    exact linuxMemRelOom_oomAllowed_eq_true h2
  subst hall
  refine ⟨hregs, htpidr, hexcl, hic, ?_⟩
  rw [toLinuxCore_op, toLinuxCore_op]
  exact linuxMemRelOom_true_mint_vaSlots hk n h1

/-- Mint persistent `fragOomAllowedCore` directly from `StateInterpOomMonCore V DivW true mon s`. -/
theorem stateInterpOomMonCore_mint_oomAllowed {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) :
    StateInterpOomMonCore V DivW true mon s ⊢
      |==> iprop(StateInterpOomMonCore V DivW true mon s ∗ ownFragCore V DivW fragOomAllowedCore) := by
  have hop_out :
      iprop(StateInterpOomMonCore V DivW true mon s ∗ ownFragCore V DivW fragOomAllowedCore) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V true mon s) (◯V fragOomAllowedCore),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop_out]
  unfold StateInterpOomMonCore
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  have h0 : authStateOomMonCore V true mon s =
      Iris.ORA.op (authStateOomMonCore V true mon s) (◯V ({} : MachineFragCore Regs LinuxUR)) :=
    (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm
  rw [h0]
  refine Iris.View.auth_one_op_frag_update (R := MachineViewRelCore V) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  have hrel := hr.2.2.2.1
  rw [machineRelPropOomCore_iff_linux] at hrel ⊢
  rcases hrel with ⟨hregs, htpidr, hexcl, hic, hlin⟩
  refine ⟨hregs, htpidr, hexcl, hic, ?_⟩
  simp only [toLinuxCore_op, toLinuxCore_unit, LinuxMemFrag.empty_op] at hlin ⊢
  rcases hlin with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  have hfd_eq : (toLinuxCore (fragOomAllowedCore (Regs := Regs)) • toLinuxCore bf).os.fdCredit =
      (toLinuxCore bf).os.fdCredit := Iris.UORA.unit_left_id
  have hva_eq : (toLinuxCore (fragOomAllowedCore (Regs := Regs)) • toLinuxCore bf).os.vaSlots =
      (toLinuxCore bf).os.vaSlots := Iris.UORA.unit_left_id
  refine ⟨h1, h2, h3, h4, h5, fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h6, by rw [hfd_eq]; exact h7, h8, h9, h10, h11,
    by rw [hva_eq]; exact h12, h13, h14, h15, h16, (fun ag hag => ?_), h18⟩
  change (some (Iris.toAgree (DiscreteVal.mk true)) : Option (Iris.Agree (DiscreteVal Bool))) •
    (toLinuxCore bf).os.oomMode = some ag at hag
  cases hbf : (toLinuxCore bf).os.oomMode with
  | none =>
    rw [hbf] at hag
    exact (Option.some.inj hag).symm
  | some ag2 =>
    rw [hbf] at hag
    have h2eq := h17 ag2 hbf
    subst h2eq
    have heq : Iris.toAgree (DiscreteVal.mk true) • Iris.toAgree (DiscreteVal.mk true) = ag :=
      Option.some.inj hag
    rw [Iris.Agree.idemp] at heq
    exact heq.symm

theorem stateInterpOomCore_mint_oomAllowed {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) :
    StateInterpOomCore V DivW true s ⊢
      |==> iprop(StateInterpOomCore V DivW true s ∗ ownFragCore V DivW fragOomAllowedCore) :=
  stateInterpOomMonCore_mint_oomAllowed V DivW false s

/-- Mint persistent `fragStrictModeCore` directly from `StateInterpOomMonCore V DivW false mon s`. -/
theorem stateInterpOomMonCore_mint_strictMode {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) :
    StateInterpOomMonCore V DivW false mon s ⊢
      |==> iprop(StateInterpOomMonCore V DivW false mon s ∗ ownFragCore V DivW fragStrictModeCore) := by
  have hop_out :
      iprop(StateInterpOomMonCore V DivW false mon s ∗ ownFragCore V DivW fragStrictModeCore) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V false mon s) (◯V fragStrictModeCore),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop_out]
  unfold StateInterpOomMonCore
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  have h0 : authStateOomMonCore V false mon s =
      Iris.ORA.op (authStateOomMonCore V false mon s) (◯V ({} : MachineFragCore Regs LinuxUR)) :=
    (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm
  change Iris.Update (authStateOomMonCore V false mon s)
    (Iris.ORA.op (authStateOomMonCore V false mon s) (◯V fragStrictModeCore))
  refine h0.symm ▸ Iris.View.auth_one_op_frag_update (R := MachineViewRelCore V) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  have hrel := hr.2.2.2.1
  rw [machineRelPropOomCore_iff_linux] at hrel ⊢
  rcases hrel with ⟨hregs, htpidr, hexcl, hic, hlin⟩
  refine ⟨hregs, htpidr, hexcl, hic, ?_⟩
  simp only [toLinuxCore_op, toLinuxCore_unit, LinuxMemFrag.empty_op] at hlin ⊢
  rcases hlin with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  have hfd_eq : (toLinuxCore (fragStrictModeCore (Regs := Regs)) • toLinuxCore bf).os.fdCredit =
      (toLinuxCore bf).os.fdCredit := Iris.UORA.unit_left_id
  have hva_eq : (toLinuxCore (fragStrictModeCore (Regs := Regs)) • toLinuxCore bf).os.vaSlots =
      (toLinuxCore bf).os.vaSlots := Iris.UORA.unit_left_id
  have hphys_eq : (toLinuxCore (fragStrictModeCore (Regs := Regs)) • toLinuxCore bf).os.physBudget =
      (toLinuxCore bf).os.physBudget := Iris.UORA.unit_left_id
  refine ⟨h1, h2, h3, h4, by rw [hphys_eq]; exact h5, fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl h6, by rw [hfd_eq]; exact h7, h8, h9, h10, h11,
    by rw [hva_eq]; exact h12, h13, h14, h15, h16, (fun ag hag => ?_), h18⟩
  change (some (Iris.toAgree (DiscreteVal.mk false)) : Option (Iris.Agree (DiscreteVal Bool))) •
    (toLinuxCore bf).os.oomMode = some ag at hag
  cases hbf : (toLinuxCore bf).os.oomMode with
  | none =>
    rw [hbf] at hag
    exact (Option.some.inj hag).symm
  | some ag2 =>
    rw [hbf] at hag
    have h2eq := h17 ag2 hbf
    subst h2eq
    have heq : Iris.toAgree (DiscreteVal.mk false) • Iris.toAgree (DiscreteVal.mk false) = ag :=
      Option.some.inj hag
    rw [Iris.Agree.idemp] at heq
    exact heq.symm

/-- Mint persistent `fragStrictModeCore` directly from `StateInterpCore V DivW s`. -/
theorem stateInterpCore_mint_strictMode {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) :
    StateInterpCore V DivW s ⊢
      |==> iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW fragStrictModeCore) :=
  stateInterpOomMonCore_mint_strictMode V DivW false s

/-- `StateInterpOomMonCore true mon s` contradicts `fragStrictModeCore`. -/
theorem stateInterpOomMonCore_true_strictMode_false {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) :
    iprop(StateInterpOomMonCore V DivW true mon s ∗ ownFragCore V DivW fragStrictModeCore) ⊢ False := by
  have hop :
      iprop(StateInterpOomMonCore V DivW true mon s ∗ ownFragCore V DivW fragStrictModeCore) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V true mon s) (◯V fragStrictModeCore),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} (Iris.ORA.op (authStateOomMonCore V true mon s) (◯V fragStrictModeCore)) :=
    (Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)).1
  have hrel := ((Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hv0).2.2.2.1
  have hag := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Iris.toAgree (DiscreteVal.mk false)) rfl
  have hval : (⟨false⟩ : DiscreteVal Bool) = ⟨true⟩ :=
    Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq hag)
  exact Bool.false_ne_true (congrArg DiscreteVal.val hval)

/-- `StateInterpOomCore true s` contradicts `fragStrictModeCore`. -/
theorem stateInterpOomCore_true_strictMode_false {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) :
    iprop(StateInterpOomCore V DivW true s ∗ ownFragCore V DivW fragStrictModeCore) ⊢ False :=
  stateInterpOomMonCore_true_strictMode_false V DivW false s

/-- `StateInterpOomMonCore false mon s` contradicts `fragOomAllowedCore`. -/
theorem stateInterpOomMonCore_false_oomAllowed_false {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) :
    iprop(StateInterpOomMonCore V DivW false mon s ∗ ownFragCore V DivW fragOomAllowedCore) ⊢ False := by
  have hop :
      iprop(StateInterpOomMonCore V DivW false mon s ∗ ownFragCore V DivW fragOomAllowedCore) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V false mon s) (◯V fragOomAllowedCore),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} (Iris.ORA.op (authStateOomMonCore V false mon s) (◯V fragOomAllowedCore)) :=
    (Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)).1
  have hrel := ((Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hv0).2.2.2.1
  have hag := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Iris.toAgree (DiscreteVal.mk true)) rfl
  have hval : (⟨true⟩ : DiscreteVal Bool) = ⟨false⟩ :=
    Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq hag)
  exact Bool.noConfusion (congrArg DiscreteVal.val hval)

/-- `StateInterpCore s` (`allowOom = false`) contradicts `fragOomAllowedCore`. -/
theorem stateInterpCore_oomAllowed_false {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW fragOomAllowedCore) ⊢ False :=
  stateInterpOomMonCore_false_oomAllowed_false V DivW false s

/-- Lift an OOM-polymorphic authoritative+fragment `MachineViewRelCore` step update with
    arbitrary `mon → mon'` transition to `UPred (WorldURCore V DivW)`. -/
theorem stateInterpOomMonCore_ownFragCore_bupd_update_mon {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {allowOom mon mon' : Bool} {s s' : State} {b b' : MachineFragCore Regs LinuxUR}
    (hupd : ∀ bf : MachineFragCore Regs LinuxUR, MachineRelPropOomCore V allowOom s (b • bf) →
      MachineRelPropOomCore V allowOom s' (b' • bf))
    (hmon : ∀ bf : MachineFragCore Regs LinuxUR, ExclMonOptRel mon (b.exclMon • bf.exclMon) →
      ExclMonOptRel mon' (b'.exclMon • bf.exclMon))
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) →
      UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s') := by intro h; exact h)
    (hsig : SigStateInvCore (V.stateOs s) → SigStateInvCore (V.stateOs s') := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hinv : V.stateInv s → V.stateInv s' := by intro h; exact h)
    (hhw : ∀ bf : MachineFragCore Regs LinuxUR, HwMonRel V s (b.hwMon • bf.hwMon) →
      HwMonRel V s' (b'.hwMon • bf.hwMon) := by
      intro bf hr; exact hr) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      |==> iprop(StateInterpOomMonCore V DivW allowOom mon' s' ∗ ownFragCore V DivW b') := by
  have hop_in :
      iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V allowOom mon s) (◯V b),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  have hop_out :
      iprop(StateInterpOomMonCore V DivW allowOom mon' s' ∗ ownFragCore V DivW b') =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V allowOom mon' s') (◯V b'),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  exact Iris.View.auth_one_op_frag_update (R := MachineViewRelCore V) fun _ bf hr =>
    ⟨hva hr.1, hsig hr.2.1, hinv hr.2.2.1, hupd bf hr.2.2.2.1, hmon bf hr.2.2.2.2.1,
      hhw bf hr.2.2.2.2.2⟩

/-- Lift an OOM-polymorphic `mon`-preserving authoritative+fragment update to
    `UPred (WorldURCore V DivW)` (when `b'.exclMon = b.exclMon`). -/
theorem stateInterpOomMonCore_ownFragCore_bupd_update {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {allowOom mon : Bool} {s s' : State} {b b' : MachineFragCore Regs LinuxUR}
    (hupd : ∀ bf, MachineRelPropOomCore V allowOom s (b • bf) →
      MachineRelPropOomCore V allowOom s' (b' • bf))
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) →
      UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s') := by intro h; exact h)
    (hsig : SigStateInvCore (V.stateOs s) → SigStateInvCore (V.stateOs s') := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hinv : V.stateInv s → V.stateInv s' := by intro h; exact h)
    (hmon : b'.exclMon = b.exclMon := by rfl)
    (hhw : ∀ bf : MachineFragCore Regs LinuxUR, HwMonRel V s (b.hwMon • bf.hwMon) →
      HwMonRel V s' (b'.hwMon • bf.hwMon) := by
      intro bf hr; exact hr) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      |==> iprop(StateInterpOomMonCore V DivW allowOom mon s' ∗ ownFragCore V DivW b') :=
  stateInterpOomMonCore_ownFragCore_bupd_update_mon V DivW hupd
    (fun bf hr => by rw [hmon]; exact hr) hva hsig hinv hhw

/-- Lift an OOM-polymorphic authoritative+fragment `MachineViewRelCore` step update at `mon = false`. -/
theorem stateInterpOomCore_ownFragCore_bupd_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {allowOom : Bool} {s s' : State} {b b' : MachineFragCore Regs LinuxUR}
    (hupd : ∀ bf, MachineRelPropOomCore V allowOom s (b • bf) →
      MachineRelPropOomCore V allowOom s' (b' • bf))
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) →
      UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s') := by intro h; exact h)
    (hsig : SigStateInvCore (V.stateOs s) → SigStateInvCore (V.stateOs s') := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hinv : V.stateInv s → V.stateInv s' := by intro h; exact h)
    (hmon : b'.exclMon = b.exclMon := by rfl)
    (hhw : ∀ bf : MachineFragCore Regs LinuxUR, HwMonRel V s (b.hwMon • bf.hwMon) →
      HwMonRel V s' (b'.hwMon • bf.hwMon) := by
      intro bf hr; exact hr) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW b) ⊢
      |==> iprop(StateInterpOomCore V DivW allowOom s' ∗ ownFragCore V DivW b') :=
  stateInterpOomMonCore_ownFragCore_bupd_update V DivW (mon := false) hupd hva hsig hinv hmon hhw

/-- Lift a strict `mon`-preserving authoritative+fragment update to `UPred (WorldURCore V DivW)`. -/
theorem stateInterpMonCore_ownFragCore_bupd_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {mon : Bool} {s s' : State} {b b' : MachineFragCore Regs LinuxUR}
    (hupd : ∀ bf, MachineRelPropCore V s (b • bf) → MachineRelPropCore V s' (b' • bf))
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) →
      UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s') := by intro h; exact h)
    (hsig : SigStateInvCore (V.stateOs s) → SigStateInvCore (V.stateOs s') := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hinv : V.stateInv s → V.stateInv s' := by intro h; exact h)
    (hmon : b'.exclMon = b.exclMon := by rfl)
    (hhw : ∀ bf : MachineFragCore Regs LinuxUR, HwMonRel V s (b.hwMon • bf.hwMon) →
      HwMonRel V s' (b'.hwMon • bf.hwMon) := by
      intro bf hr; exact hr) :
    iprop(StateInterpMonCore V DivW mon s ∗ ownFragCore V DivW b) ⊢
      |==> iprop(StateInterpMonCore V DivW mon s' ∗ ownFragCore V DivW b') :=
  stateInterpOomMonCore_ownFragCore_bupd_update V DivW (allowOom := false) hupd hva hsig hinv hmon hhw

/-- Lift a strict authoritative+fragment `MachineViewRelCore` step update at `mon = false`. -/
theorem stateInterpCore_ownFragCore_bupd_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {s s' : State} {b b' : MachineFragCore Regs LinuxUR}
    (hupd : ∀ bf, MachineRelPropCore V s (b • bf) → MachineRelPropCore V s' (b' • bf))
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) →
      UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s') := by intro h; exact h)
    (hsig : SigStateInvCore (V.stateOs s) → SigStateInvCore (V.stateOs s') := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩)
    (hinv : V.stateInv s → V.stateInv s' := by intro h; exact h)
    (hmon : b'.exclMon = b.exclMon := by rfl)
    (hhw : ∀ bf : MachineFragCore Regs LinuxUR, HwMonRel V s (b.hwMon • bf.hwMon) →
      HwMonRel V s' (b'.hwMon • bf.hwMon) := by
      intro bf hr; exact hr) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW b) ⊢
      |==> iprop(StateInterpCore V DivW s' ∗ ownFragCore V DivW b') :=
  stateInterpOomCore_ownFragCore_bupd_update V DivW (allowOom := false) hupd hva hsig hinv hmon hhw

/-- Mint persistent `fragZvaGranuleCore (V.stateZvaGranule s)` directly from `StateInterpOomMonCore`. -/
theorem stateInterpOomMonCore_mint_zvaGranule {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom mon : Bool) (s : State) :
    StateInterpOomMonCore V DivW allowOom mon s ⊢
      |==> iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragZvaGranuleCore (V.stateZvaGranule s))) := by
  have hop_out :
      iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragZvaGranuleCore (V.stateZvaGranule s))) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V allowOom mon s)
          (◯V (fragZvaGranuleCore (V.stateZvaGranule s))),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop_out]; unfold StateInterpOomMonCore
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  have h0 : authStateOomMonCore V allowOom mon s =
      Iris.ORA.op (authStateOomMonCore V allowOom mon s) (◯V ({} : MachineFragCore Regs LinuxUR)) :=
    (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm
  refine h0.symm ▸ Iris.View.auth_one_op_frag_update (R := MachineViewRelCore V) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.2.1, ?_⟩
  · have hrel := hr.2.2.2.1
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    exact hrel
  · refine ⟨hr.2.2.2.2.2.1, ?_, hr.2.2.2.2.2.2.2⟩
    intro ag hag
    change (some (Iris.toAgree ⟨V.stateZvaGranule s⟩) :
      Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize))) • bf.hwMon.zvaGranule = some ag at hag
    cases hbf : bf.hwMon.zvaGranule with
    | none => rw [hbf] at hag; exact (Option.some.inj hag).symm
    | some ag2 =>
      rw [hbf] at hag
      have h2eq := hr.2.2.2.2.2.2.1 ag2 hbf
      subst h2eq
      have heq : Iris.toAgree (DiscreteVal.mk (V.stateZvaGranule s)) •
          Iris.toAgree (DiscreteVal.mk (V.stateZvaGranule s)) = ag :=
        Option.some.inj hag
      rw [Iris.Agree.idemp] at heq; exact heq.symm

/-- Mint persistent `fragCacheLineCore (V.stateCacheLine s)` directly from `StateInterpOomMonCore`. -/
theorem stateInterpOomMonCore_mint_cacheLine {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom mon : Bool) (s : State) :
    StateInterpOomMonCore V DivW allowOom mon s ⊢
      |==> iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragCacheLineCore (V.stateCacheLine s))) := by
  have hop_out :
      iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragCacheLineCore (V.stateCacheLine s))) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V allowOom mon s)
          (◯V (fragCacheLineCore (V.stateCacheLine s))),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop_out]; unfold StateInterpOomMonCore
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  have h0 : authStateOomMonCore V allowOom mon s =
      Iris.ORA.op (authStateOomMonCore V allowOom mon s) (◯V ({} : MachineFragCore Regs LinuxUR)) :=
    (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm
  refine h0.symm ▸ Iris.View.auth_one_op_frag_update (R := MachineViewRelCore V) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.2.1, ?_⟩
  · have hrel := hr.2.2.2.1
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    exact hrel
  · refine ⟨hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, ?_, hr.2.2.2.2.2.2.2.2⟩
    intro ag hag
    change (some (Iris.toAgree ⟨V.stateCacheLine s⟩) :
      Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize))) • bf.hwMon.cacheLine = some ag at hag
    cases hbf : bf.hwMon.cacheLine with
    | none => rw [hbf] at hag; exact (Option.some.inj hag).symm
    | some ag2 =>
      rw [hbf] at hag
      have h2eq := hr.2.2.2.2.2.2.2.1 ag2 hbf
      subst h2eq
      have heq : Iris.toAgree (DiscreteVal.mk (V.stateCacheLine s)) •
          Iris.toAgree (DiscreteVal.mk (V.stateCacheLine s)) = ag :=
        Option.some.inj hag
      rw [Iris.Agree.idemp] at heq; exact heq.symm

/-- Mint persistent `fragCpuBitsCore (V.stateCpuBits s)` directly from `StateInterpOomMonCore`. -/
theorem stateInterpOomMonCore_mint_cpuBits {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom mon : Bool) (s : State) :
    StateInterpOomMonCore V DivW allowOom mon s ⊢
      |==> iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragCpuBitsCore (V.stateCpuBits s))) := by
  have hop_out :
      iprop(StateInterpOomMonCore V DivW allowOom mon s ∗
        ownFragCore V DivW (fragCpuBitsCore (V.stateCpuBits s))) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V allowOom mon s)
          (◯V (fragCpuBitsCore (V.stateCpuBits s))),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop_out]; unfold StateInterpOomMonCore
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  have h0 : authStateOomMonCore V allowOom mon s =
      Iris.ORA.op (authStateOomMonCore V allowOom mon s) (◯V ({} : MachineFragCore Regs LinuxUR)) :=
    (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm
  refine h0.symm ▸ Iris.View.auth_one_op_frag_update (R := MachineViewRelCore V) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.2.1, ?_⟩
  · have hrel := hr.2.2.2.1
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    exact hrel
  · refine ⟨hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, ?_⟩
    intro ag hag
    change (some (Iris.toAgree ⟨V.stateCpuBits s⟩) :
      Option (Iris.Agree (DiscreteVal (BitVec 64)))) • bf.hwMon.cpuBits = some ag at hag
    cases hbf : bf.hwMon.cpuBits with
    | none => rw [hbf] at hag; exact (Option.some.inj hag).symm
    | some ag2 =>
      rw [hbf] at hag
      have h2eq := hr.2.2.2.2.2.2.2.2 ag2 hbf
      subst h2eq
      have heq : Iris.toAgree (DiscreteVal.mk (V.stateCpuBits s)) •
          Iris.toAgree (DiscreteVal.mk (V.stateCpuBits s)) = ag :=
        Option.some.inj hag
      rw [Iris.Agree.idemp] at heq; exact heq.symm

theorem stateInterpOomMonCore_ownFragCore_rel_va_sig_inv_mon_hw {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       V.stateInv s ∧
       MachineRelPropOomCore V allowOom s b ∧
       ExclMonOptRel mon b.exclMon ∧
       HwMonRel V s b.hwMon⌝ := by
  have hop :
      iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) =
        UPred.ownM (Iris.ORA.op (authStateOomMonCore V allowOom mon s) (◯V b),
          (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) := by
    unfold StateInterpOomMonCore ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} ((Iris.ORA.op (authStateOomMonCore V allowOom mon s) (◯V b) : MachineURCore V),
      (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hv0.1

theorem stateInterpOomMonCore_ownFragCore_rel_va_sig_inv_mon {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       V.stateInv s ∧
       MachineRelPropOomCore V allowOom s b ∧
       ExclMonOptRel mon b.exclMon⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig_inv_mon_hw V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)

theorem stateInterpOomMonCore_ownFragCore_rel_va_sig_mon {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       MachineRelPropOomCore V allowOom s b ∧
       ExclMonOptRel mon b.exclMon⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig_inv_mon V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)

theorem stateInterpOomMonCore_ownFragCore_rel_va_sig_inv {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       V.stateInv s ∧
       MachineRelPropOomCore V allowOom s b⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig_inv_mon V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)

theorem stateInterpOomMonCore_ownFragCore_rel_va_sig {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       MachineRelPropOomCore V allowOom s b⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig_mon V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => ⟨h.1, h.2.1, h.2.2.1⟩)

theorem stateInterpOomMonCore_ownFragCore_inv {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢ ⌜V.stateInv s⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig_inv_mon V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => h.2.2.1)

theorem stateInterpOomMonCore_exclMon_eq {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom mon : Bool) (s : State)
    {b : MachineFragCore Regs LinuxUR} {val : Bool}
    (hb : b.exclMon = some (.excl ⟨some val⟩)) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢ ⌜mon = val⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig_mon V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => by have hm := h.2.2.2; rw [hb] at hm; exact hm)

theorem stateInterpOomCore_ownFragCore_rel_va_sig_inv {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       V.stateInv s ∧
       MachineRelPropOomCore V allowOom s b⌝ :=
  stateInterpOomMonCore_ownFragCore_rel_va_sig_inv V DivW allowOom false s b

theorem stateInterpMonCore_ownFragCore_rel_va_sig {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpMonCore V DivW mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       MachineRelPropCore V s b⌝ :=
  stateInterpOomMonCore_ownFragCore_rel_va_sig V DivW false mon s b

theorem stateInterpOomCore_ownFragCore_rel_va_sig {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       MachineRelPropOomCore V allowOom s b⌝ :=
  (stateInterpOomCore_ownFragCore_rel_va_sig_inv V DivW allowOom s b).trans
    (Iris.BI.pure_mono fun h => ⟨h.1, h.2.1, h.2.2.2⟩)

theorem stateInterpOomCore_ownFragCore_inv {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW b) ⊢ ⌜V.stateInv s⌝ :=
  (stateInterpOomCore_ownFragCore_rel_va_sig_inv V DivW allowOom s b).trans
    (Iris.BI.pure_mono fun h => h.2.2.1)

theorem stateInterpCore_ownFragCore_inv {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW b) ⊢ ⌜V.stateInv s⌝ :=
  stateInterpOomCore_ownFragCore_inv V DivW false s b

theorem stateInterpCore_ownFragCore_rel_va_sig {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
       SigStateInvCore (V.stateOs s) ∧
       MachineRelPropCore V s b⌝ :=
  stateInterpOomMonCore_ownFragCore_rel_va_sig V DivW false false s b

theorem stateInterpMonCore_ownFragCore_rel_va {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpMonCore V DivW mon s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧ MachineRelPropCore V s b⌝ :=
  (stateInterpMonCore_ownFragCore_rel_va_sig V DivW mon s b).trans (Iris.BI.pure_mono fun h => ⟨h.1, h.2.2⟩)

theorem stateInterpCore_ownFragCore_rel_va {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW b) ⊢
      ⌜UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧ MachineRelPropCore V s b⌝ :=
  stateInterpMonCore_ownFragCore_rel_va V DivW false s b

theorem stateInterpMonCore_ownFragCore_rel {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpMonCore V DivW mon s ∗ ownFragCore V DivW b) ⊢ ⌜MachineRelPropCore V s b⌝ :=
  (stateInterpMonCore_ownFragCore_rel_va V DivW mon s b).trans (Iris.BI.pure_mono And.right)

theorem stateInterpOomMonCore_ownFragCore_rel {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (mon : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW b) ⊢
      ⌜MachineRelPropOomCore V allowOom s b⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel_va_sig V DivW allowOom mon s b).trans
    (Iris.BI.pure_mono fun h => h.2.2)

theorem stateInterpOomCore_ownFragCore_rel {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW b) ⊢
      ⌜MachineRelPropOomCore V allowOom s b⌝ :=
  stateInterpOomMonCore_ownFragCore_rel V DivW allowOom false s b

theorem stateInterpCore_ownFragCore_rel {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (s : State) (b : MachineFragCore Regs LinuxUR) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW b) ⊢ ⌜MachineRelPropCore V s b⌝ :=
  stateInterpMonCore_ownFragCore_rel V DivW false s b

theorem stateInterpOomMonCore_fragDataMem_rel {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom mon : Bool) (s : State) (dm : BitVec 64 → Option DataCellUR) :
    iprop(StateInterpOomMonCore V DivW allowOom mon s ∗ ownFragCore V DivW (fragDataMemCore dm)) ⊢
      ⌜DataMemRel (V.stateMem s) dm⌝ :=
  (stateInterpOomMonCore_ownFragCore_rel V DivW allowOom mon s (fragDataMemCore dm)).trans
    (Iris.BI.pure_mono fun hrel => hrel.2.2.1)

theorem stateInterpOomCore_fragDataMem_rel {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (s : State) (dm : BitVec 64 → Option DataCellUR) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW (fragDataMemCore dm)) ⊢
      ⌜DataMemRel (V.stateMem s) dm⌝ :=
  stateInterpOomMonCore_fragDataMem_rel V DivW allowOom false s dm

theorem ownFragCore_invalid_oom {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR}
    (h : ∀ s allowOom, ¬ MachineRelPropOomCore V allowOom s b) :
    ownFragCore V DivW b ⊢ False := by
  apply UPred.ownM_invalid
  rintro ⟨⟨⟨⟨s, allowOom, _⟩⟩, hs⟩, _⟩
  exact h s allowOom hs.2.2.2.1

theorem ownFragCore_invalid {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR} [hb : FragOomNeutral b]
    (h : ∀ s, ¬ MachineRelPropCore V s b) :
    ownFragCore V DivW b ⊢ False :=
  ownFragCore_invalid_oom V DivW fun s _ hrel => by
    have hstrip := machineRelPropOomCore_stripOom V hrel
    have heq : b.stripOom = b :=
      MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl
        hb.physBudget_eq.symm rfl rfl rfl rfl rfl rfl
        hb.vaSlots_eq.symm rfl rfl rfl rfl rfl hb.oomMode_eq.symm
    rw [heq] at hstrip
    exact h s hstrip

/-! ## 8. Dynamic Ghost Allocation & Updates in `WorldURCore` -/

theorem ownGhostSlotCore_alloc {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : GhostSchemaRaw) (x : GhostSlotCMRA s) (hv : ✓ x) :
    (iprop(emp) : Iris.UPred (WorldURCore V DivW)) ⊢ |==> ∃ γ : Nat, ownGhostSlotCore V DivW s γ x := by
  have hemp : (iprop(emp) : Iris.UPred (WorldURCore V DivW)) = UPred.ownM Iris.UORA.unit :=
    (UPred.ownM_unit'.to_eq.trans Iris.BI.true_emp.to_eq).symm
  rw [hemp]
  have hupdP : (Iris.UORA.unit : WorldURCore V DivW) ~~>:
      fun w => ∃ γ : Nat, w = ghostWorldCore V DivW (ghostSingleton s γ x) := by
    refine Iris.UpdateP.total.mpr fun n wf hwf => ?_
    rcases wf with ⟨mf, sf, gf⟩
    obtain ⟨γ, hfree⟩ := (gf s).exists_fresh
    refine ⟨ghostWorldCore V DivW (ghostSingleton s γ x), ⟨γ, rfl⟩, ?_⟩
    refine ⟨hwf.1, hwf.2.1, fun s' => ?_⟩
    have hgfvalid : ✓{n} ((Iris.UORA.unit : GhostUR) • gf) := hwf.2.2
    rw [Iris.UORA.unit_left_id] at hgfvalid
    change ✓{n} (ghostSingleton s γ x s' • gf s')
    unfold ghostSingleton
    by_cases hs : s = s'
    · subst hs
      rw [Iris.discreteFunSingleton_self]
      intro k
      change ✓{n} (((Iris.GenMap.singleton γ x).car k) • ((gf s).car k))
      by_cases hk : γ = k
      · subst hk
        rw [Iris.GenMap.singleton_map_in, hfree]
        exact hv.validN
      · rw [Iris.GenMap.singleton_map_none (Ne.symm hk)]
        exact hgfvalid s k
    · rw [Iris.discreteFunSingleton_of_ne _ hs, Iris.UORA.unit_left_id]
      exact hgfvalid s'
  refine (UPred.bupd_ownM_updateP _ _ hupdP).trans ?_
  apply Iris.BIUpdate.mono
  refine Iris.BI.exists_elim fun w => ?_
  refine Iris.BI.pure_elim_left fun ⟨γ, hw⟩ => ?_
  subst hw
  exact Iris.BI.exists_intro (Ψ := fun γ' : Nat => ownGhostSlotCore V DivW s γ' x) γ

theorem ownGhostSlotCore_bupd_update {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {s : GhostSchemaRaw} {γ : Nat} {x y : GhostSlotCMRA s} (hupd : x ~~> y) :
    ownGhostSlotCore V DivW s γ x ⊢ |==> ownGhostSlotCore V DivW s γ y := by
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ Iris.Update.id ?_)
  refine Iris.Update.total.mpr fun n gf hgf s' => ?_
  have hvalid : ✓{n} (ghostSingleton s γ x s' • gf s') := hgf s'
  change ✓{n} (ghostSingleton s γ y s' • gf s')
  unfold ghostSingleton at hvalid ⊢
  by_cases hs : s = s'
  · subst hs
    rw [Iris.discreteFunSingleton_self] at hvalid ⊢
    intro k
    have hvk : ✓{n} (((Iris.GenMap.singleton γ x).car k) • ((gf s).car k)) := hvalid k
    change ✓{n} (((Iris.GenMap.singleton γ y).car k) • ((gf s).car k))
    by_cases hk : γ = k
    · subst hk
      rw [Iris.GenMap.singleton_map_in] at hvk ⊢
      revert hvk
      cases (gf s).car γ with
      | none => exact hupd n none
      | some z => exact hupd n (some z)
    · rw [Iris.GenMap.singleton_map_none (Ne.symm hk)] at hvk ⊢
      exact hvk
  · rw [Iris.discreteFunSingleton_of_ne _ hs] at hvalid ⊢
    exact hvalid

theorem ownGhostSlotCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : GhostSchemaRaw) (γ : Nat) (x y : GhostSlotCMRA s) :
    ownGhostSlotCore V DivW s γ (x • y) =
      iprop(ownGhostSlotCore V DivW s γ x ∗ ownGhostSlotCore V DivW s γ y) := by
  unfold ownGhostSlotCore ghostWorldCore
  rw [← (UPred.ownM_op _ _).to_eq]
  congr 1
  refine Prod.ext (Iris.UORA.unit_left_id.symm)
    (Prod.ext (Iris.UORA.unit_left_id.symm) ?_)
  funext s'
  show ghostSingleton s γ (x • y) s' =
    Iris.ORA.op (ghostSingleton s γ x s') (ghostSingleton s γ y s')
  unfold ghostSingleton
  by_cases hs : s = s'
  · subst hs
    rw [Iris.discreteFunSingleton_self, Iris.discreteFunSingleton_self,
      Iris.discreteFunSingleton_self]
    exact (Iris.GenMap.singleton_map_op (GhostSlotCMRA s) γ x y).symm
  · rw [Iris.discreteFunSingleton_of_ne _ hs, Iris.discreteFunSingleton_of_ne _ hs,
      Iris.discreteFunSingleton_of_ne _ hs]
    exact Iris.UORA.unit_left_id.symm

theorem ownGhostSlotCore_validN_zero {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {s : GhostSchemaRaw} {γ : Nat} {x : GhostSlotCMRA s} :
    ownGhostSlotCore V DivW s γ x ⊢ ⌜✓{0} x⌝ := by
  intro n w hw
  have hv0 : ✓{0} ghostWorldCore V DivW (ghostSingleton s γ x) :=
    Iris.ORA.validN_of_ordN (hw.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) w.property)
  have hslot : ✓{0} ((ghostSingleton s γ x s).car γ) := hv0.2.2 s γ
  unfold ghostSingleton at hslot
  rw [Iris.discreteFunSingleton_self] at hslot
  exact Iris.GenMap.validN_singleton_map_in (GhostSlotCMRA s) γ x 0 hslot

theorem coreId_ownGhostSlotCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {s : GhostSchemaRaw} {γ : Nat} {x : GhostSlotCMRA s} [hx : Iris.ORA.CoreId x] :
    Iris.ORA.CoreId (ghostWorldCore V DivW (ghostSingleton s γ x)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨Iris.UORA.pcore_unit,
      Iris.Prod.pcore_eq_some.mpr ⟨Iris.UORA.pcore_unit, ?_⟩⟩
    refine congrArg some ?_
    funext s'
    change Iris.ORA.core (ghostSingleton s γ x s') = ghostSingleton s γ x s'
    unfold ghostSingleton
    by_cases hs : s = s'
    · subst hs
      rw [Iris.discreteFunSingleton_self]
      apply Iris.GenMap.ext
      funext k
      change Iris.ORA.core ((Iris.GenMap.singleton γ x).car k) = (Iris.GenMap.singleton γ x).car k
      by_cases hk : γ = k
      · subst hk
        rw [Iris.GenMap.singleton_map_in]
        exact hx.core_id
      · rw [Iris.GenMap.singleton_map_none (Ne.symm hk)]
        rfl
    · rw [Iris.discreteFunSingleton_of_ne _ hs]
      exact Iris.ORA.core_eqv_self (Iris.UORA.unit : Iris.GenMap (GhostSlotCMRA s'))

/-! ## 9. `StopTraceURCore` Updates, Persistence, Agreement, & `NoStopUPredCore` -/

theorem stopTraceWorldCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (x y : StopTraceURCore State DivW) :
    stopTraceWorldCore V DivW (x • y) =
      stopTraceWorldCore V DivW x • stopTraceWorldCore V DivW y := by
  refine Prod.ext Iris.UORA.unit_left_id.symm (Prod.ext rfl Iris.UORA.unit_left_id.symm)

private instance instCoreIdOptionAgree {α : Type} (mx : Option (Iris.Agree (DiscreteVal α))) :
    Iris.ORA.CoreId mx where
  core_id := by
    cases mx with
    | none => exact Iris.UORA.pcore_unit
    | some ag => exact congrArg (some ∘ some) (Iris.ORA.core_eqv_self ag)

private instance instCoreIdTraceMap {State : Type}
    (m : Nat → Option (Iris.Agree (DiscreteVal State))) :
    Iris.ORA.CoreId m where
  core_id := by
    refine congrArg some (funext fun idx => ?_)
    cases m idx with
    | none => rfl
    | some ag => exact congrArg some (Iris.ORA.core_eqv_self ag)

private instance instCoreIdEffFragCoreUnit {DivW : Type} :
    Iris.ORA.CoreId ({} : EffFragCore DivW) where
  core_id := Iris.UORA.pcore_unit

theorem coreId_stopTraceWorldCore_fragStopTraceMon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredMonCore State) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragStopTraceMonCore onStop)) := by
  unfold stopTraceWorldCore fragStopTraceMonCore
  infer_instance

theorem coreId_stopTraceWorldCore_fragStopTrace {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredCore State) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragStopTraceCore onStop)) :=
  coreId_stopTraceWorldCore_fragStopTraceMon V DivW (fun _ => onStop)

theorem coreId_stopTraceWorldCore_fragOomStopMon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onOomStop : Bool → State → Prop) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragOomStopMonCore onOomStop)) := by
  unfold stopTraceWorldCore fragOomStopMonCore
  infer_instance

theorem coreId_stopTraceWorldCore_fragStopAllowed {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : State → Prop) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragStopAllowedCore onStop)) :=
  coreId_stopTraceWorldCore_fragStopTrace V DivW _

theorem coreId_stopTraceWorldCore_fragOomStop {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onOomStop : State → Prop) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragOomStopCore onOomStop)) :=
  coreId_stopTraceWorldCore_fragOomStopMon V DivW (fun _ => onOomStop)

theorem coreId_stopTraceWorldCore_fragHorizon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (M : Nat) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragHorizonCore M)) := by
  unfold stopTraceWorldCore fragHorizonCore
  infer_instance

theorem coreId_stopTraceWorldCore_fragOomDm {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (dm : BitVec 64 → Option DataCellUR) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragOomDmCore dm)) := by
  unfold stopTraceWorldCore fragOomDmCore
  infer_instance

theorem coreId_stopTraceWorldCore_fragTraceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (idx : Nat) (st : State) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragTraceAtCore idx st)) := by
  unfold stopTraceWorldCore fragTraceAtCore
  infer_instance

private theorem coreId_effFragCore_of_coreVal {DivW : Type} {f : EffFragCore DivW}
    (h : EffFragCore.coreVal f = f) :
    Iris.ORA.CoreId f where
  core_id := congrArg some h

private theorem coreId_stopTraceWorldCore_fragEff {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {f : EffFragCore DivW} (h : EffFragCore.coreVal f = f) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragEffCore f)) := by
  haveI : Iris.ORA.CoreId f := coreId_effFragCore_of_coreVal h
  unfold stopTraceWorldCore fragEffCore
  infer_instance

theorem coreId_stopTraceWorldCore_fragDit_discard {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (d : Bool) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragDitCore .discard d)) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by
    apply EffFragCore.ext
    · rfl
    · rfl
    · rfl
    · exact Iris.OFE.Discrete.discrete_0
        ((Iris.ORA.core_eqv_self (some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk d)))).dist (n := 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl)

theorem coreId_stopTraceWorldCore_fragEffectsIgnored {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW fragEffectsIgnoredCore) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by apply EffFragCore.ext <;> rfl)

theorem coreId_stopTraceWorldCore_fragCtTraceIgnored {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW fragCtTraceIgnoredCore) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by apply EffFragCore.ext <;> rfl)

theorem coreId_stopTraceWorldCore_fragSyscallTraceIgnored {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW fragSyscallTraceIgnoredCore) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by apply EffFragCore.ext <;> rfl)

theorem coreId_stopTraceWorldCore_fragMemCap {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (cap : Option Nat) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragMemCapCore cap)) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by
    apply EffFragCore.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Iris.OFE.Discrete.discrete_0
        ((Iris.ORA.core_eqv_self (some (Iris.toAgree (DiscreteVal.mk cap)))).dist (n := 0))
    · rfl
    · rfl
    · rfl
    · rfl)

theorem coreId_stopTraceWorldCore_fragEffSynced {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (synced : Bool := true) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW (fragEffSyncedCore synced)) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by
    apply EffFragCore.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Iris.OFE.Discrete.discrete_0
        ((Iris.ORA.core_eqv_self (some (Iris.toAgree (DiscreteVal.mk synced)))).dist (n := 0)))

theorem coreId_stopTraceWorldCore_fragMemCreditsUnbounded {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW fragMemCreditsUnboundedCore) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by apply EffFragCore.ext <;> rfl)

theorem coreId_stopTraceWorldCore_fragEffErased {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) :
    Iris.ORA.CoreId (stopTraceWorldCore V DivW fragEffErasedCore) :=
  coreId_stopTraceWorldCore_fragEff V DivW (by apply EffFragCore.ext <;> rfl)

theorem fragEffCore_op {State DivW : Type} (f1 f2 : EffFragCore DivW) :
    (fragEffCore (State := State) (f1 • f2)) = fragEffCore f1 • fragEffCore f2 := by
  unfold fragEffCore
  rfl

theorem ownEffFragCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f1 f2 : EffFragCore DivW) :
    ownEffFragCore V DivW (f1 • f2) =
      iprop(ownEffFragCore V DivW f1 ∗ ownEffFragCore V DivW f2) := by
  unfold ownEffFragCore
  rw [fragEffCore_op, stopTraceWorldCore_op, (UPred.ownM_op _ _).to_eq]

theorem ownEffFragCore_unit {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    ownEffFragCore V DivW ({} : EffFragCore DivW) = iprop(emp) := by
  unfold ownEffFragCore fragEffCore stopTraceWorldCore
  exact UPred.ownM_unit'.to_eq.trans Iris.BI.true_emp.to_eq

theorem ownMemCreditsCore_zero {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    ownMemCreditsCore V DivW 0 = iprop(emp) :=
  ownEffFragCore_unit V DivW

theorem ownMemCreditsCore_add {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (a b : Nat) :
    ownMemCreditsCore V DivW (a + b) =
      iprop(ownMemCreditsCore V DivW a ∗ ownMemCreditsCore V DivW b) := by
  have heq : ({ memCred := .finite (a + b) } : EffFragCore DivW) =
      ({ memCred := .finite a } : EffFragCore DivW) • ({ memCred := .finite b } : EffFragCore DivW) := by
    apply EffFragCore.ext <;> rfl
  change ownEffFragCore V DivW ({ memCred := .finite (a + b) } : EffFragCore DivW) = _
  rw [heq, ownEffFragCore_op]
  rfl

theorem ownMemCreditsUnboundedCore_split {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (k : Nat) :
    ownMemCreditsUnboundedCore V DivW =
      iprop(ownMemCreditsUnboundedCore V DivW ∗ ownMemCreditsCore V DivW k) := by
  have heq : ({ memCred := .unbounded } : EffFragCore DivW) =
      ({ memCred := .unbounded } : EffFragCore DivW) • ({ memCred := .finite k } : EffFragCore DivW) := by
    apply EffFragCore.ext <;> rfl
  change ownEffFragCore V DivW ({ memCred := .unbounded } : EffFragCore DivW) = _
  rw [heq, ownEffFragCore_op]
  rfl

theorem ownMemSpentCore_zero {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    ownMemSpentCore V DivW 0 = iprop(emp) :=
  ownEffFragCore_unit V DivW

theorem ownMemSpentCore_add {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (a b : Nat) :
    ownMemSpentCore V DivW (a + b) =
      iprop(ownMemSpentCore V DivW a ∗ ownMemSpentCore V DivW b) := by
  have heq : ({ memSpent := ⟨a + b⟩ } : EffFragCore DivW) =
      ({ memSpent := ⟨a⟩ } : EffFragCore DivW) • ({ memSpent := ⟨b⟩ } : EffFragCore DivW) := by
    apply EffFragCore.ext <;> rfl
  change ownEffFragCore V DivW ({ memSpent := ⟨a + b⟩ } : EffFragCore DivW) = _
  rw [heq, ownEffFragCore_op]
  rfl

theorem ownDitCore_split_own {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (q1 q2 : Iris.Qp) (d : Bool) :
    ownDitCore V DivW (.own (q1 + q2)) d =
      iprop(ownDitCore V DivW (.own q1) d ∗ ownDitCore V DivW (.own q2) d) := by
  have heq : ({ dit := some (.own (q1 + q2), Iris.toAgree ⟨d⟩) } : EffFragCore DivW) =
      ({ dit := some (.own q1, Iris.toAgree ⟨d⟩) } : EffFragCore DivW) •
      ({ dit := some (.own q2, Iris.toAgree ⟨d⟩) } : EffFragCore DivW) := by
    apply EffFragCore.ext
    · rfl
    · rfl
    · rfl
    · change some (Iris.DFrac.own (q1 + q2), Iris.toAgree (DiscreteVal.mk d)) =
        some (Iris.DFrac.own q1 • Iris.DFrac.own q2,
          Iris.toAgree (DiscreteVal.mk d) • Iris.toAgree (DiscreteVal.mk d))
      rw [Iris.Agree.idemp]
      rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  change ownEffFragCore V DivW ({ dit := some (.own (q1 + q2), Iris.toAgree ⟨d⟩) } : EffFragCore DivW) = _
  rw [heq, ownEffFragCore_op]
  rfl

theorem ownEffErasedCore_to_channels {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) :
    ownEffErasedCore V DivW ⊢
      iprop(ownEffectsIgnoredCore V DivW ∗ ownCtTraceIgnoredCore V DivW ∗
        ownSyscallTraceIgnoredCore V DivW ∗ ownMemCreditsUnboundedCore V DivW) := by
  have heq : (erasedEffFragCore : EffFragCore DivW) =
      ({ eff := .ignored } : EffFragCore DivW) •
      (({ ct := .ignored } : EffFragCore DivW) •
      (({ sysc := .ignored } : EffFragCore DivW) •
      (({ memCred := .unbounded } : EffFragCore DivW) •
       ({ erasedLock := true } : EffFragCore DivW)))) := by
    apply EffFragCore.ext <;> rfl
  change ownEffFragCore V DivW erasedEffFragCore ⊢ _
  rw [heq, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op]
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
  intro n x ⟨x1, x2, hx, h1, _⟩
  exact Iris.UPred.mono _ h1 ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left n x1 x2)).trans hx) (Nat.le_refl n)

private theorem authStopTraceEffMonCore_op_unit {State DivW : Type} (onStop : StopPredMonCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) (synced : Bool := false) :
    Iris.ORA.op (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon synced)
      (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)) =
      authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon synced := by
  show Iris.View.mk _ _ = Iris.View.mk _ _
  congr 1

theorem stopTraceEffInterpMonCore_step_update_untracked {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff delta : List (Effect DivW)) (s' : State) (horizon : Option Nat := none) :
    StopTraceEffInterpMonCore V DivW onStop tr false eff false none horizon ⊢
      |==> StopTraceEffInterpMonCore V DivW onStop (tr ++ [s']) false (eff ++ delta) false none horizon := by
  have hop_in :
      StopTraceEffInterpMonCore V DivW onStop tr false eff false none horizon =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr false eff false none horizon)
            (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)))) := by
    unfold StopTraceEffInterpMonCore
    exact congrArg (fun x => UPred.ownM (stopTraceWorldCore V DivW x))
      (authStopTraceEffMonCore_op_unit onStop tr false eff false none horizon).symm
  have hop_out :
      StopTraceEffInterpMonCore V DivW onStop (tr ++ [s']) false (eff ++ delta) false none horizon =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop (tr ++ [s']) false (eff ++ delta) false none horizon)
            (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)))) := by
    unfold StopTraceEffInterpMonCore
    exact congrArg (fun x => UPred.ownM (stopTraceWorldCore V DivW x))
      (authStopTraceEffMonCore_op_unit onStop (tr ++ [s']) false (eff ++ delta) false none horizon).symm
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, ?_, hr.2.2.2⟩
  intro idx ag hbf
  obtain ⟨st, hdist, hget⟩ := hr.2.2.1 idx ag hbf
  have hget' : tr[idx]? = some st := hget
  have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp hget').1
  refine ⟨st, hdist, ?_⟩
  show (tr ++ [s'])[idx]? = some st
  rw [List.getElem?_append_left hlt]
  exact hget'

theorem stopTraceEffInterpCore_step_update_untracked {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff delta : List (Effect DivW)) (s' : State) (horizon : Option Nat := none) :
    StopTraceEffInterpCore V DivW onStop tr false eff false none horizon ⊢
      |==> StopTraceEffInterpCore V DivW onStop (tr ++ [s']) false (eff ++ delta) false none horizon :=
  stopTraceEffInterpMonCore_step_update_untracked V DivW (fun _ => onStop) tr eff delta s' horizon

theorem stopTraceEffInterpMonCore_step_update_general {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff delta : List (Effect DivW)) (oldDit newDit : Bool) (memCap : Option Nat) (s' : State)
    (fPre fPost : EffFragCore DivW) {synced : Bool}
    (hupd : ∀ bf : EffFragCore DivW,
      EffFragRelCore ⟨eff, oldDit, memCap, synced⟩ (fPre • bf) →
      EffFragRelCore ⟨eff ++ delta, newDit, memCap, synced⟩ (fPost • bf))
    (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff oldDit memCap horizon synced ∗ ownEffFragCore V DivW fPre) ⊢
      |==> iprop(StopTraceEffInterpMonCore V DivW onStop (tr ++ [s']) true (eff ++ delta) newDit memCap horizon synced ∗
        ownEffFragCore V DivW fPost) := by
  have hop_in :
      iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff oldDit memCap horizon synced ∗ ownEffFragCore V DivW fPre) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr true eff oldDit memCap horizon synced) (fragEffCore fPre))) := by
    unfold StopTraceEffInterpMonCore ownEffFragCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  have hop_out :
      iprop(StopTraceEffInterpMonCore V DivW onStop (tr ++ [s']) true (eff ++ delta) newDit memCap horizon synced ∗
        ownEffFragCore V DivW fPost) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop (tr ++ [s']) true (eff ++ delta) newDit memCap horizon synced)
            (fragEffCore fPost))) := by
    unfold StopTraceEffInterpMonCore ownEffFragCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, ?_, hupd bf.2 hr.2.2.2⟩
  intro idx ag hbf12
  obtain ⟨st, hdist, hget⟩ := hr.2.2.1 idx ag hbf12
  have hget' : tr[idx]? = some st := hget
  have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp hget').1
  refine ⟨st, hdist, ?_⟩
  show (tr ++ [s'])[idx]? = some st
  rw [List.getElem?_append_left hlt]
  exact hget'

theorem stopTraceEffInterpCore_step_update_general {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff delta : List (Effect DivW)) (oldDit newDit : Bool) (memCap : Option Nat) (s' : State)
    (fPre fPost : EffFragCore DivW) {synced : Bool}
    (hupd : ∀ bf : EffFragCore DivW,
      EffFragRelCore ⟨eff, oldDit, memCap, synced⟩ (fPre • bf) →
      EffFragRelCore ⟨eff ++ delta, newDit, memCap, synced⟩ (fPost • bf))
    (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff oldDit memCap horizon synced ∗ ownEffFragCore V DivW fPre) ⊢
      |==> iprop(StopTraceEffInterpCore V DivW onStop (tr ++ [s']) true (eff ++ delta) newDit memCap horizon synced ∗
        ownEffFragCore V DivW fPost) :=
  stopTraceEffInterpMonCore_step_update_general V DivW (fun _ => onStop) tr eff delta oldDit newDit
    memCap s' fPre fPost hupd horizon

theorem stopTraceEffInterpMonCore_ownEffFrag_extract {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (f : EffFragCore DivW)
    {φ : Prop} {synced : Bool}
    (h : EffFragRelCore ⟨eff, dit, memCap, synced⟩ f → φ) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap horizon synced ∗ ownEffFragCore V DivW f) ⊢ ⌜φ⌝ := by
  have hop :
      iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap horizon synced ∗ ownEffFragCore V DivW f) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr true eff dit memCap horizon synced) (fragEffCore f))) := by
    unfold StopTraceEffInterpMonCore ownEffFragCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffMonCore onStop tr true eff dit memCap horizon synced) (fragEffCore f)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  exact h hrel.2.2.2

theorem stopTraceEffInterpCore_ownEffFrag_extract {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (f : EffFragCore DivW)
    {φ : Prop} {synced : Bool}
    (h : EffFragRelCore ⟨eff, dit, memCap, synced⟩ f → φ) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap horizon synced ∗ ownEffFragCore V DivW f) ⊢ ⌜φ⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW (fun _ => onStop) tr eff dit memCap f h horizon

/-- Untracked `StopTraceInterpHMonCore` can allocate the persistent `ownEffErasedCore` token via a
    frame-preserving update. -/
theorem stopTraceInterpHMonCore_alloc_effErased {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredMonCore State) (horizon : Option Nat) (tr : List State) :
    StopTraceInterpHMonCore V DivW onStop horizon tr ⊢
      |==> iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownEffErasedCore V DivW) := by
  have hop_in :
      StopTraceInterpHMonCore V DivW onStop horizon tr =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceHMonCore onStop horizon tr)
            (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)))) := by
    unfold StopTraceInterpHMonCore authStopTraceHMonCore
    exact congrArg (fun x => UPred.ownM (stopTraceWorldCore V DivW x))
      (authStopTraceEffMonCore_op_unit onStop tr false [] false none horizon).symm
  have hop_out :
      iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownEffErasedCore V DivW) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceHMonCore onStop horizon tr) fragEffErasedCore)) := by
    unfold StopTraceInterpHMonCore ownEffErasedCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_out, hop_in]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have hbf : bf.2.isErasedOnly := by
    have hunit := hr.2.2.2
    change (Iris.UORA.unit • bf.2).isErasedOnly at hunit
    rw [Iris.UORA.unit_left_id] at hunit
    exact hunit
  have her : (erasedEffFragCore : EffFragCore DivW).isErasedOnly :=
    ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, rfl, rfl, rfl⟩
  exact EffFragCore.isErasedOnly_op her hbf

/-- Untracked `StopTraceInterpHCore` can allocate the persistent `ownEffErasedCore` token via a
    frame-preserving update. -/
theorem stopTraceInterpHCore_alloc_effErased {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredCore State) (horizon : Option Nat) (tr : List State) :
    StopTraceInterpHCore V DivW onStop horizon tr ⊢
      |==> iprop(StopTraceInterpHCore V DivW onStop horizon tr ∗ ownEffErasedCore V DivW) :=
  stopTraceInterpHMonCore_alloc_effErased V DivW (fun _ => onStop) horizon tr

/-- Under persistent `ownEffErasedCore`, tracked `StopTraceEffInterpMonCore` updates cleanly to
    untracked `StopTraceInterpHMonCore`. -/
theorem stopTraceEffInterpMonCore_to_untracked_of_erased {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (horizon : Option Nat)
    (synced : Bool := false) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap horizon synced ∗ ownEffErasedCore V DivW) ⊢
      |==> iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownEffErasedCore V DivW) := by
  have hop_in :
      iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap horizon synced ∗ ownEffErasedCore V DivW) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr true eff dit memCap horizon synced) fragEffErasedCore)) := by
    unfold StopTraceEffInterpMonCore ownEffErasedCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  have hop_out :
      iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownEffErasedCore V DivW) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceHMonCore onStop horizon tr) fragEffErasedCore)) := by
    unfold StopTraceInterpHMonCore ownEffErasedCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  exact hr.2.2.2.2.2.2.2.2.2.2.1 rfl

/-- Under persistent `ownEffErasedCore`, tracked `StopTraceEffInterpCore` updates cleanly to
    untracked `StopTraceInterpHCore`. -/
theorem stopTraceEffInterpCore_to_untracked_of_erased {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (horizon : Option Nat)
    (synced : Bool := false) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap horizon synced ∗ ownEffErasedCore V DivW) ⊢
      |==> iprop(StopTraceInterpHCore V DivW onStop horizon tr ∗ ownEffErasedCore V DivW) :=
  stopTraceEffInterpMonCore_to_untracked_of_erased V DivW (fun _ => onStop) tr eff dit memCap horizon synced

theorem stopTraceEffInterpMonCore_ownEffects_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff1 eff2 : List (Effect DivW)) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff1 dit memCap ∗ ownEffectsCore V DivW eff2) ⊢
      ⌜eff1 = eff2⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff1 dit memCap { eff := .own eff2 } fun hr => hr.1

theorem stopTraceEffInterpCore_ownEffects_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff1 eff2 : List (Effect DivW)) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff1 dit memCap ∗ ownEffectsCore V DivW eff2) ⊢
      ⌜eff1 = eff2⌝ :=
  stopTraceEffInterpMonCore_ownEffects_agree V DivW (fun _ => onStop) tr eff1 eff2 dit memCap

theorem stopTraceEffInterpMonCore_ownCtTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff ct : List (Effect DivW)) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap ∗ ownCtTraceCore V DivW ct) ⊢
      ⌜ctTrace? eff = some ct⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff dit memCap { ct := .own ct } fun hr => hr.2.1

theorem stopTraceEffInterpCore_ownCtTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff ct : List (Effect DivW)) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap ∗ ownCtTraceCore V DivW ct) ⊢
      ⌜ctTrace? eff = some ct⌝ :=
  stopTraceEffInterpMonCore_ownCtTrace_agree V DivW (fun _ => onStop) tr eff ct dit memCap

theorem stopTraceEffInterpMonCore_ownSyscallTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (st : List SyscallEvent) (dit : Bool := false)
    (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap ∗ ownSyscallTraceCore V DivW st) ⊢
      ⌜syscallTrace eff = st⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff dit memCap { sysc := .own st } fun hr => hr.2.2.1

theorem stopTraceEffInterpCore_ownSyscallTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (st : List SyscallEvent) (dit : Bool := false)
    (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap ∗ ownSyscallTraceCore V DivW st) ⊢
      ⌜syscallTrace eff = st⌝ :=
  stopTraceEffInterpMonCore_ownSyscallTrace_agree V DivW (fun _ => onStop) tr eff st dit memCap

theorem stopTraceEffInterpMonCore_ownDit_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (d1 : Bool) (dq : Iris.DFrac) (d2 : Bool)
    (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff d1 memCap ∗ ownDitCore V DivW dq d2) ⊢
      ⌜d1 = d2⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff d1 memCap
    { dit := some (dq, Iris.toAgree ⟨d2⟩) } fun hr => by
      have heq : (⟨d2⟩ : DiscreteVal Bool) = ⟨d1⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm

theorem stopTraceEffInterpCore_ownDit_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (d1 : Bool) (dq : Iris.DFrac) (d2 : Bool)
    (memCap : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff d1 memCap ∗ ownDitCore V DivW dq d2) ⊢
      ⌜d1 = d2⌝ :=
  stopTraceEffInterpMonCore_ownDit_agree V DivW (fun _ => onStop) tr eff d1 dq d2 memCap

theorem stopTraceEffInterpMonCore_ownMemCap_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap1 memCap2 : Option Nat) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap1 ∗ ownMemCapCore V DivW memCap2) ⊢
      ⌜memCap1 = memCap2⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff dit memCap1
    { memCap := some (Iris.toAgree ⟨memCap2⟩) } fun hr => by
      have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨memCap2⟩) rfl
      have heq : (⟨memCap2⟩ : DiscreteVal (Option Nat)) = ⟨memCap1⟩ :=
        Iris.Agree.toAgree_injN hdist
      exact (congrArg DiscreteVal.val heq).symm

theorem stopTraceEffInterpCore_ownMemCap_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap1 memCap2 : Option Nat) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap1 ∗ ownMemCapCore V DivW memCap2) ⊢
      ⌜memCap1 = memCap2⌝ :=
  stopTraceEffInterpMonCore_ownMemCap_agree V DivW (fun _ => onStop) tr eff dit memCap1 memCap2

theorem stopTraceEffInterpMonCore_ownMemCap_credits_le {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (B r : Nat) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap ∗
      (ownMemCapCore V DivW (some B) ∗ ownMemCreditsCore V DivW r)) ⊢
      ⌜memAccessBytes eff + r ≤ B⌝ := by
  have heq : iprop(ownMemCapCore V DivW (some B) ∗ ownMemCreditsCore V DivW r) =
      ownEffFragCore V DivW
        ({ memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r } : EffFragCore DivW) := by
    have hf : ({ memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r } : EffFragCore DivW) =
        ({ memCap := some (Iris.toAgree ⟨some B⟩) } : EffFragCore DivW) •
        ({ memCred := .finite r } : EffFragCore DivW) := by
      apply EffFragCore.ext
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact congrArg MemCredit.finite (Nat.zero_add r).symm
      · rfl
      · rfl
      · rfl
    rw [hf, ownEffFragCore_op]; rfl
  rw [heq]
  exact stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff dit memCap _ fun hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    exact hr.2.2.2.2.2.1

theorem stopTraceEffInterpCore_ownMemCap_credits_le {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (B r : Nat) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap ∗
      (ownMemCapCore V DivW (some B) ∗ ownMemCreditsCore V DivW r)) ⊢
      ⌜memAccessBytes eff + r ≤ B⌝ :=
  stopTraceEffInterpMonCore_ownMemCap_credits_le V DivW (fun _ => onStop) tr eff dit memCap B r

theorem stopTraceEffInterpMonCore_ownMemCap_le {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (B : Nat) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap ∗
      ownMemCapCore V DivW (some B)) ⊢
      ⌜memAccessBytes eff ≤ B⌝ := by
  have h0 := stopTraceEffInterpMonCore_ownMemCap_credits_le V DivW onStop tr eff dit memCap B 0
  rw [ownMemCreditsCore_zero, Iris.BI.sep_emp.to_eq] at h0
  exact h0.trans (Iris.BI.pure_mono fun h => by omega)

theorem stopTraceEffInterpCore_ownMemCap_le {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (B : Nat) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap ∗
      ownMemCapCore V DivW (some B)) ⊢
      ⌜memAccessBytes eff ≤ B⌝ :=
  stopTraceEffInterpMonCore_ownMemCap_le V DivW (fun _ => onStop) tr eff dit memCap B

theorem stopTraceEffInterpMonCore_ownMemSpent_le {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (k : Nat) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr true eff dit memCap ∗
      ownMemSpentCore V DivW k) ⊢
      ⌜k ≤ memAccessBytes eff⌝ :=
  stopTraceEffInterpMonCore_ownEffFrag_extract V DivW onStop tr eff dit memCap
    { memSpent := ⟨k⟩ } fun hr => hr.2.2.2.2.2.2.1

theorem stopTraceEffInterpCore_ownMemSpent_le {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (k : Nat) :
    iprop(StopTraceEffInterpCore V DivW onStop tr true eff dit memCap ∗
      ownMemSpentCore V DivW k) ⊢
      ⌜k ≤ memAccessBytes eff⌝ :=
  stopTraceEffInterpMonCore_ownMemSpent_le V DivW (fun _ => onStop) tr eff dit memCap k

theorem stopTraceInterpHMonCore_step_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredMonCore State) (horizon : Option Nat) (tr : List State)
    (s' : State) :
    StopTraceInterpHMonCore V DivW onStop horizon tr ⊢
      |==> StopTraceInterpHMonCore V DivW onStop horizon (tr ++ [s']) := by
  simpa [StopTraceInterpHMonCore, StopTraceEffInterpMonCore] using
    stopTraceEffInterpMonCore_step_update_untracked V DivW onStop tr [] [] s' horizon

theorem stopTraceInterpHCore_step_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredCore State) (horizon : Option Nat) (tr : List State)
    (s' : State) :
    StopTraceInterpHCore V DivW onStop horizon tr ⊢
      |==> StopTraceInterpHCore V DivW onStop horizon (tr ++ [s']) :=
  stopTraceInterpHMonCore_step_update V DivW (fun _ => onStop) horizon tr s'

theorem stopTraceInterpMonCore_step_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredMonCore State) (tr : List State) (s' : State) :
    StopTraceInterpMonCore V DivW onStop tr ⊢
      |==> StopTraceInterpMonCore V DivW onStop (tr ++ [s']) :=
  stopTraceInterpHMonCore_step_update V DivW onStop none tr s'

theorem stopTraceInterpCore_step_update {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onStop : StopPredCore State) (tr : List State) (s' : State) :
    StopTraceInterpCore V DivW onStop tr ⊢
      |==> StopTraceInterpCore V DivW onStop (tr ++ [s']) :=
  stopTraceInterpHCore_step_update V DivW onStop none tr s'

theorem stopTraceEffInterpMonCore_alloc_traceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredMonCore State} {tr : List State} {trackEff : Bool}
    {eff : List (Effect DivW)} {dit : Bool} {memCap : Option Nat} {horizon : Option Nat}
    {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ⊢
      |==> iprop(StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ∗
        ownTraceAtCore V DivW idx st) := by
  have hop_in :
      StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon)
            (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)))) := by
    unfold StopTraceEffInterpMonCore
    exact congrArg (fun x => UPred.ownM (stopTraceWorldCore V DivW x))
      (authStopTraceEffMonCore_op_unit onStop tr trackEff eff dit memCap horizon).symm
  have hop_out :
      iprop(StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ∗
        ownTraceAtCore V DivW idx st) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon)
            (fragTraceAtCore idx st))) := by
    unfold StopTraceEffInterpMonCore ownTraceAtCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_out, hop_in]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨?_, ?_, ?_, hr.2.2.2⟩
  · intro ag hbf1
    have hbf1' : ((Iris.UORA.unit : StopTraceFragURCore State DivW) • bf).1.1.1 = some ag := hbf1
    exact hr.1 ag hbf1'
  · intro ag hbf2
    have hbf2' : ((Iris.UORA.unit : StopTraceFragURCore State DivW) • bf).1.1.2 = some ag := hbf2
    exact hr.2.1 ag hbf2'
  · intro k ag hk
    change ((if k == idx then some (Iris.toAgree (DiscreteVal.mk st)) else none) • bf.1.2 k) =
      some ag at hk
    by_cases hki : k = idx
    · subst hki
      simp only [beq_self_eq_true, ↓reduceIte] at hk
      cases hbfk : bf.1.2 k with
      | none =>
        rw [hbfk] at hk
        injection hk with hk_eq
        subst hk_eq
        exact ⟨st, .rfl, hget⟩
      | some agf =>
        rw [hbfk] at hk
        injection hk with hk_eq
        subst hk_eq
        have hbfk' : ((Iris.UORA.unit : StopTraceFragURCore State DivW) • bf).1.2 k = some agf := hbfk
        obtain ⟨st', hdist', hget'⟩ := hr.2.2.1 k agf hbfk'
        have hst_eq : st' = st := by
          rw [hget] at hget'
          injection hget' with heq
          exact heq.symm
        subst st'
        refine ⟨st, ?_, hget⟩
        have hagf_eq : agf = Iris.toAgree (DiscreteVal.mk st) :=
          Iris.OFE.Discrete.discrete_0 hdist'
        rw [hagf_eq, Iris.Agree.idemp]
    · have hb : (k == idx) = false := beq_false_of_ne hki
      rw [hb] at hk
      have hk' : ((Iris.UORA.unit : StopTraceFragURCore State DivW) • bf).1.2 k = some ag := hk
      exact hr.2.2.1 k ag hk'

theorem stopTraceEffInterpCore_alloc_traceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredCore State} {tr : List State} {trackEff : Bool}
    {eff : List (Effect DivW)} {dit : Bool} {memCap : Option Nat} {horizon : Option Nat}
    {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceEffInterpCore V DivW onStop tr trackEff eff dit memCap horizon ⊢
      |==> iprop(StopTraceEffInterpCore V DivW onStop tr trackEff eff dit memCap horizon ∗
        ownTraceAtCore V DivW idx st) :=
  stopTraceEffInterpMonCore_alloc_traceAt V DivW (onStop := fun _ => onStop) hget

theorem stopTraceInterpHMonCore_alloc_traceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredMonCore State} {horizon : Option Nat} {tr : List State}
    {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceInterpHMonCore V DivW onStop horizon tr ⊢
      |==> iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownTraceAtCore V DivW idx st) :=
  stopTraceEffInterpMonCore_alloc_traceAt V DivW (dit := false) (memCap := none) (horizon := horizon) hget

theorem stopTraceInterpHCore_alloc_traceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredCore State} {horizon : Option Nat} {tr : List State}
    {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceInterpHCore V DivW onStop horizon tr ⊢
      |==> iprop(StopTraceInterpHCore V DivW onStop horizon tr ∗ ownTraceAtCore V DivW idx st) :=
  stopTraceInterpHMonCore_alloc_traceAt V DivW (onStop := fun _ => onStop) hget

theorem stopTraceInterpMonCore_alloc_traceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredMonCore State} {tr : List State} {idx : Nat} {st : State}
    (hget : tr[idx]? = some st) :
    StopTraceInterpMonCore V DivW onStop tr ⊢
      |==> iprop(StopTraceInterpMonCore V DivW onStop tr ∗ ownTraceAtCore V DivW idx st) :=
  stopTraceInterpHMonCore_alloc_traceAt V DivW hget

theorem stopTraceInterpCore_alloc_traceAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredCore State} {tr : List State} {idx : Nat} {st : State}
    (hget : tr[idx]? = some st) :
    StopTraceInterpCore V DivW onStop tr ⊢
      |==> iprop(StopTraceInterpCore V DivW onStop tr ∗ ownTraceAtCore V DivW idx st) :=
  stopTraceInterpHCore_alloc_traceAt V DivW hget

theorem stopTraceInterpHMonCore_alloc_horizon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredMonCore State} {M : Nat} {tr : List State} :
    StopTraceInterpHMonCore V DivW onStop (some M) tr ⊢
      |==> iprop(StopTraceInterpHMonCore V DivW onStop (some M) tr ∗ ownHorizonCore V DivW M) := by
  have hop_in :
      StopTraceInterpHMonCore V DivW onStop (some M) tr =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceHMonCore onStop (some M) tr)
            (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)))) := by
    unfold StopTraceInterpHMonCore
    exact congrArg (fun x => UPred.ownM (stopTraceWorldCore V DivW x))
      (authStopTraceEffMonCore_op_unit onStop tr false [] false none (some M)).symm
  have hop_out :
      iprop(StopTraceInterpHMonCore V DivW onStop (some M) tr ∗ ownHorizonCore V DivW M) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceHMonCore onStop (some M) tr) (fragHorizonCore M))) := by
    unfold StopTraceInterpHMonCore ownHorizonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_out, hop_in]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨hr.1, ?_, hr.2.2.1, hr.2.2.2⟩
  intro ag hag
  change (some (Iris.toAgree (DiscreteVal.mk (Sum.inl M : Sum Nat (BitVec 64 → Option DataCellUR)))) • bf.1.1.2) = some ag at hag
  cases hbfh : bf.1.1.2 with
  | none =>
    rw [hbfh] at hag
    injection hag with hag_eq
    subst hag_eq
    exact ⟨Sum.inl M, rfl, .rfl⟩
  | some agf =>
    rw [hbfh] at hag
    injection hag with hag_eq
    subst hag_eq
    have hbfh' : ((Iris.UORA.unit : StopTraceFragURCore State DivW) • bf).1.1.2 = some agf := hbfh
    obtain ⟨M', hM', hdist'⟩ := hr.2.1 agf hbfh'
    injection hM' with hMeq
    subst hMeq
    refine ⟨Sum.inl M, rfl, ?_⟩
    have hagf_eq : agf = Iris.toAgree (DiscreteVal.mk (Sum.inl M : Sum Nat (BitVec 64 → Option DataCellUR))) :=
      Iris.OFE.Discrete.discrete_0 hdist'
    rw [hagf_eq, Iris.Agree.idemp]

theorem stopTraceInterpHCore_alloc_horizon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {onStop : StopPredCore State} {M : Nat} {tr : List State} :
    StopTraceInterpHCore V DivW onStop (some M) tr ⊢
      |==> iprop(StopTraceInterpHCore V DivW onStop (some M) tr ∗ ownHorizonCore V DivW M) :=
  stopTraceInterpHMonCore_alloc_horizon V DivW (onStop := fun _ => onStop)

theorem stopTraceEffInterpMonCore_ownStopTraceMon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop1 onStop2 : StopPredMonCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop1 tr trackEff eff dit memCap horizon ∗
      ownStopTraceMonCore V DivW onStop2) ⊢
      ⌜onStop1 = onStop2⌝ := by
  have hop :
      iprop(StopTraceEffInterpMonCore V DivW onStop1 tr trackEff eff dit memCap horizon ∗
        ownStopTraceMonCore V DivW onStop2) =
        UPred.ownM (stopTraceWorldCore V DivW (Iris.ORA.op
          (authStopTraceEffMonCore onStop1 tr trackEff eff dit memCap horizon)
          (fragStopTraceMonCore onStop2))) := by
    unfold StopTraceEffInterpMonCore ownStopTraceMonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffMonCore onStop1 tr trackEff eff dit memCap horizon)
        (fragStopTraceMonCore onStop2)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  have hdist := hrel.1 (Iris.toAgree ⟨Sum.inl onStop2⟩) rfl
  have heq : DiscreteVal.mk (Sum.inl onStop2 : Sum (StopPredMonCore State) (Bool → State → Prop)) =
      DiscreteVal.mk (Sum.inl onStop1) :=
    Iris.Agree.toAgree_injN hdist
  injection heq with h
  injection h with hs
  exact hs.symm

theorem stopTraceEffInterpCore_ownStopTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop1 onStop2 : StopPredCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop1 tr trackEff eff dit memCap horizon ∗
      ownStopTraceCore V DivW onStop2) ⊢
      ⌜onStop1 = onStop2⌝ :=
  (stopTraceEffInterpMonCore_ownStopTraceMon_agree V DivW (fun _ => onStop1) (fun _ => onStop2)
    tr trackEff eff dit memCap horizon).trans (Iris.BI.pure_mono fun h => congrFun h false)

theorem stopTraceInterpHMonCore_ownStopTraceMon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop1 onStop2 : StopPredMonCore State)
    (horizon : Option Nat) (tr : List State) :
    iprop(StopTraceInterpHMonCore V DivW onStop1 horizon tr ∗ ownStopTraceMonCore V DivW onStop2) ⊢
      ⌜onStop1 = onStop2⌝ :=
  stopTraceEffInterpMonCore_ownStopTraceMon_agree V DivW onStop1 onStop2 tr false [] false none horizon

theorem stopTraceInterpHCore_ownStopTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop1 onStop2 : StopPredCore State)
    (horizon : Option Nat) (tr : List State) :
    iprop(StopTraceInterpHCore V DivW onStop1 horizon tr ∗ ownStopTraceCore V DivW onStop2) ⊢
      ⌜onStop1 = onStop2⌝ :=
  stopTraceEffInterpCore_ownStopTrace_agree V DivW onStop1 onStop2 tr false [] false none horizon

theorem stopTraceInterpMonCore_ownStopTraceMon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop1 onStop2 : StopPredMonCore State)
    (tr : List State) :
    iprop(StopTraceInterpMonCore V DivW onStop1 tr ∗ ownStopTraceMonCore V DivW onStop2) ⊢
      ⌜onStop1 = onStop2⌝ :=
  stopTraceInterpHMonCore_ownStopTraceMon_agree V DivW onStop1 onStop2 none tr

theorem stopTraceInterpCore_ownStopTrace_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop1 onStop2 : StopPredCore State)
    (tr : List State) :
    iprop(StopTraceInterpCore V DivW onStop1 tr ∗ ownStopTraceCore V DivW onStop2) ⊢
      ⌜onStop1 = onStop2⌝ :=
  stopTraceInterpHCore_ownStopTrace_agree V DivW onStop1 onStop2 none tr

theorem stopTraceInterpHMonCore_ownHorizon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State)
    (horizon : Option Nat) (tr : List State) (M : Nat) :
    iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownHorizonCore V DivW M) ⊢
      ⌜horizon = some M⌝ := by
  have hop :
      iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownHorizonCore V DivW M) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceHMonCore onStop horizon tr) (fragHorizonCore M))) := by
    unfold StopTraceInterpHMonCore ownHorizonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceHMonCore onStop horizon tr) (fragHorizonCore M)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  obtain ⟨M', hhor, hdist⟩ := hrel.2.1 (Iris.toAgree ⟨Sum.inl M⟩) rfl
  have heq : DiscreteVal.mk (Sum.inl M : Sum Nat (BitVec 64 → Option DataCellUR)) = DiscreteVal.mk M' :=
    Iris.Agree.toAgree_injN hdist
  injection heq with h
  subst h
  cases horizon with
  | none => cases hhor
  | some hval =>
    change some (Sum.inl hval) = some (Sum.inl M) at hhor
    injection hhor with hs
    injection hs with hv
    rw [hv]
    exact rfl

theorem stopTraceInterpHCore_ownHorizon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State)
    (horizon : Option Nat) (tr : List State) (M : Nat) :
    iprop(StopTraceInterpHCore V DivW onStop horizon tr ∗ ownHorizonCore V DivW M) ⊢
      ⌜horizon = some M⌝ :=
  stopTraceInterpHMonCore_ownHorizon_agree V DivW (fun _ => onStop) horizon tr M

theorem stopTraceEffInterpMonCore_ownTraceAt_lookup {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (trackEff : Bool) (eff : List (Effect DivW)) (idx : Nat) (st : State) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ∗
      ownTraceAtCore V DivW idx st) ⊢
      ⌜tr[idx]? = some st⌝ := by
  have hop :
      iprop(StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ∗
        ownTraceAtCore V DivW idx st) =
        UPred.ownM (stopTraceWorldCore V DivW (Iris.ORA.op
          (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon)
          (fragTraceAtCore idx st))) := by
    unfold StopTraceEffInterpMonCore ownTraceAtCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon)
        (fragTraceAtCore idx st)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  obtain ⟨st', hdist, hget⟩ := hrel.2.2.1 idx (Iris.toAgree ⟨st⟩) (by simp)
  have heq : DiscreteVal.mk st = DiscreteVal.mk st' := Iris.Agree.toAgree_injN hdist
  injection heq with h
  subst h
  exact hget

theorem stopTraceEffInterpCore_ownTraceAt_lookup {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (trackEff : Bool) (eff : List (Effect DivW)) (idx : Nat) (st : State) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterpCore V DivW onStop tr trackEff eff dit memCap horizon ∗
      ownTraceAtCore V DivW idx st) ⊢
      ⌜tr[idx]? = some st⌝ :=
  stopTraceEffInterpMonCore_ownTraceAt_lookup V DivW (fun _ => onStop) tr trackEff eff idx st dit memCap horizon

theorem stopTraceInterpHMonCore_ownTraceAt_lookup {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State)
    (horizon : Option Nat) (tr : List State) (idx : Nat) (st : State) :
    iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗ ownTraceAtCore V DivW idx st) ⊢
      ⌜tr[idx]? = some st⌝ :=
  stopTraceEffInterpMonCore_ownTraceAt_lookup V DivW onStop tr false [] idx st false none horizon

theorem stopTraceInterpHCore_ownTraceAt_lookup {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State)
    (horizon : Option Nat) (tr : List State) (idx : Nat) (st : State) :
    iprop(StopTraceInterpHCore V DivW onStop horizon tr ∗ ownTraceAtCore V DivW idx st) ⊢
      ⌜tr[idx]? = some st⌝ :=
  stopTraceInterpHMonCore_ownTraceAt_lookup V DivW (fun _ => onStop) horizon tr idx st

theorem stopTraceInterpMonCore_ownTraceAt_lookup {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State) (tr : List State)
    (idx : Nat) (st : State) :
    iprop(StopTraceInterpMonCore V DivW onStop tr ∗ ownTraceAtCore V DivW idx st) ⊢
      ⌜tr[idx]? = some st⌝ :=
  stopTraceInterpHMonCore_ownTraceAt_lookup V DivW onStop none tr idx st

theorem stopTraceInterpCore_ownTraceAt_lookup {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State) (tr : List State)
    (idx : Nat) (st : State) :
    iprop(StopTraceInterpCore V DivW onStop tr ∗ ownTraceAtCore V DivW idx st) ⊢
      ⌜tr[idx]? = some st⌝ :=
  stopTraceInterpHCore_ownTraceAt_lookup V DivW onStop none tr idx st

theorem stripStopCore_validN {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {n : Nat} {w : WorldURCore V DivW} (hv : ✓{n} w) : ✓{n} (stripStopCore V DivW w) :=
  ⟨hv.1, ⟨Iris.UORA.unit_valid.validN, hv.2.2⟩⟩

theorem stripStopCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w1 w2 : WorldURCore V DivW) :
    stripStopCore V DivW (w1 • w2) = stripStopCore V DivW w1 • stripStopCore V DivW w2 :=
  Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id.symm rfl)

theorem stripStopCore_dist {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {n : Nat} {w1 w2 : WorldURCore V DivW} (h : Iris.OFE.Dist n w1 w2) :
    Iris.OFE.Dist n (stripStopCore V DivW w1) (stripStopCore V DivW w2) :=
  ⟨h.1, ⟨.rfl, h.2.2⟩⟩

theorem stripStopCore_core {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w : WorldURCore V DivW) :
    stripStopCore V DivW (Iris.ORA.core w) = Iris.ORA.core (stripStopCore V DivW w) :=
  rfl

/-- `UPred (WorldURCore V DivW)` assertion that holds independently of the `StopTraceURCore` component. -/
@[expose] def NoStopUPredCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∀ (n : Nat) (w : WorldURCore V DivW) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨stripStopCore V DivW w, stripStopCore_validN V DivW hv⟩

theorem noStopUPredCore_ownM_of_strip_self {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {a : WorldURCore V DivW} (ha : stripStopCore V DivW a = a) :
    NoStopUPredCore V DivW (UPred.ownM a) := by
  intro n w hv hord
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  refine Iris.IncOrd.incN_ordN ⟨stripStopCore V DivW z, ?_⟩
  have h1 := stripStopCore_dist V DivW hz
  rwa [stripStopCore_op, ha] at h1

theorem noStopUPredCore_stateInterpOomMon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom mon : Bool) (s : State) :
    NoStopUPredCore V DivW (StateInterpOomMonCore V DivW allowOom mon s) :=
  noStopUPredCore_ownM_of_strip_self V DivW rfl

theorem noStopUPredCore_stateInterpMon {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (mon : Bool) (s : State) :
    NoStopUPredCore V DivW (StateInterpMonCore V DivW mon s) :=
  noStopUPredCore_stateInterpOomMon V DivW false mon s

theorem noStopUPredCore_stateInterpOom {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom : Bool) (s : State) :
    NoStopUPredCore V DivW (StateInterpOomCore V DivW allowOom s) :=
  noStopUPredCore_stateInterpOomMon V DivW allowOom false s

theorem noStopUPredCore_stateInterp {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) : NoStopUPredCore V DivW (StateInterpCore V DivW s) :=
  noStopUPredCore_stateInterpOom V DivW false s

theorem noStopUPredCore_ownFrag {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f : MachineFragCore Regs LinuxUR) : NoStopUPredCore V DivW (ownFragCore V DivW f) :=
  noStopUPredCore_ownM_of_strip_self V DivW rfl

theorem noStopUPredCore_ownGhostSlot {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) :
    NoStopUPredCore V DivW (ownGhostSlotCore V DivW s γ x) :=
  noStopUPredCore_ownM_of_strip_self V DivW rfl

theorem noStopUPredCore_emp {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    NoStopUPredCore V DivW (iprop(emp) : Iris.UPred (WorldURCore V DivW)) :=
  noStopUPredCore_ownM_of_strip_self V DivW rfl

theorem noStopUPredCore_pure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (φ : Prop) : NoStopUPredCore V DivW (iprop(⌜φ⌝) : Iris.UPred (WorldURCore V DivW)) :=
  fun _ _ _ h => h

theorem noStopUPredCore_sep {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {P Q : Iris.UPred (WorldURCore V DivW)}
    (hP : NoStopUPredCore V DivW P) (hQ : NoStopUPredCore V DivW Q) :
    NoStopUPredCore V DivW iprop(P ∗ Q) := by
  intro n w hv ⟨w1, w2, hw, hp, hq⟩
  have hv_op : ✓{n} (w1 • w2) := Iris.ORA.validN_of_ordN hw hv
  have hv1 : ✓{n} w1 := Iris.ORA.validN_op_left hv_op
  have hv2 : ✓{n} w2 := Iris.ORA.validN_op_right hv_op
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hw
  refine ⟨stripStopCore V DivW w1, stripStopCore V DivW w2, ?_, hP n w1 hv1 hp, hQ n w2 hv2 hq⟩
  refine Iris.IncOrd.incN_ordN ⟨stripStopCore V DivW z, ?_⟩
  have h1 := stripStopCore_dist V DivW hz
  rwa [stripStopCore_op, stripStopCore_op] at h1

theorem noStopUPredCore_and {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {P Q : Iris.UPred (WorldURCore V DivW)}
    (hP : NoStopUPredCore V DivW P) (hQ : NoStopUPredCore V DivW Q) :
    NoStopUPredCore V DivW iprop(P ∧ Q) :=
  fun n w hv ⟨hp, hq⟩ => ⟨hP n w hv hp, hQ n w hv hq⟩

theorem noStopUPredCore_or {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {P Q : Iris.UPred (WorldURCore V DivW)}
    (hP : NoStopUPredCore V DivW P) (hQ : NoStopUPredCore V DivW Q) :
    NoStopUPredCore V DivW iprop(P ∨ Q) := by
  intro n w hv h
  rcases h with hp | hq
  · exact .inl (hP n w hv hp)
  · exact .inr (hQ n w hv hq)

theorem noStopUPredCore_exist {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {α : Sort _} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (hΦ : ∀ x, NoStopUPredCore V DivW (Φ x)) :
    NoStopUPredCore V DivW (Iris.BI.BIBase.exists Φ) := by
  intro n w hv ⟨P, ⟨x, hx⟩, hp⟩
  refine ⟨P, ⟨x, hx⟩, ?_⟩
  cases hx
  exact hΦ x n w hv hp

theorem noStopUPredCore_forall {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {α : Sort _} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (hΦ : ∀ x, NoStopUPredCore V DivW (Φ x)) :
    NoStopUPredCore V DivW (Iris.BI.BIBase.forall Φ) := by
  intro n w hv h P ⟨x, hx⟩
  have hp := h P ⟨x, hx⟩
  cases hx
  exact hΦ x n w hv hp

theorem noStopUPredCore_pers {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {P : Iris.UPred (WorldURCore V DivW)} (hP : NoStopUPredCore V DivW P) :
    NoStopUPredCore V DivW (Iris.BI.BIBase.persistently P) := by
  intro n w hv hp
  exact hP n (Iris.ORA.core w) _ hp

/-! ## 10. Cell/Slot Frame Helpers, Effect Updates, & `MachineFragCore` Algebra -/

theorem badAgreeByte_idem : badAgreeByte • badAgreeByte = badAgreeByte := by
  unfold badAgreeByte
  calc
    (Iris.toAgree (DiscreteVal.mk 0#8) • Iris.toAgree (DiscreteVal.mk 1#8)) •
        (Iris.toAgree (DiscreteVal.mk 0#8) • Iris.toAgree (DiscreteVal.mk 1#8))
      = (Iris.toAgree (DiscreteVal.mk 0#8) • Iris.toAgree (DiscreteVal.mk 0#8)) •
          (Iris.toAgree (DiscreteVal.mk 1#8) • Iris.toAgree (DiscreteVal.mk 1#8)) := by
        rw [← Iris.ORA.assoc, Iris.ORA.assoc (x := Iris.toAgree (DiscreteVal.mk 1#8)),
            Iris.ORA.comm (x := Iris.toAgree (DiscreteVal.mk 1#8))
              (y := Iris.toAgree (DiscreteVal.mk 0#8)),
            ← Iris.ORA.assoc, Iris.ORA.assoc]
    _ = Iris.toAgree (DiscreteVal.mk 0#8) • Iris.toAgree (DiscreteVal.mk 1#8) := by
        rw [Iris.Agree.idemp, Iris.Agree.idemp]

theorem badAgreeFd_idem : badAgreeFd • badAgreeFd = badAgreeFd := by
  unfold badAgreeFd
  calc
    (Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0)) • Iris.toAgree (DiscreteVal.mk stdioOutFd)) •
        (Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0)) • Iris.toAgree (DiscreteVal.mk stdioOutFd))
      = (Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0)) •
          Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0))) •
          (Iris.toAgree (DiscreteVal.mk stdioOutFd) • Iris.toAgree (DiscreteVal.mk stdioOutFd)) := by
        rw [← Iris.ORA.assoc, Iris.ORA.assoc (x := Iris.toAgree (DiscreteVal.mk stdioOutFd)),
            Iris.ORA.comm (x := Iris.toAgree (DiscreteVal.mk stdioOutFd))
              (y := Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0))),
            ← Iris.ORA.assoc, Iris.ORA.assoc]
    _ = Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0)) • Iris.toAgree (DiscreteVal.mk stdioOutFd) := by
        rw [Iris.Agree.idemp, Iris.Agree.idemp]

theorem exclOptRel_op_some_frame_none {α : Type} {P : α → Prop} {v : α}
    {fo : Option (Iris.Excl (DiscreteVal α))}
    (h : ExclOptRel P (Iris.ORA.op (some (Iris.Excl.excl (DiscreteVal.mk v))) fo)) :
    fo = none ∧ P v := by
  cases fo with
  | none => exact ⟨rfl, h⟩
  | some z => cases z <;> exact False.elim h

theorem dfracAgreeOptRel_op_own_one_frame_none {α : Type} {target v : α}
    {fo : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreeOptRel target
      (Iris.ORA.op (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))) fo)) :
    fo = none ∧ target = v := by
  cases fo with
  | none =>
    have heq : (⟨v⟩ : DiscreteVal α) = ⟨target⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h.2)
    cases heq
    exact ⟨rfl, rfl⟩
  | some p =>
    rcases p with ⟨dq2, ag2⟩
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 h.1.validN)

theorem dfracAgreeOptRel_op_persist {α : Type} {target v : α} {dq : Iris.DFrac}
    {fo : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreeOptRel target
      (Iris.ORA.op (some (dq, Iris.toAgree (DiscreteVal.mk v))) fo)) :
    target = v ∧
      DfracAgreeOptRel target
        (Iris.ORA.op (some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk v))) fo) := by
  cases fo with
  | none =>
    have heq : (⟨v⟩ : DiscreteVal α) = ⟨target⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h.2)
    cases heq
    exact ⟨rfl, Iris.DFrac.valid_discard, rfl⟩
  | some p =>
    rcases p with ⟨dq2, ag2⟩
    have hag1 : Iris.toAgree (DiscreteVal.mk v) = Iris.toAgree (DiscreteVal.mk target) :=
      agree_eq_of_op_eq_toAgree h.2
    have heq : (⟨v⟩ : DiscreteVal α) = ⟨target⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag1)
    cases heq
    have hdq' : ✓ (Iris.DFrac.discard • dq2) :=
      Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) h.1.validN)
    exact ⟨rfl, hdq', h.2⟩

theorem ownEffFragCore_frag_update {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {f1 f2 : EffFragCore DivW}
    (hupd : ∀ (a : EffAuthCore DivW) (bf : EffFragCore DivW),
      EffFragRelCore a (f1 • bf) → EffFragRelCore a (f2 • bf))
    (hnonerased : ¬ f1.isErasedOnly) :
    ownEffFragCore V DivW f1 ⊢ |==> ownEffFragCore V DivW f2 := by
  unfold ownEffFragCore
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.frag_update (R := StopTraceViewRelCore State DivW) fun a _ bf hrel => ?_
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_⟩
  cases htr : a.val.2.1 with
  | true =>
    have hr := hrel.2.2.2
    simp only [htr, ↓reduceIte] at hr ⊢
    exact hupd a.val.2.2 bf.2 hr
  | false =>
    have hr := hrel.2.2.2
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at hr
    exact False.elim (hnonerased (EffFragCore.isErasedOnly_op_left hr))

theorem ownEffFragCore_extract {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {f : EffFragCore DivW} {φ : Prop}
    (hnonerased : ¬ f.isErasedOnly)
    (h : ∀ a : EffAuthCore DivW, EffFragRelCore a f → φ) :
    ownEffFragCore V DivW f ⊢ ⌜φ⌝ := by
  unfold ownEffFragCore
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW (fragEffCore f) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hv_view := (Iris.View.frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  rcases hv_view with ⟨a, hrel⟩
  cases htr : a.val.2.1 with
  | true =>
    have hr := hrel.2.2.2
    simp only [htr, ↓reduceIte] at hr
    exact h a.val.2.2 hr
  | false =>
    have hr := hrel.2.2.2
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at hr
    exact False.elim (hnonerased hr)

theorem ownEffectsCore_discard {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (eff : List (Effect DivW)) :
    ownEffectsCore V DivW eff ⊢ |==> ownEffectsIgnoredCore V DivW :=
  ownEffFragCore_frag_update V DivW
    (f1 := { eff := .own eff }) (f2 := { eff := .ignored })
    (fun _ bf hr =>
      ⟨TrackSlot.op_own_to_ignored hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
       hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
       (fun hlock => by
         have her := EffFragCore.isErasedOnly_op_left (hr.2.2.2.2.2.2.2.1 hlock)
         rcases her.1 with h | h <;> exact nomatch h),
       hr.2.2.2.2.2.2.2.2⟩)
    (fun h => by rcases h.1 with h | h <;> exact nomatch h)

theorem ownCtTraceCore_discard {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (ct : List (Effect DivW)) :
    ownCtTraceCore V DivW ct ⊢ |==> ownCtTraceIgnoredCore V DivW :=
  ownEffFragCore_frag_update V DivW
    (f1 := { ct := .own ct }) (f2 := { ct := .ignored })
    (fun _ bf hr =>
      ⟨hr.1, TrackSlot.op_own_to_ignored hr.2.1, hr.2.2.1, hr.2.2.2.1,
       hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
       (fun hlock => by
         have her := EffFragCore.isErasedOnly_op_left (hr.2.2.2.2.2.2.2.1 hlock)
         rcases her.2.1 with h | h <;> exact nomatch h),
       hr.2.2.2.2.2.2.2.2⟩)
    (fun h => by rcases h.2.1 with h | h <;> exact nomatch h)

theorem ownSyscallTraceCore_discard {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (st : List SyscallEvent) :
    ownSyscallTraceCore V DivW st ⊢ |==> ownSyscallTraceIgnoredCore V DivW :=
  ownEffFragCore_frag_update V DivW
    (f1 := { sysc := .own st }) (f2 := { sysc := .ignored })
    (fun _ bf hr =>
      ⟨hr.1, hr.2.1, TrackSlot.op_own_to_ignored hr.2.2.1, hr.2.2.2.1,
       hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
       (fun hlock => by
         have her := EffFragCore.isErasedOnly_op_left (hr.2.2.2.2.2.2.2.1 hlock)
         rcases her.2.2.1 with h | h <;> exact nomatch h),
       hr.2.2.2.2.2.2.2.2⟩)
    (fun h => by rcases h.2.2.1 with h | h <;> exact nomatch h)

theorem ownDitCore_persist {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (dq : Iris.DFrac) (d : Bool) :
    ownDitCore V DivW dq d ⊢ |==> ownDitCore V DivW .discard d :=
  ownEffFragCore_frag_update V DivW
    (f1 := { dit := some (dq, Iris.toAgree ⟨d⟩) })
    (f2 := { dit := some (.discard, Iris.toAgree ⟨d⟩) })
    (fun _ bf hr =>
      ⟨hr.1, hr.2.1, hr.2.2.1, (dfracAgreeOptRel_op_persist hr.2.2.2.1).2,
       hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
       (fun hlock => by
         have her := EffFragCore.isErasedOnly_op_left (hr.2.2.2.2.2.2.2.1 hlock)
         exact nomatch her.2.2.2.1),
       hr.2.2.2.2.2.2.2.2⟩)
    (fun h => nomatch h.2.2.2.1)

theorem ownEffectsCore_ignored_false {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (eff : List (Effect DivW)) :
    iprop(ownEffectsCore V DivW eff ∗ ownEffectsIgnoredCore V DivW) ⊢ ⌜False⌝ := by
  change iprop(ownEffFragCore V DivW _ ∗ ownEffFragCore V DivW _) ⊢ _
  rw [← ownEffFragCore_op]
  exact ownEffFragCore_extract V DivW (fun h => by rcases h.1 with h | h <;> exact nomatch h) fun _ hr => hr.1

theorem ownCtTraceCore_ignored_false {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (ct : List (Effect DivW)) :
    iprop(ownCtTraceCore V DivW ct ∗ ownCtTraceIgnoredCore V DivW) ⊢ ⌜False⌝ := by
  change iprop(ownEffFragCore V DivW _ ∗ ownEffFragCore V DivW _) ⊢ _
  rw [← ownEffFragCore_op]
  exact ownEffFragCore_extract V DivW (fun h => by rcases h.2.1 with h | h <;> exact nomatch h) fun _ hr => hr.2.1

theorem ownSyscallTraceCore_ignored_false {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (st : List SyscallEvent) :
    iprop(ownSyscallTraceCore V DivW st ∗ ownSyscallTraceIgnoredCore V DivW) ⊢ ⌜False⌝ := by
  change iprop(ownEffFragCore V DivW _ ∗ ownEffFragCore V DivW _) ⊢ _
  rw [← ownEffFragCore_op]
  exact ownEffFragCore_extract V DivW (fun h => by rcases h.2.2.1 with h | h <;> exact nomatch h) fun _ hr => hr.2.2.1

theorem ownMemCapCore_unbounded_false {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (B : Nat) :
    iprop(ownMemCapCore V DivW (some B) ∗ ownMemCreditsUnboundedCore V DivW) ⊢ ⌜False⌝ := by
  change iprop(ownEffFragCore V DivW _ ∗ ownEffFragCore V DivW _) ⊢ _
  rw [← ownEffFragCore_op]
  refine ownEffFragCore_extract V DivW (fun h => nomatch h.2.2.2.2.1) fun a hr => ?_
  have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
  have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨a.memCap⟩ :=
    Iris.Agree.toAgree_injN hdist
  have hcap : a.memCap = some B := (congrArg DiscreteVal.val heqCap).symm
  have hcred := hr.2.2.2.2.2.1
  rw [hcap] at hcred
  exact hcred

theorem ownDitCore_agree {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {dq1 dq2 : Iris.DFrac} {d1 d2 : Bool} :
    iprop(ownDitCore V DivW dq1 d1 ∗ ownDitCore V DivW dq2 d2) ⊢ ⌜d1 = d2⌝ := by
  change iprop(ownEffFragCore V DivW _ ∗ ownEffFragCore V DivW _) ⊢ _
  rw [← ownEffFragCore_op]
  refine ownEffFragCore_extract V DivW (fun h => nomatch h.2.2.2.1) fun a hr => ?_
  have hdit : DfracAgreeOptRel a.dit
      (some (dq1 • dq2, Iris.toAgree (DiscreteVal.mk d1) • Iris.toAgree (DiscreteVal.mk d2))) :=
    hr.2.2.2.1
  have h1 := agree_eq_of_op_eq_toAgree hdit.2
  have h2 := agree_eq_of_op_eq_toAgree
    (by rw [Iris.ORA.comm (x := Iris.toAgree (DiscreteVal.mk d2))]; exact hdit.2)
  have h12 : Iris.toAgree (DiscreteVal.mk d1) = Iris.toAgree (DiscreteVal.mk d2) :=
    h1.trans h2.symm
  have heq : (⟨d1⟩ : DiscreteVal Bool) = ⟨d2⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h12)
  exact congrArg DiscreteVal.val heq

theorem ownMemCapCore_agree {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {c1 c2 : Option Nat} :
    iprop(ownMemCapCore V DivW c1 ∗ ownMemCapCore V DivW c2) ⊢ ⌜c1 = c2⌝ := by
  change iprop(ownEffFragCore V DivW _ ∗ ownEffFragCore V DivW _) ⊢ _
  rw [← ownEffFragCore_op]
  refine ownEffFragCore_extract V DivW (fun h => nomatch h.2.2.2.2.1) fun a hr => ?_
  have hdist := hr.2.2.2.2.1
    (Iris.toAgree (DiscreteVal.mk c1) • Iris.toAgree (DiscreteVal.mk c2)) rfl
  have hop_eq : Iris.toAgree (DiscreteVal.mk c1) • Iris.toAgree (DiscreteVal.mk c2) =
      Iris.toAgree (DiscreteVal.mk a.memCap) := Iris.OFE.Discrete.discrete_0 hdist
  have h1 := agree_eq_of_op_eq_toAgree hop_eq
  have h2 := agree_eq_of_op_eq_toAgree
    (by rw [Iris.ORA.comm (x := Iris.toAgree (DiscreteVal.mk c2))]; exact hop_eq)
  have h12 : Iris.toAgree (DiscreteVal.mk c1) = Iris.toAgree (DiscreteVal.mk c2) :=
    h1.trans h2.symm
  have heq : (⟨c1⟩ : DiscreteVal (Option Nat)) = ⟨c2⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h12)
  exact congrArg DiscreteVal.val heq

/-- Helper: `ctTrace? (a ++ b) = some (ca ++ cb)` when `ctTrace? a = some ca` and
    `ctTrace? b = some cb`. -/
theorem ctTrace?_append_some_world {DivW : Type} {a b ca cb : List (Effect DivW)}
    (ha : ctTrace? a = some ca) (hb : ctTrace? b = some cb) :
    ctTrace? (a ++ b) = some (ca ++ cb) := by
  induction a generalizing ca with
  | nil =>
    cases ha
    simpa [ctTrace?] using hb
  | cons e es ih =>
    unfold ctTrace? at ha ⊢
    simp only [List.cons_append, List.mapM_cons] at ha ⊢
    cases he : ctEffect? e with
    | none => simp [he] at ha
    | some e' =>
      simp only [he] at ha ⊢
      cases hes : List.mapM ctEffect? es with
      | none => simp [hes] at ha
      | some cs =>
        simp only [hes] at ha
        injection ha with ha
        subst ha
        have hih : List.mapM ctEffect? (es ++ b) = some (cs ++ cb) := ih hes
        simp [hih]

/-- Helper: `syscallTrace (a ++ b) = syscallTrace a ++ syscallTrace b`. -/
theorem syscallTrace_append_world {DivW : Type} (a b : List (Effect DivW)) :
    syscallTrace (a ++ b) = syscallTrace a ++ syscallTrace b :=
  List.filterMap_append

private theorem memAccessBytes_foldl_shift {DivW : Type} (xs : List (Effect DivW)) (init : Nat) :
    xs.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) init =
      init + xs.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons e es ih =>
    cases e with
    | memRead _ n | memWrite _ n =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + n), ih n, Nat.add_assoc]
    | pc _ | branch _ | nonDit _ | divOp _ _ _ _ | varTime | svcObs _ _ | syscall _ =>
      simp only [List.foldl_cons]
      exact ih init

/-- Helper: `memAccessBytes (a ++ b) = memAccessBytes a + memAccessBytes b`. -/
theorem memAccessBytes_append_world {DivW : Type} (a b : List (Effect DivW)) :
    memAccessBytes (a ++ b) = memAccessBytes a + memAccessBytes b := by
  have h : ∀ xs : List (Effect DivW), memAccessBytes xs =
      xs.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) 0 :=
    fun _ => rfl
  rw [h, h, h, List.foldl_append]
  exact memAccessBytes_foldl_shift b _

theorem dataCellRel_op_own_one_frame_none {m : Memory} {a : BitVec 64} {b : BitVec 8}
    {fc : Option DataCellUR}
    (h : ∀ c,
      Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR)) fc = some c →
        DataCellRel m a c) :
    fc = none ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = b := by
  cases fc with
  | none =>
    obtain ⟨_, b', hb', hnlf, hr8, hperm⟩ := h _ rfl
    have heq : (⟨b⟩ : DiscreteVal (BitVec 8)) = ⟨b'⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hb')
    cases heq
    exact ⟨rfl, hperm, hnlf, hr8⟩
  | some c2 =>
    cases c2 with
    | inl _ => exact False.elim (h _ rfl)
    | invalid => exact False.elim (h _ rfl)
    | inr p =>
      rcases p with ⟨dq2, _⟩
      obtain ⟨hdq, _⟩ := h _ rfl
      exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hdq.validN)

theorem dataCellRel_op_uninit_frame_none {m : Memory} {a : BitVec 64}
    {fc : Option DataCellUR}
    (h : ∀ c,
      Iris.ORA.op (some (.inl (.excl (DiscreteVal.mk .uninit)) : DataCellUR)) fc = some c →
        DataCellRel m a c) :
    fc = none ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false := by
  cases fc with
  | none =>
    obtain ⟨hp, hnlf⟩ := h _ rfl
    exact ⟨rfl, hp, hnlf⟩
  | some c2 =>
    cases c2 with
    | inl z => cases z <;> exact False.elim (h _ rfl)
    | inr _ => exact False.elim (h _ rfl)
    | invalid => exact False.elim (h _ rfl)

theorem dataCellRel_op_protNone_frame_none {m : Memory} {a : BitVec 64}
    {fc : Option DataCellUR}
    (h : ∀ c,
      Iris.ORA.op (some (.inl (.excl (DiscreteVal.mk .protNone)) : DataCellUR)) fc = some c →
        DataCellRel m a c) :
    fc = none ∧ m.perm a = some Perm.protNone ∧ m.isLazyFree a = false := by
  cases fc with
  | none =>
    obtain ⟨hp, hnlf⟩ := h _ rfl
    exact ⟨rfl, hp, hnlf⟩
  | some c2 =>
    cases c2 with
    | inl z => cases z <;> exact False.elim (h _ rfl)
    | inr _ => exact False.elim (h _ rfl)
    | invalid => exact False.elim (h _ rfl)

theorem dataCellRel_op_lazyFree_frame_none {m : Memory} {a : BitVec 64}
    {fc : Option DataCellUR}
    (h : ∀ c,
      Iris.ORA.op (some (.inl (.excl (DiscreteVal.mk .lazyFree)) : DataCellUR)) fc = some c →
        DataCellRel m a c) :
    fc = none ∧ m.perm a = some Perm.rw := by
  cases fc with
  | none =>
    exact ⟨rfl, h _ rfl⟩
  | some c2 =>
    cases c2 with
    | inl z => cases z <;> exact False.elim (h _ rfl)
    | inr _ => exact False.elim (h _ rfl)
    | invalid => exact False.elim (h _ rfl)

theorem anonMem_op_some_agree {m : Memory} {a : BitVec 64}
    {fc : Option (Iris.Agree (DiscreteVal Bool))}
    (h : ∀ ag,
      Iris.ORA.op (some (Iris.toAgree (DiscreteVal.mk true)) : Option (Iris.Agree (DiscreteVal Bool))) fc = some ag →
        ag = Iris.toAgree (DiscreteVal.mk true) ∧ ((m.perm a).mapped = true → m.isAnon a = true)) :
    (∀ ag2, fc = some ag2 → ag2 = Iris.toAgree (DiscreteVal.mk true)) ∧
    ((m.perm a).mapped = true → m.isAnon a = true) := by
  cases fc with
  | none =>
    exact ⟨(fun _ hc => nomatch hc), (h (Iris.toAgree (DiscreteVal.mk true)) rfl).2⟩
  | some ag2 =>
    let t : Iris.Agree (DiscreteVal Bool) := Iris.toAgree (DiscreteVal.mk true)
    obtain ⟨hag, han⟩ := h (t • ag2) rfl
    have hag2 : ag2 = t := by
      have hcomm : ag2 • t = t := by
        rw [Iris.ORA.comm]; exact hag
      exact agree_eq_of_op_eq_toAgree hcomm
    exact ⟨fun _ hc => Option.some.inj hc ▸ hag2, han⟩

theorem bitvec_sub_add_eq_sub_sub {w : Nat} (a b c : BitVec w) :
    a - (b + c) = a - b - c := by
  have h1 : (a - b - c) + (b + c) = a := by
    rw [BitVec.add_comm b c, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have h2 := congrArg (· - (b + c)) h1
  simpa only [BitVec.add_sub_cancel] using h2.symm

theorem sub_add_ofNat_toNat_lt_iff {a addr : BitVec 64} {m n : Nat}
    (hmn : m + n ≤ 2 ^ 64) :
    ((a - (addr + BitVec.ofNat 64 m)).toNat < n ↔
      (m ≤ (a - addr).toNat ∧ (a - addr).toNat < m + n)) ∧
    (m ≤ (a - addr).toNat → (a - addr).toNat < m + n →
      (a - (addr + BitVec.ofNat 64 m)).toNat = (a - addr).toNat - m) := by
  rw [bitvec_sub_add_eq_sub_sub]
  have hd : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
  by_cases hn : n = 0
  · subst hn
    exact ⟨by omega, fun _ h2 => by omega⟩
  · have hm_lt : m < 2 ^ 64 := by omega
    have hm_toNat : (BitVec.ofNat 64 m).toNat = m := Nat.mod_eq_of_lt hm_lt
    have hdiff : ((a - addr) - BitVec.ofNat 64 m).toNat = (2 ^ 64 - m + (a - addr).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, hm_toNat]
    rw [hdiff]
    by_cases hmd : m ≤ (a - addr).toNat
    · have hmod : (2 ^ 64 - m + (a - addr).toNat) % 2 ^ 64 = (a - addr).toNat - m := by
        have heq : 2 ^ 64 - m + (a - addr).toNat = ((a - addr).toNat - m) + 1 * 2 ^ 64 := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact ⟨by omega, fun _ _ => rfl⟩
    · have hmod : (2 ^ 64 - m + (a - addr).toNat) % 2 ^ 64 = 2 ^ 64 - m + (a - addr).toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact ⟨by omega, fun h1 _ => absurd h1 hmd⟩

@[simp] theorem fragPtsToCore_nil {Regs : Type} (addr : BitVec 64) (dq : Iris.DFrac) :
    (fragPtsToCore addr dq [] : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragPtsToUninitCore_zero {Regs : Type} (addr : BitVec 64) :
    (fragPtsToUninitCore addr 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragProtNoneCore_zero {Regs : Type} (addr : BitVec 64) :
    (fragProtNoneCore addr 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragLazyFreeCore_zero {Regs : Type} (addr : BitVec 64) :
    (fragLazyFreeCore addr 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragCodeAtCore_nil {Regs : Type} (addr : BitVec 64) :
    (fragCodeAtCore addr [] : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragAnonRangeCore_zero {Regs : Type} (addr : BitVec 64) :
    (fragAnonRangeCore addr 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragPhysMemCore_zero {Regs : Type} :
    (fragPhysMemCore 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragVaSlotsAtCore_zero {Regs : Type} (g : VaGranularity) :
    (fragVaSlotsAtCore g 0 : MachineFragCore Regs LinuxUR) = {} := by
  cases g <;> rfl

@[simp] theorem fragVaSlotsCore_zero {Regs : Type} :
    (fragVaSlotsCore 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragVmaTokenAtCore_zero {Regs : Type} (g : VaGranularity) (addr : BitVec 64) :
    (fragVmaTokenAtCore g addr 0 : MachineFragCore Regs LinuxUR) = {} := by
  cases g <;> rfl

@[simp] theorem fragVmaTokenCore_zero {Regs : Type} (addr : BitVec 64) :
    (fragVmaTokenCore addr 0 : MachineFragCore Regs LinuxUR) = {} := rfl

@[simp] theorem fragFdCreditCore_zero {Regs : Type} :
    (fragFdCreditCore 0 : MachineFragCore Regs LinuxUR) = {} := rfl

theorem fragPhysMemCore_add {Regs : Type} (m n : Nat) :
    (fragPhysMemCore (m + n) : MachineFragCore Regs LinuxUR) =
      fragPhysMemCore m • fragPhysMemCore n := by
  apply MachineFragCore.extLinux <;> rfl

theorem fragVaSlotsAtCore_add {Regs : Type} (g : VaGranularity) (m n : Nat) :
    (fragVaSlotsAtCore g (m + n) : MachineFragCore Regs LinuxUR) =
      fragVaSlotsAtCore g m • fragVaSlotsAtCore g n := by
  cases g <;> (apply MachineFragCore.extLinux <;> rfl)

theorem fragVaSlotsCore_add {Regs : Type} (m n : Nat) :
    (fragVaSlotsCore (m + n) : MachineFragCore Regs LinuxUR) =
      fragVaSlotsCore m • fragVaSlotsCore n :=
  fragVaSlotsAtCore_add .gib64 m n

theorem fragFdCreditCore_add {Regs : Type} (m n : Nat) :
    (fragFdCreditCore (m + n) : MachineFragCore Regs LinuxUR) =
      fragFdCreditCore m • fragFdCreditCore n := by
  apply MachineFragCore.extLinux <;> rfl

theorem fragPtsToCore_append {Regs : Type} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs1 bs2 : List (BitVec 8)} (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    (fragPtsToCore addr dq (bs1 ++ bs2) : MachineFragCore Regs LinuxUR) =
      fragPtsToCore addr dq bs1 • fragPtsToCore (addr + BitVec.ofNat 64 bs1.length) dq bs2 := by
  have h1 : bs1.length ≤ 2 ^ 64 := by omega
  have h2 : bs2.length ≤ 2 ^ 64 := by omega
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragPtsToCore (Regs := Regs) addr dq (bs1 ++ bs2)).dataMem a =
    (fragPtsToCore (Regs := Regs) addr dq bs1).dataMem a •
      (fragPtsToCore (Regs := Regs) (addr + BitVec.ofNat 64 bs1.length) dq bs2).dataMem a
  simp only [fragPtsToCore, List.length_append, h, h1, h2, ↓reduceIte]
  obtain ⟨hiff, hidx_eq⟩ := sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) h
  by_cases hd1 : (a - addr).toNat < bs1.length
  · have hd12 : (a - addr).toNat < bs1.length + bs2.length := by omega
    have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
      intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
    simp only [hd1, hd12, hnot2, ↓reduceDIte]
    rw [List.getElem_append_left hd1]
    rfl
  · by_cases hd12 : (a - addr).toNat < bs1.length + bs2.length
    · have hge : bs1.length ≤ (a - addr).toNat := by omega
      have hd2 : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length :=
        hiff.mpr ⟨hge, hd12⟩
      simp only [hd1, hd12, hd2, ↓reduceDIte]
      rw [List.getElem_append_right hge]
      have heq := hidx_eq hge hd12
      simp only [heq]
      rfl
    · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
        intro hlt; obtain ⟨_, hlt12⟩ := hiff.mp hlt; exact hd12 hlt12
      simp only [hd1, hd12, hnot2, ↓reduceDIte]
      rfl

theorem fragPtsToUninitCore_add {Regs : Type} {addr : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64) :
    (fragPtsToUninitCore addr (m + n) : MachineFragCore Regs LinuxUR) =
      fragPtsToUninitCore addr m • fragPtsToUninitCore (addr + BitVec.ofNat 64 m) n := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragPtsToUninitCore (Regs := Regs) addr (m + n)).dataMem a =
    (fragPtsToUninitCore (Regs := Regs) addr m).dataMem a •
      (fragPtsToUninitCore (Regs := Regs) (addr + BitVec.ofNat 64 m) n).dataMem a
  simp only [fragPtsToUninitCore, h, hm, hn, ↓reduceIte]
  obtain ⟨hiff, _⟩ := sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) h
  by_cases hd1 : (a - addr).toNat < m
  · have hd12 : (a - addr).toNat < m + n := by omega
    have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
      intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
    simp only [hd1, hd12, hnot2, ↓reduceIte]
    rfl
  · by_cases hd12 : (a - addr).toNat < m + n
    · have hd2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n := hiff.mpr ⟨by omega, hd12⟩
      simp only [hd1, hd12, hd2, ↓reduceIte]
      rfl
    · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
        intro hlt; exact hd12 (hiff.mp hlt).2
      simp only [hd1, hd12, hnot2, ↓reduceIte]
      rfl

theorem fragCodeAtCore_append {Regs : Type} {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    (fragCodeAtCore addr (bs1 ++ bs2) : MachineFragCore Regs LinuxUR) =
      fragCodeAtCore addr bs1 • fragCodeAtCore (addr + BitVec.ofNat 64 bs1.length) bs2 := by
  have h1 : bs1.length ≤ 2 ^ 64 := by omega
  have h2 : bs2.length ≤ 2 ^ 64 := by omega
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragCodeAtCore (Regs := Regs) addr (bs1 ++ bs2)).codeMem a =
    (fragCodeAtCore (Regs := Regs) addr bs1).codeMem a •
      (fragCodeAtCore (Regs := Regs) (addr + BitVec.ofNat 64 bs1.length) bs2).codeMem a
  simp only [fragCodeAtCore, List.length_append, h, h1, h2, ↓reduceIte]
  obtain ⟨hiff, hidx_eq⟩ := sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) h
  by_cases hd1 : (a - addr).toNat < bs1.length
  · have hd12 : (a - addr).toNat < bs1.length + bs2.length := by omega
    have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
      intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
    simp only [hd1, hd12, hnot2, ↓reduceDIte]
    rw [List.getElem_append_left hd1]
    rfl
  · by_cases hd12 : (a - addr).toNat < bs1.length + bs2.length
    · have hge : bs1.length ≤ (a - addr).toNat := by omega
      have hd2 : (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length :=
        hiff.mpr ⟨hge, hd12⟩
      simp only [hd1, hd12, hd2, ↓reduceDIte]
      rw [List.getElem_append_right hge]
      have heq := hidx_eq hge hd12
      simp only [heq]
      rfl
    · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 bs1.length)).toNat < bs2.length := by
        intro hlt; obtain ⟨_, hlt12⟩ := hiff.mp hlt; exact hd12 hlt12
      simp only [hd1, hd12, hnot2, ↓reduceDIte]
      rfl

theorem fragProtNoneCore_add {Regs : Type} {addr : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64) :
    (fragProtNoneCore addr (m + n) : MachineFragCore Regs LinuxUR) =
      fragProtNoneCore addr m • fragProtNoneCore (addr + BitVec.ofNat 64 m) n := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragProtNoneCore (Regs := Regs) addr (m + n)).dataMem a =
    (fragProtNoneCore (Regs := Regs) addr m).dataMem a •
      (fragProtNoneCore (Regs := Regs) (addr + BitVec.ofNat 64 m) n).dataMem a
  simp only [fragProtNoneCore, h, hm, hn, ↓reduceIte]
  obtain ⟨hiff, _⟩ := sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) h
  by_cases hd1 : (a - addr).toNat < m
  · have hd12 : (a - addr).toNat < m + n := by omega
    have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
      intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
    simp only [hd1, hd12, hnot2, ↓reduceIte]
    rfl
  · by_cases hd12 : (a - addr).toNat < m + n
    · have hd2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n := hiff.mpr ⟨by omega, hd12⟩
      simp only [hd1, hd12, hd2, ↓reduceIte]
      rfl
    · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
        intro hlt; exact hd12 (hiff.mp hlt).2
      simp only [hd1, hd12, hnot2, ↓reduceIte]
      rfl

theorem fragLazyFreeCore_add {Regs : Type} {addr : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64) :
    (fragLazyFreeCore addr (m + n) : MachineFragCore Regs LinuxUR) =
      fragLazyFreeCore addr m • fragLazyFreeCore (addr + BitVec.ofNat 64 m) n := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragLazyFreeCore (Regs := Regs) addr (m + n)).dataMem a =
    (fragLazyFreeCore (Regs := Regs) addr m).dataMem a •
      (fragLazyFreeCore (Regs := Regs) (addr + BitVec.ofNat 64 m) n).dataMem a
  simp only [fragLazyFreeCore, h, hm, hn, ↓reduceIte]
  obtain ⟨hiff, _⟩ := sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) h
  by_cases hd1 : (a - addr).toNat < m
  · have hd12 : (a - addr).toNat < m + n := by omega
    have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
      intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
    simp only [hd1, hd12, hnot2, ↓reduceIte]
    rfl
  · by_cases hd12 : (a - addr).toNat < m + n
    · have hd2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n := hiff.mpr ⟨by omega, hd12⟩
      simp only [hd1, hd12, hd2, ↓reduceIte]
      rfl
    · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
        intro hlt; exact hd12 (hiff.mp hlt).2
      simp only [hd1, hd12, hnot2, ↓reduceIte]
      rfl

theorem fragAnonRangeCore_add {Regs : Type} {addr : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64) :
    (fragAnonRangeCore addr (m + n) : MachineFragCore Regs LinuxUR) =
      fragAnonRangeCore addr m • fragAnonRangeCore (addr + BitVec.ofNat 64 m) n := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragAnonRangeCore (Regs := Regs) addr (m + n)).anonMem a =
    (fragAnonRangeCore (Regs := Regs) addr m).anonMem a •
      (fragAnonRangeCore (Regs := Regs) (addr + BitVec.ofNat 64 m) n).anonMem a
  simp only [fragAnonRangeCore, MachineFragCore.anonMem, h, hm, hn, ↓reduceIte]
  obtain ⟨hiff, _⟩ := sub_add_ofNat_toNat_lt_iff (a := a) (addr := addr) h
  by_cases hd1 : (a - addr).toNat < m
  · have hd12 : (a - addr).toNat < m + n := by omega
    have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
      intro hlt; obtain ⟨hge, _⟩ := hiff.mp hlt; omega
    simp only [hd1, hd12, hnot2, ↓reduceIte]
    rfl
  · by_cases hd12 : (a - addr).toNat < m + n
    · have hd2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n := hiff.mpr ⟨by omega, hd12⟩
      simp only [hd1, hd12, hd2, ↓reduceIte]
      rfl
    · have hnot2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := by
        intro hlt; exact hd12 (hiff.mp hlt).2
      simp only [hd1, hd12, hnot2, ↓reduceIte]
      rfl

@[simp] theorem fragMappedPageRangeCore_zero {Regs : Type} (basePage : Nat) :
    (fragMappedPageRangeCore basePage 0 : MachineFragCore Regs LinuxUR) = {} := by
  unfold fragMappedPageRangeCore
  rw [LinuxMemFrag.fragMappedPageRange_zero]
  rfl

theorem fragMappedPageRangeCore_one {Regs : Type} (basePage : Nat) :
    (fragMappedPageRangeCore basePage 1 : MachineFragCore Regs LinuxUR) =
      fragMappedPageTokCore basePage := by
  unfold fragMappedPageRangeCore fragMappedPageTokCore
  rw [LinuxMemFrag.fragMappedPageRange_one]

theorem fragMappedPageRangeCore_add {Regs : Type} (basePage a b : Nat) :
    (fragMappedPageRangeCore basePage (a + b) : MachineFragCore Regs LinuxUR) =
      fragMappedPageRangeCore basePage a • fragMappedPageRangeCore (basePage + a) b := by
  unfold fragMappedPageRangeCore
  rw [LinuxMemFrag.fragMappedPageRange_add, ofLinuxCore_op]

theorem fragMappedPageRangeCore_succ {Regs : Type} (basePage count : Nat) :
    (fragMappedPageRangeCore basePage (count + 1) : MachineFragCore Regs LinuxUR) =
      fragMappedPageTokCore basePage • fragMappedPageRangeCore (basePage + 1) count := by
  unfold fragMappedPageRangeCore fragMappedPageTokCore
  rw [LinuxMemFrag.fragMappedPageRange_succ, ofLinuxCore_op]

theorem fragPtsToCore_op_dfrac {Regs : Type} (addr : BitVec 64) (dq1 dq2 : Iris.DFrac)
    (bs : List (BitVec 8)) :
    (fragPtsToCore addr (dq1 • dq2) bs : MachineFragCore Regs LinuxUR) =
      fragPtsToCore addr dq1 bs • fragPtsToCore addr dq2 bs := by
  apply MachineFragCore.extLinux <;> try rfl
  funext a
  change (fragPtsToCore (Regs := Regs) addr (dq1 • dq2) bs).dataMem a =
    (fragPtsToCore (Regs := Regs) addr dq1 bs).dataMem a •
      (fragPtsToCore (Regs := Regs) addr dq2 bs).dataMem a
  simp only [fragPtsToCore]
  by_cases hlen : bs.length ≤ 2 ^ 64
  · simp only [hlen, ↓reduceIte]
    by_cases hidx : (a - addr).toNat < bs.length
    · simp only [hidx, ↓reduceDIte]
      let b : DiscreteVal (BitVec 8) := ⟨bs[(a - addr).toNat]'hidx⟩
      change some (Iris.Csum.inr (dq1 • dq2, Iris.toAgree b) : DataCellUR) =
        some (Iris.Csum.inr (dq1 • dq2, Iris.ORA.op (Iris.toAgree b) (Iris.toAgree b)) : DataCellUR)
      rw [Iris.Agree.idemp]
    · simp only [hidx, ↓reduceDIte]
      rfl
  · simp only [hlen, ↓reduceIte]
    by_cases ha : (a == 0#64) = true
    · simp only [ha, ↓reduceIte]
      change some (Iris.Csum.inr (.discard, badAgreeByte) : DataCellUR) =
        some (Iris.Csum.inr (Iris.DFrac.discard • Iris.DFrac.discard, badAgreeByte • badAgreeByte) : DataCellUR)
      rw [Iris.DFrac.op_discard, badAgreeByte_idem]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem fragTpidrCore_op_dfrac {Regs : Type} (dq1 dq2 : Iris.DFrac) (tp : BitVec 64) :
    (fragTpidrCore (dq1 • dq2) tp : MachineFragCore Regs LinuxUR) =
      fragTpidrCore dq1 tp • fragTpidrCore dq2 tp := by
  apply MachineFragCore.extLinux <;> try rfl
  let v : DiscreteVal (BitVec 64) := ⟨tp⟩
  change some (dq1 • dq2, Iris.toAgree v) =
    some (dq1 • dq2, Iris.ORA.op (Iris.toAgree v) (Iris.toAgree v))
  rw [Iris.Agree.idemp]

theorem fragFdOwnCore_op_dfrac {Regs : Type} (fd : BitVec 64) (dq1 dq2 : Iris.DFrac)
    (entry : FdEntry) :
    (fragFdOwnCore fd (dq1 • dq2) entry : MachineFragCore Regs LinuxUR) =
      fragFdOwnCore fd dq1 entry • fragFdOwnCore fd dq2 entry := by
  apply MachineFragCore.extLinux <;> try rfl
  funext k
  change (fragFdOwnCore (Regs := Regs) fd (dq1 • dq2) entry).fds k =
    (fragFdOwnCore (Regs := Regs) fd dq1 entry).fds k •
      (fragFdOwnCore (Regs := Regs) fd dq2 entry).fds k
  simp only [fragFdOwnCore, MachineFragCore.fds]
  by_cases h0 : (fd == 0#64) = true
  · simp only [h0, ↓reduceIte]
    by_cases hk : (k == 0#64) = true
    · simp only [hk, ↓reduceIte]
      change some (Iris.DFrac.discard, badAgreeFd) =
        some (Iris.DFrac.discard • Iris.DFrac.discard, badAgreeFd • badAgreeFd)
      rw [Iris.DFrac.op_discard, badAgreeFd_idem]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : (k == fd) = true
    · simp only [hk, ↓reduceIte]
      let v : DiscreteVal FdEntry := ⟨entry⟩
      change some (dq1 • dq2, Iris.toAgree v) =
        some (dq1 • dq2, Iris.ORA.op (Iris.toAgree v) (Iris.toAgree v))
      rw [Iris.Agree.idemp]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem fragFsEntriesCore_op_dfrac {Regs : Type} (dq1 dq2 : Iris.DFrac)
    (entries : FsPath → Option FsEntry) :
    (fragFsEntriesCore (dq1 • dq2) entries : MachineFragCore Regs LinuxUR) =
      fragFsEntriesCore dq1 entries • fragFsEntriesCore dq2 entries := by
  apply MachineFragCore.extLinux <;> try rfl
  let v : DiscreteVal FsView := ⟨.plain entries⟩
  change some (dq1 • dq2, Iris.toAgree v) =
    some (dq1 • dq2, Iris.ORA.op (Iris.toAgree v) (Iris.toAgree v))
  rw [Iris.Agree.idemp]

theorem fragFsTreeCore_op_dfrac {Regs : Type} (dq1 dq2 : Iris.DFrac)
    (tree : FsTree) :
    (fragFsTreeCore (dq1 • dq2) tree : MachineFragCore Regs LinuxUR) =
      fragFsTreeCore dq1 tree • fragFsTreeCore dq2 tree := by
  apply MachineFragCore.extLinux <;> try rfl
  let v : DiscreteVal FsView := ⟨.tree tree⟩
  change some (dq1 • dq2, Iris.toAgree v) =
    some (dq1 • dq2, Iris.ORA.op (Iris.toAgree v) (Iris.toAgree v))
  rw [Iris.Agree.idemp]

/-! ## 11. `ownFragCore` Pure Extraction, Persistence Updates, Agreement, & Disjointness -/

theorem ownFragCore_pure_of_rel_va_oom {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR} {P : Prop}
    (h : ∀ (s : State) (allowOom : Bool),
      UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) → MachineRelPropOomCore V allowOom s b → P) :
    ownFragCore V DivW b ⊢ ⌜P⌝ := by
  intro n x hx
  have hv0 : ✓{0} machineFragWorldCore V DivW b :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  rcases hv0.1 with ⟨⟨⟨s, allowOom, _⟩⟩, hs⟩
  exact h s allowOom hs.1 hs.2.2.2.1

theorem ownFragCore_pure_of_rel_oom {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR} {P : Prop}
    (h : ∀ (s : State) (allowOom : Bool), MachineRelPropOomCore V allowOom s b → P) :
    ownFragCore V DivW b ⊢ ⌜P⌝ :=
  ownFragCore_pure_of_rel_va_oom V DivW fun s allowOom _ hr => h s allowOom hr

theorem ownFragCore_pure_of_rel_va {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR} {P : Prop} [hb : FragOomNeutral b]
    (h : ∀ s : State, UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) → MachineRelPropCore V s b → P) :
    ownFragCore V DivW b ⊢ ⌜P⌝ :=
  ownFragCore_pure_of_rel_va_oom V DivW fun s _ hva hr => by
    have hstrip := machineRelPropOomCore_stripOom V hr
    have heq : b.stripOom = b :=
      MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl
        hb.physBudget_eq.symm rfl rfl rfl rfl rfl rfl
        hb.vaSlots_eq.symm rfl rfl rfl rfl rfl hb.oomMode_eq.symm
    rw [heq] at hstrip
    exact h s hva hstrip

theorem ownFragCore_pure_of_rel {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {b : MachineFragCore Regs LinuxUR} {P : Prop} [FragOomNeutral b]
    (h : ∀ s : State, MachineRelPropCore V s b → P) :
    ownFragCore V DivW b ⊢ ⌜P⌝ :=
  ownFragCore_pure_of_rel_va V DivW fun s _ hr => h s hr

theorem ownFragCore_fragPtsTo_persist {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    ownFragCore V DivW (fragPtsToCore addr dq bs) ⊢
      |==> ownFragCore V DivW (fragPtsToCore addr .discard bs) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  intro a c hc
  change ((fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a) • (bf.dataMem a) = some c at hc
  by_cases hlen : bs.length ≤ 2 ^ 64
  · by_cases hidx : (a - addr).toNat < bs.length
    · let b : DiscreteVal (BitVec 8) := ⟨bs[(a - addr).toNat]'hidx⟩
      have hfrag_d : (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a =
          some (.inr (.discard, Iris.toAgree b)) := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hfrag_q : (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a =
          some (.inr (dq, Iris.toAgree b)) := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      rw [hfrag_d] at hc
      cases hbfa : bf.dataMem a with
      | none =>
        rw [hbfa] at hc
        injection hc with hc_eq
        subst hc_eq
        have hold : ((fragPtsToCore (Regs := Regs) addr dq bs) • bf).dataMem a =
            some (.inr (dq, Iris.toAgree b)) := by
          change (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a • bf.dataMem a = _
          rw [hfrag_q, hbfa]; rfl
        obtain ⟨_, b', hb', hnlf, hr8, hperm⟩ := hdata a _ hold
        refine ⟨Iris.DFrac.valid_discard, b', hb', hnlf, hr8, ?_⟩
        cases dq with
        | discard => exact hperm
        | own _ | ownDiscard _ => rw [hperm]; rfl
      | some c2 =>
        rw [hbfa] at hc
        have hold_cell : ((fragPtsToCore (Regs := Regs) addr dq bs) • bf).dataMem a =
            Iris.ORA.op (some (.inr (dq, Iris.toAgree b) : DataCellUR)) (some c2) := by
          change (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a • bf.dataMem a = _
          rw [hfrag_q, hbfa]
        cases c2 with
        | inl _ =>
          exact False.elim (hdata a .invalid hold_cell)
        | invalid =>
          exact False.elim (hdata a .invalid hold_cell)
        | inr p2 =>
          rcases p2 with ⟨dq2, ag2⟩
          injection hc with hc_eq
          subst hc_eq
          obtain ⟨hdq_op, b', hb', hnlf, hr8, hperm⟩ := hdata a _ hold_cell
          have hdq' : ✓ (Iris.DFrac.discard • dq2) :=
            Iris.ORA.Discrete.discrete_valid
              (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN)
          refine ⟨hdq', b', hb', hnlf, hr8, ?_⟩
          cases dq2 with
          | discard =>
            change ((V.stateMem s).perm a).r = true
            cases dq with
            | discard => exact hperm
            | own _ | ownDiscard _ =>
              change (V.stateMem s).perm a = some Perm.rw at hperm
              rw [hperm]; rfl
          | own _ | ownDiscard _ =>
            change (V.stateMem s).perm a = some Perm.rw
            cases dq <;> exact hperm
    · have hfrag_d : (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a = none := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have hfrag_q : (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a = none := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have heq : ((fragPtsToCore (Regs := Regs) addr dq bs) • bf).dataMem a = some c := by
        change (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a • bf.dataMem a = some c
        rw [hfrag_q]; rw [hfrag_d] at hc; exact hc
      exact hdata a c heq
  · have heq_fn : (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a =
        (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a := by
      simp only [fragPtsToCore, hlen, ↓reduceIte]
    have heq : ((fragPtsToCore (Regs := Regs) addr dq bs) • bf).dataMem a = some c := by
      change (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a • bf.dataMem a = some c
      rw [← heq_fn]; exact hc
    exact hdata a c heq

theorem ownFragCore_fragPtsTo_uninit_of_full {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFragCore V DivW (fragPtsToCore addr (.own 1) bs) ⊢
      |==> ownFragCore V DivW (fragPtsToUninitCore addr bs.length) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  by_cases hlen : bs.length ≤ 2 ^ 64
  · rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
    refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
    intro a c hc
    change ((fragPtsToUninitCore (Regs := Regs) addr bs.length).dataMem a) • (bf.dataMem a) = some c at hc
    by_cases hidx : (a - addr).toNat < bs.length
    · let b := bs[(a - addr).toNat]'hidx
      have hfrag_q : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hcell : ∀ c0,
          Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
            (bf.dataMem a) = some c0 → DataCellRel (V.stateMem s) a c0 := by
        intro c0 hc0
        apply hdata a c0
        change (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c0
        rw [hfrag_q]; exact hc0
      obtain ⟨hbfa, hperm, hnlf, _⟩ := dataCellRel_op_own_one_frame_none hcell
      have hfrag_u : (fragPtsToUninitCore (Regs := Regs) addr bs.length).dataMem a =
          some (.inl (.excl (DiscreteVal.mk .uninit))) := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      rw [hfrag_u, hbfa] at hc
      injection hc with hc_eq
      subst hc_eq
      exact ⟨hperm, hnlf⟩
    · have hfrag_u : (fragPtsToUninitCore (Regs := Regs) addr bs.length).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hfrag_q : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a = none := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      apply hdata a c
      change (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c
      rw [hfrag_q]; rw [hfrag_u] at hc; exact hc
  · exfalso
    have hvf := (machineRelPropOomCore_valid_parts V hrel).2.2.1 0#64
    have hv0 : ✓ ((fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem 0#64) :=
      Iris.ORA.valid_op_left hvf
    have hfrag0 : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem 0#64 =
        some (.inr (.discard, badAgreeByte)) := by
      simp [fragPtsToCore, hlen]
    rw [hfrag0] at hv0
    have hv_ag : ✓ badAgreeByte := by
      have hv0n : ✓{0} (some (Iris.Csum.inr (Iris.DFrac.discard, badAgreeByte) : DataCellUR)) :=
        hv0.validN
      exact Iris.ORA.Discrete.discrete_valid hv0n.2
    exact badAgreeByte_not_valid hv_ag

theorem ownFragCore_fragAnonRange_drop {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (addr : BitVec 64) (len : Nat) :
    ownFragCore V DivW (fragAnonRangeCore addr len) ⊢ |==> ownFragCore V DivW {} := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  have hbf : MachineRelPropCore V s bf :=
    machineRelPropCore_mono V hrel ⟨fragAnonRangeCore addr len, Iris.ORA.comm⟩
  have hunit : ({} : MachineFragCore Regs LinuxUR) = Iris.UORA.unit := rfl
  rw [hunit, Iris.UORA.unit_left_id]
  exact hbf

theorem ownFragCore_fragPtsToUninit_lazyFree {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (addr : BitVec 64) (len : Nat) :
    ownFragCore V DivW (fragPtsToUninitCore addr len) ⊢
      |==> ownFragCore V DivW (fragLazyFreeCore addr len) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  by_cases hlen : len ≤ 2 ^ 64
  · rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl⟩
    refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl⟩
    intro a c hc
    change ((fragLazyFreeCore (Regs := Regs) addr len).dataMem a) • (bf.dataMem a) = some c at hc
    by_cases hidx : (a - addr).toNat < len
    · have hfu : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a =
          some (.inl (.excl (DiscreteVal.mk .uninit))) := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hcell : ∀ c0,
          Iris.ORA.op (some (.inl (.excl (DiscreteVal.mk .uninit)) : DataCellUR))
            (bf.dataMem a) = some c0 → DataCellRel (V.stateMem s) a c0 := by
        intro c0 hc0
        apply hdata a c0
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • bf.dataMem a = some c0
        rw [hfu]; exact hc0
      obtain ⟨hbfa, hperm, _⟩ := dataCellRel_op_uninit_frame_none hcell
      have hfl : (fragLazyFreeCore (Regs := Regs) addr len).dataMem a =
          some (.inl (.excl (DiscreteVal.mk .lazyFree))) := by
        simp only [fragLazyFreeCore, hlen, hidx, ↓reduceIte]
      rw [hfl, hbfa] at hc
      injection hc with hc_eq; subst hc_eq
      exact hperm
    · have hfu : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hfl : (fragLazyFreeCore (Regs := Regs) addr len).dataMem a = none := by
        simp only [fragLazyFreeCore, hlen, hidx, ↓reduceIte]
      apply hdata a c
      change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • bf.dataMem a = some c
      rw [hfu]; rw [hfl] at hc; exact hc
  · exfalso
    have hr1 : MachineRelPropCore V s (fragPtsToUninitCore addr len) :=
      machineRelPropCore_mono V hrel ⟨bf, rfl⟩
    have hd0 : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem 0#64 = some .invalid := by
      simp [fragPtsToUninitCore, hlen]
    exact hr1.2.2.1 0#64 .invalid hd0

theorem ownFragCore_fragPtsTo_lazyFree_of_full {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFragCore V DivW (fragPtsToCore addr (.own 1) bs) ⊢
      |==> ownFragCore V DivW (fragLazyFreeCore addr bs.length) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  by_cases hlen : bs.length ≤ 2 ^ 64
  · rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl⟩
    refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl⟩
    intro a c hc
    change ((fragLazyFreeCore (Regs := Regs) addr bs.length).dataMem a) • (bf.dataMem a) = some c at hc
    by_cases hidx : (a - addr).toNat < bs.length
    · let b := bs[(a - addr).toNat]'hidx
      have hfrag_q : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hcell : ∀ c0,
          Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
            (bf.dataMem a) = some c0 → DataCellRel (V.stateMem s) a c0 := by
        intro c0 hc0
        apply hdata a c0
        change (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c0
        rw [hfrag_q]; exact hc0
      obtain ⟨hbfa, hperm, _, _⟩ := dataCellRel_op_own_one_frame_none hcell
      have hfl : (fragLazyFreeCore (Regs := Regs) addr bs.length).dataMem a =
          some (.inl (.excl (DiscreteVal.mk .lazyFree))) := by
        simp only [fragLazyFreeCore, hlen, hidx, ↓reduceIte]
      rw [hfl, hbfa] at hc
      injection hc with hc_eq; subst hc_eq
      exact hperm
    · have hfl : (fragLazyFreeCore (Regs := Regs) addr bs.length).dataMem a = none := by
        simp only [fragLazyFreeCore, hlen, hidx, ↓reduceIte]
      have hfrag_q : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a = none := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      apply hdata a c
      change (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c
      rw [hfrag_q]; rw [hfl] at hc; exact hc
  · exfalso
    have hvf := (machineRelPropOomCore_valid_parts V hrel).2.2.1 0#64
    have hv0 : ✓ ((fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem 0#64) :=
      Iris.ORA.valid_op_left hvf
    have hfrag0 : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem 0#64 =
        some (.inr (.discard, badAgreeByte)) := by
      simp [fragPtsToCore, hlen]
    rw [hfrag0] at hv0
    have hv_ag : ✓ badAgreeByte := by
      have hv0n : ✓{0} (some (Iris.Csum.inr (Iris.DFrac.discard, badAgreeByte) : DataCellUR)) :=
        hv0.validN
      exact Iris.ORA.Discrete.discrete_valid hv0n.2
    exact badAgreeByte_not_valid hv_ag

theorem ownFragCore_fragBrkUnmapped_shrink {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {lo hi lo' hi' : Nat}
    (hlo : lo ≤ lo') (hmid : lo' ≤ hi') (hhi : hi' ≤ hi) :
    ownFragCore V DivW (fragBrkUnmappedCore lo hi) ⊢
      |==> ownFragCore V DivW (fragBrkUnmappedCore lo' hi') := by
  refine ownFragCore_bupd_update_oom V DivW ?_ rfl
  intro s allowOom bf hrel
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  refine ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, ?_, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  cases allowOom with
  | false => exact vaSlotsRelCore_brkWindow_shrink hva hlo hmid hhi
  | true =>
    have hva_strict : VaSlotsRelCore V.vaCfg (V.stateMem s) ((LinuxMemFrag.fragBrkUnmapped lo hi).os.vaSlots • bf.vaSlots) := by
      have hva' : VaSlotsRelOomCore V.vaCfg (V.stateMem s) ((LinuxMemFrag.fragBrkUnmapped lo hi).os.vaSlots • bf.vaSlots) := hva
      unfold VaSlotsRelOomCore at hva'
      unfold VaSlotsRelCore
      cases hbw : bf.vaSlots.brkWin with
      | none =>
        have hbw' : ((LinuxMemFrag.fragBrkUnmapped lo hi).os.vaSlots • bf.vaSlots).brkWin =
            some (.excl ⟨(lo, hi)⟩) := by
          change Iris.ORA.op (some (Iris.Excl.excl ⟨(lo, hi)⟩)) bf.vaSlots.brkWin = _
          rw [hbw]; rfl
        rw [hbw'] at hva' ⊢; exact hva'
      | some _ =>
        have hbw' : ((LinuxMemFrag.fragBrkUnmapped lo hi).os.vaSlots • bf.vaSlots).brkWin =
            some .invalid := by
          change Iris.ORA.op (some (Iris.Excl.excl ⟨(lo, hi)⟩)) bf.vaSlots.brkWin = _
          rw [hbw]; rfl
        rw [hbw'] at hva'; exact False.elim hva'
    exact vaSlotsRelCore_to_oom (vaSlotsRelCore_brkWindow_shrink hva_strict hlo hmid hhi)

theorem ownFragCore_fragTpidr_persist {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (dq : Iris.DFrac) (tp : BitVec 64) :
    ownFragCore V DivW (fragTpidrCore dq tp) ⊢
      |==> ownFragCore V DivW (fragTpidrCore .discard tp) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  exact ⟨hregs, (dfracAgreeOptRel_op_persist htpidr).2, hdata, hcode, hanon, hbrk, hphys,
    hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩

theorem ownFragCore_fragFsEntries_persist {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) :
    ownFragCore V DivW (fragFsEntriesCore dq entries) ⊢
      |==> ownFragCore V DivW (fragFsEntriesCore .discard entries) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  have hfds' : FdsRel (V.stateOs s).fs (fragFsEntriesCore (Regs := Regs) .discard entries • bf).os :=
    ⟨fun _ => hfds.1 (linuxUR_hasFsRes_op_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      hfds.2⟩
  exact ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys,
    hfds', hfdc, hstdin, hstdout, hstderr, (dfracAgreePredOptRel_op_persist hfs).2, hva, hsa, hsas, hexcl, hsm, hsp⟩

theorem ownFragCore_fragFsTree_persist {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (dq : Iris.DFrac) (tree : FsTree) :
    ownFragCore V DivW (fragFsTreeCore dq tree) ⊢
      |==> ownFragCore V DivW (fragFsTreeCore .discard tree) := by
  apply ownFragCore_bupd_update
  · intro s bf hrel
    rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
    have hfds' : FdsRel (V.stateOs s).fs (fragFsTreeCore (Regs := Regs) .discard tree • bf).os :=
      ⟨fun _ => hfds.1 (linuxUR_hasFsRes_op_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        hfds.2⟩
    exact ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys,
      hfds', hfdc, hstdin, hstdout, hstderr, (dfracAgreePredOptRel_op_persist hfs).2, hva, hsa, hsas, hexcl, hsm, hsp⟩
  · rfl
  · rfl

theorem ownFragCore_fragFsTree_to_fragFsEntries {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (tree : FsTree) :
    ownFragCore V DivW (fragFsTreeCore (.own 1) tree) ⊢
      |==> ownFragCore V DivW (fragFsEntriesCore (.own 1) tree.entries) := by
  apply ownFragCore_bupd_update
  · intro s bf hrel
    rcases (machineRelPropCore_iff_linux V s _).mp hrel with ⟨hregs, htpidr, hexcl, hic, hlin⟩
    refine (machineRelPropCore_iff_linux V s _).mpr ⟨hregs, htpidr, hexcl, hic, ?_⟩
    exact linuxMemRel_fsTree_to_fsEntries (frame := toLinuxCore bf) hlin
  · rfl
  · rfl

theorem ownFragCore_fragFdOwn_persist {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) :
    ownFragCore V DivW (fragFdOwnCore fd dq entry) ⊢
      |==> ownFragCore V DivW (fragFdOwnCore fd .discard entry) := by
  refine ownFragCore_bupd_update V DivW ?_ rfl
  intro s bf hrel
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, ?_, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨fun _ => hfds.1 (linuxUR_hasFsRes_op_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))), ?_⟩
  · by_cases h0 : (fd == 0#64) = true
    · exact ⟨0#64, by simp [fragFdOwnCore, h0]⟩
    · exact ⟨fd, by simp [fragFdOwnCore, h0]⟩
  intro k x hx
  change ((fragFdOwnCore (Regs := Regs) fd .discard entry).fds k) • (bf.fds k) = some x at hx
  by_cases h0 : (fd == 0#64) = true
  · have heq_fn : (fragFdOwnCore (Regs := Regs) fd .discard entry).fds k =
        (fragFdOwnCore (Regs := Regs) fd dq entry).fds k := by
      simp [fragFdOwnCore, h0]
    apply hfds.2 k x
    change (fragFdOwnCore (Regs := Regs) fd dq entry).fds k • bf.fds k = some x
    rw [← heq_fn]; exact hx
  · by_cases hk : k = fd
    · have hfrag_d : (fragFdOwnCore (Regs := Regs) fd .discard entry).fds k =
          some (.discard, Iris.toAgree (DiscreteVal.mk entry)) := by
        simp [fragFdOwnCore, h0, hk]
      have hfrag_q : (fragFdOwnCore (Regs := Regs) fd dq entry).fds k =
          some (dq, Iris.toAgree (DiscreteVal.mk entry)) := by
        simp [fragFdOwnCore, h0, hk]
      rw [hfrag_d] at hx
      cases hbfk : bf.fds k with
      | none =>
        rw [hbfk] at hx
        injection hx with hx_eq
        subst hx_eq
        have hold : ((fragFdOwnCore (Regs := Regs) fd dq entry) • bf).fds k =
            some (dq, Iris.toAgree (DiscreteVal.mk entry)) := by
          change (fragFdOwnCore (Regs := Regs) fd dq entry).fds k • bf.fds k = _
          rw [hfrag_q, hbfk]; rfl
        obtain ⟨hne, _, e', he', hsfd⟩ := hfds.2 k _ hold
        exact ⟨hne, Iris.DFrac.valid_discard, e', he', hsfd⟩
      | some p2 =>
        rcases p2 with ⟨dq2, ag2⟩
        rw [hbfk] at hx
        injection hx with hx_eq
        subst hx_eq
        have hold : ((fragFdOwnCore (Regs := Regs) fd dq entry) • bf).fds k =
            some (dq • dq2, Iris.ORA.op (Iris.toAgree (DiscreteVal.mk entry)) ag2) := by
          change (fragFdOwnCore (Regs := Regs) fd dq entry).fds k • bf.fds k = _
          rw [hfrag_q, hbfk]; rfl
        obtain ⟨hne, hdq_op, e', he', hsfd⟩ := hfds.2 k _ hold
        have hdq' : ✓ (Iris.DFrac.discard • dq2) :=
          Iris.ORA.Discrete.discrete_valid
            (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN)
        exact ⟨hne, hdq', e', he', hsfd⟩
    · have hfrag_d : (fragFdOwnCore (Regs := Regs) fd .discard entry).fds k = none := by
        simp [fragFdOwnCore, h0, hk]
      have hfrag_q : (fragFdOwnCore (Regs := Regs) fd dq entry).fds k = none := by
        simp [fragFdOwnCore, h0, hk]
      apply hfds.2 k x
      change (fragFdOwnCore (Regs := Regs) fd dq entry).fds k • bf.fds k = some x
      rw [hfrag_q]; rw [hfrag_d] at hx; exact hx

theorem machineRelPropCore_fragPtsTo_read8 {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {addr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hrel : MachineRelPropCore V s (fragPtsToCore addr dq bs)) :
    bs.length ≤ 2 ^ 64 ∧
      ∀ (i : Nat) (hi : i < bs.length),
        (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  by_cases hlen : bs.length ≤ 2 ^ 64
  · refine ⟨hlen, fun i hi => ?_⟩
    have hi_lt : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi hlen
    let a := addr + BitVec.ofNat 64 i
    have hsub : (a - addr).toNat = i := by
      have ha : a - addr = BitVec.ofNat 64 i := by
        dsimp only [a]
        rw [BitVec.add_comm addr, BitVec.add_sub_cancel]
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
    have hidx : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
    have hfrag : (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a =
        some (.inr (dq, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
      simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, b', hb', _, hr8, _⟩ := hrel.2.2.1 a _ hfrag
    have heq : (⟨bs[(a - addr).toNat]'hidx⟩ : DiscreteVal (BitVec 8)) = ⟨b'⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hb')
    cases heq
    rw [hr8]
    congr 1
  · exfalso
    have hv1 : ✓ (fragPtsToCore (Regs := Regs) addr dq bs) := machineRelPropCore_valid V hrel
    have hv0 : ✓ ((fragPtsToCore (Regs := Regs) addr dq bs).dataMem 0#64) := hv1.2.2.1 0#64
    have hfrag0 : (fragPtsToCore (Regs := Regs) addr dq bs).dataMem 0#64 =
        some (.inr (.discard, badAgreeByte)) := by
      simp [fragPtsToCore, hlen]
    rw [hfrag0] at hv0
    have hv_ag : ✓ badAgreeByte :=
      Iris.ORA.Discrete.discrete_valid (hv0.validN).2
    exact badAgreeByte_not_valid hv_ag

theorem ownFragCore_fragPtsTo_agree {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {addr : BitVec 64} {dq1 dq2 : Iris.DFrac} {bs1 bs2 : List (BitVec 8)}
    (hlen_eq : bs1.length = bs2.length) :
    iprop(ownFragCore V DivW (fragPtsToCore addr dq1 bs1) ∗
      ownFragCore V DivW (fragPtsToCore addr dq2 bs2)) ⊢
      ⌜bs1 = bs2⌝ := by
  rw [← ownFragCore_op]
  apply ownFragCore_pure_of_rel
  intro s hrel
  have h1 : MachineRelPropCore V s (fragPtsToCore addr dq1 bs1) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have h2 : MachineRelPropCore V s (fragPtsToCore addr dq2 bs2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hr1⟩ := machineRelPropCore_fragPtsTo_read8 V h1
  obtain ⟨_, hr2⟩ := machineRelPropCore_fragPtsTo_read8 V h2
  exact List.ext_getElem hlen_eq fun i hi1 hi2 => (hr1 i hi1).symm.trans (hr2 i hi2)

theorem ownFragCore_fragPtsTo_disjoint_full {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {addr : BitVec 64} {dq : Iris.DFrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    iprop(ownFragCore V DivW (fragPtsToCore addr (.own 1) bs1) ∗
      ownFragCore V DivW (fragPtsToCore addr dq bs2)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragPtsToCore addr (.own 1) bs1) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragPtsToCore addr dq bs2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  obtain ⟨hlen1, _⟩ := machineRelPropCore_fragPtsTo_read8 V hr1
  obtain ⟨hlen2, _⟩ := machineRelPropCore_fragPtsTo_read8 V hr2
  have hidx1 : (addr - addr).toNat < bs1.length := by simp [BitVec.sub_self, h1]
  have hidx2 : (addr - addr).toNat < bs2.length := by simp [BitVec.sub_self, h2]
  have hf1 : (fragPtsToCore (Regs := Regs) addr (.own 1) bs1).dataMem addr =
      some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs1[(addr - addr).toNat]'hidx1)))) := by
    simp only [fragPtsToCore, hlen1, hidx1, ↓reduceIte, ↓reduceDIte]
  have hf2 : (fragPtsToCore (Regs := Regs) addr dq bs2).dataMem addr =
      some (.inr (dq, Iris.toAgree (DiscreteVal.mk (bs2[(addr - addr).toNat]'hidx2)))) := by
    simp only [fragPtsToCore, hlen2, hidx2, ↓reduceIte, ↓reduceDIte]
  have hv : ✓ ((fragPtsToCore (Regs := Regs) addr (.own 1) bs1 •
      fragPtsToCore (Regs := Regs) addr dq bs2).dataMem addr) :=
    (machineRelPropCore_valid V hrel).2.2.1 addr
  change ✓ ((fragPtsToCore (Regs := Regs) addr (.own 1) bs1).dataMem addr •
    (fragPtsToCore (Regs := Regs) addr dq bs2).dataMem addr) at hv
  rw [hf1, hf2] at hv
  exact Iris.DFrac.own_whole_exclusive.exclusive0_l dq (hv.validN).1

private theorem bv64_toNat_sub_of_le {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 1 * 2 ^ 64 := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem ownFragCore_fragPtsToUninit_disjoint_ptsTo {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {a1 a2 : BitVec 64} {n1 : Nat}
    {dq : Iris.DFrac} {bs : List (BitVec 8)} :
    iprop(ownFragCore V DivW (fragPtsToUninitCore a1 n1) ∗
      ownFragCore V DivW (fragPtsToCore a2 dq bs)) ⊢
      ⌜n1 = 0 ∨ bs.length = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ := by
  rw [← ownFragCore_op]
  apply ownFragCore_pure_of_rel
  intro s hrel
  by_cases hn1 : n1 = 0
  · exact Or.inl hn1
  · by_cases hbs : bs.length = 0
    · exact Or.inr (Or.inl hbs)
    · by_cases h12 : a1.toNat + n1 ≤ a2.toNat
      · exact Or.inr (Or.inr (Or.inl h12))
      · by_cases h21 : a2.toNat + bs.length ≤ a1.toNat
        · exact Or.inr (Or.inr (Or.inr h21))
        · exfalso
          have hr1 : MachineRelPropCore V s (fragPtsToUninitCore a1 n1) :=
            machineRelPropCore_mono V hrel ⟨_, rfl⟩
          have hr2 : MachineRelPropCore V s (fragPtsToCore a2 dq bs) :=
            machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
          obtain ⟨hlen2, _⟩ := machineRelPropCore_fragPtsTo_read8 V hr2
          by_cases hlen1 : n1 ≤ 2 ^ 64
          · let a : BitVec 64 := if a1.toNat ≤ a2.toNat then a2 else a1
            have hidx1 : (a - a1).toNat < n1 := by
              dsimp only [a]
              by_cases hle : a1.toNat ≤ a2.toNat
              · simp only [hle, ↓reduceIte]
                rw [bv64_toNat_sub_of_le hle]
                omega
              · simp only [hle, ↓reduceIte, BitVec.sub_self]
                change 0 < n1
                omega
            have hidx2 : (a - a2).toNat < bs.length := by
              dsimp only [a]
              by_cases hle : a1.toNat ≤ a2.toNat
              · simp only [hle, ↓reduceIte, BitVec.sub_self]
                change 0 < bs.length
                omega
              · simp only [hle, ↓reduceIte]
                have hle2 : a2.toNat ≤ a1.toNat := by omega
                rw [bv64_toNat_sub_of_le hle2]
                omega
            have hf1 : (fragPtsToUninitCore (Regs := Regs) a1 n1).dataMem a =
                some (.inl (.excl (DiscreteVal.mk .uninit))) := by
              simp only [fragPtsToUninitCore, hlen1, hidx1, ↓reduceIte]
            have hf2 : (fragPtsToCore (Regs := Regs) a2 dq bs).dataMem a =
                some (.inr (dq, Iris.toAgree (DiscreteVal.mk (bs[(a - a2).toNat]'hidx2)))) := by
              simp only [fragPtsToCore, hlen2, hidx2, ↓reduceIte, ↓reduceDIte]
            have hv : ✓ ((fragPtsToUninitCore (Regs := Regs) a1 n1 •
                fragPtsToCore (Regs := Regs) a2 dq bs).dataMem a) :=
              (machineRelPropCore_valid V hrel).2.2.1 a
            change ✓ ((fragPtsToUninitCore (Regs := Regs) a1 n1).dataMem a •
              (fragPtsToCore (Regs := Regs) a2 dq bs).dataMem a) at hv
            rw [hf1, hf2] at hv
            exact hv
          · have hd0 : (fragPtsToUninitCore (Regs := Regs) a1 n1).dataMem 0#64 = some .invalid := by
              simp [fragPtsToUninitCore, hlen1]
            exact hr1.2.2.1 0#64 .invalid hd0

theorem ownFragCore_fragCodeAt_disjoint_ptsTo_own {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {addr : BitVec 64} {q : Iris.Qp}
    {bs1 bs2 : List (BitVec 8)} (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    iprop(ownFragCore V DivW (fragCodeAtCore addr bs1) ∗
      ownFragCore V DivW (fragPtsToCore addr (.own q) bs2)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragCodeAtCore addr bs1) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragPtsToCore addr (.own q) bs2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  obtain ⟨hlen2, _⟩ := machineRelPropCore_fragPtsTo_read8 V hr2
  by_cases hlen1 : bs1.length ≤ 2 ^ 64
  · have hidx1 : (addr - addr).toNat < bs1.length := by simp [BitVec.sub_self, h1]
    have hidx2 : (addr - addr).toNat < bs2.length := by simp [BitVec.sub_self, h2]
    have hc1 : (fragCodeAtCore (Regs := Regs) addr bs1).codeMem addr =
        some (Iris.toAgree (DiscreteVal.mk (bs1[(addr - addr).toNat]'hidx1))) := by
      simp only [fragCodeAtCore, hlen1, hidx1, ↓reduceIte, ↓reduceDIte]
    have hd2 : (fragPtsToCore (Regs := Regs) addr (.own q) bs2).dataMem addr =
        some (.inr (.own q, Iris.toAgree (DiscreteVal.mk (bs2[(addr - addr).toNat]'hidx2)))) := by
      simp only [fragPtsToCore, hlen2, hidx2, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, _, hperm_rx, _, _⟩ := hr1.2.2.2.1 addr _ hc1
    obtain ⟨_, _, _, _, _, hperm_rw⟩ := hr2.2.2.1 addr _ hd2
    change (V.stateMem s).perm addr = some Perm.rw at hperm_rw
    rw [hperm_rx] at hperm_rw
    cases hperm_rw
  · have hv1 : ✓ ((fragCodeAtCore (Regs := Regs) addr bs1).codeMem 0#64) :=
      (machineRelPropCore_valid V hr1).2.2.2.1 0#64
    have hc0 : (fragCodeAtCore (Regs := Regs) addr bs1).codeMem 0#64 = some badAgreeByte := by
      simp [fragCodeAtCore, hlen1]
    rw [hc0] at hv1
    exact badAgreeByte_not_valid (Iris.ORA.Discrete.discrete_valid hv1.validN)

theorem ownFragCore_fragCodeAt_disjoint_uninit {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (h1 : 0 < bs.length) (h2 : 0 < n) :
    iprop(ownFragCore V DivW (fragCodeAtCore addr bs) ∗
      ownFragCore V DivW (fragPtsToUninitCore addr n)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragCodeAtCore addr bs) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragPtsToUninitCore addr n) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  by_cases hlen1 : bs.length ≤ 2 ^ 64
  · by_cases hlen2 : n ≤ 2 ^ 64
    · have hidx1 : (addr - addr).toNat < bs.length := by simp [BitVec.sub_self, h1]
      have hidx2 : (addr - addr).toNat < n := by simp [BitVec.sub_self, h2]
      have hc1 : (fragCodeAtCore (Regs := Regs) addr bs).codeMem addr =
          some (Iris.toAgree (DiscreteVal.mk (bs[(addr - addr).toNat]'hidx1))) := by
        simp only [fragCodeAtCore, hlen1, hidx1, ↓reduceIte, ↓reduceDIte]
      have hd2 : (fragPtsToUninitCore (Regs := Regs) addr n).dataMem addr =
          some (.inl (.excl (DiscreteVal.mk .uninit))) := by
        simp only [fragPtsToUninitCore, hlen2, hidx2, ↓reduceIte]
      obtain ⟨_, _, hperm_rx, _, _⟩ := hr1.2.2.2.1 addr _ hc1
      have hperm_rw : (V.stateMem s).perm addr = some Perm.rw := (hr2.2.2.1 addr _ hd2).1
      rw [hperm_rx] at hperm_rw
      cases hperm_rw
    · have hd0 : (fragPtsToUninitCore (Regs := Regs) addr n).dataMem 0#64 = some .invalid := by
        simp [fragPtsToUninitCore, hlen2]
      exact hr2.2.2.1 0#64 .invalid hd0
  · have hv1 : ✓ ((fragCodeAtCore (Regs := Regs) addr bs).codeMem 0#64) :=
      (machineRelPropCore_valid V hr1).2.2.2.1 0#64
    have hc0 : (fragCodeAtCore (Regs := Regs) addr bs).codeMem 0#64 = some badAgreeByte := by
      simp [fragCodeAtCore, hlen1]
    rw [hc0] at hv1
    exact badAgreeByte_not_valid (Iris.ORA.Discrete.discrete_valid hv1.validN)

theorem ownFragCore_fragCodeAt_disjoint_protNone {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (h1 : 0 < bs.length) (h2 : 0 < n) :
    iprop(ownFragCore V DivW (fragCodeAtCore addr bs) ∗
      ownFragCore V DivW (fragProtNoneCore addr n)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragCodeAtCore addr bs) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragProtNoneCore addr n) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  by_cases hlen1 : bs.length ≤ 2 ^ 64
  · by_cases hlen2 : n ≤ 2 ^ 64
    · have hidx1 : (addr - addr).toNat < bs.length := by simp [BitVec.sub_self, h1]
      have hidx2 : (addr - addr).toNat < n := by simp [BitVec.sub_self, h2]
      have hc1 : (fragCodeAtCore (Regs := Regs) addr bs).codeMem addr =
          some (Iris.toAgree (DiscreteVal.mk (bs[(addr - addr).toNat]'hidx1))) := by
        simp only [fragCodeAtCore, hlen1, hidx1, ↓reduceIte, ↓reduceDIte]
      have hd2 : (fragProtNoneCore (Regs := Regs) addr n).dataMem addr =
          some (.inl (.excl (DiscreteVal.mk .protNone))) := by
        simp only [fragProtNoneCore, hlen2, hidx2, ↓reduceIte]
      obtain ⟨_, _, hperm_rx, _, _⟩ := hr1.2.2.2.1 addr _ hc1
      have hperm_pn : (V.stateMem s).perm addr = some Perm.protNone := (hr2.2.2.1 addr _ hd2).1
      rw [hperm_rx] at hperm_pn
      cases hperm_pn
    · have hd0 : (fragProtNoneCore (Regs := Regs) addr n).dataMem 0#64 = some .invalid := by
        simp [fragProtNoneCore, hlen2]
      exact hr2.2.2.1 0#64 .invalid hd0
  · have hv1 : ✓ ((fragCodeAtCore (Regs := Regs) addr bs).codeMem 0#64) :=
      (machineRelPropCore_valid V hr1).2.2.2.1 0#64
    have hc0 : (fragCodeAtCore (Regs := Regs) addr bs).codeMem 0#64 = some badAgreeByte := by
      simp [fragCodeAtCore, hlen1]
    rw [hc0] at hv1
    exact badAgreeByte_not_valid (Iris.ORA.Discrete.discrete_valid hv1.validN)

theorem ownFragCore_fragTpidr_agree {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {dq1 dq2 : Iris.DFrac} {tp1 tp2 : BitVec 64} :
    iprop(ownFragCore V DivW (fragTpidrCore dq1 tp1) ∗
      ownFragCore V DivW (fragTpidrCore dq2 tp2)) ⊢ ⌜tp1 = tp2⌝ := by
  rw [← ownFragCore_op]
  apply ownFragCore_pure_of_rel
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragTpidrCore dq1 tp1) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragTpidrCore dq2 tp2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  have heq1 : (⟨tp1⟩ : DiscreteVal (BitVec 64)) = ⟨V.stateTpidr s⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr1.2.1.2)
  have heq2 : (⟨tp2⟩ : DiscreteVal (BitVec 64)) = ⟨V.stateTpidr s⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr2.2.1.2)
  cases heq1; cases heq2; rfl

theorem ownFragCore_fragFsEntries_agree {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {dq1 dq2 : Iris.DFrac} {e1 e2 : FsPath → Option FsEntry} :
    iprop(ownFragCore V DivW (fragFsEntriesCore dq1 e1) ∗
      ownFragCore V DivW (fragFsEntriesCore dq2 e2)) ⊢ ⌜e1 = e2⌝ := by
  rw [← ownFragCore_op]
  apply ownFragCore_pure_of_rel
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragFsEntriesCore dq1 e1) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragFsEntriesCore dq2 e2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfs1, _, _, _, _, _, _⟩ := hr1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfs2, _, _, _, _, _, _⟩ := hr2
  obtain ⟨_, v1, hag1, hr1v⟩ := hfs1
  obtain ⟨_, v2, hag2, hr2v⟩ := hfs2
  cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag1)
  cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag2)
  exact hr1v.1.symm.trans hr2v.1

theorem ownFragCore_fragFsTree_agree {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {dq1 dq2 : Iris.DFrac} {t1 t2 : FsTree} :
    iprop(ownFragCore V DivW (fragFsTreeCore dq1 t1) ∗
      ownFragCore V DivW (fragFsTreeCore dq2 t2)) ⊢ ⌜t1 = t2⌝ := by
  rw [← ownFragCore_op]
  apply ownFragCore_pure_of_rel
  intro s hrel
  have hr1 : MachineRelPropCore V s (fragFsTreeCore dq1 t1) :=
    machineRelPropCore_mono V hrel ⟨_, rfl⟩
  have hr2 : MachineRelPropCore V s (fragFsTreeCore dq2 t2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfs1, _, _, _, _, _, _⟩ := hr1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfs2, _, _, _, _, _, _⟩ := hr2
  obtain ⟨_, v1, hag1, hr1v⟩ := hfs1
  obtain ⟨_, v2, hag2, hr2v⟩ := hfs2
  cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag1)
  cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag2)
  exact hr1v.1.symm.trans hr2v.1

theorem ownFragCore_fragSigActions_disjoint {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {a1 a2 : BitVec 32 → SigAction} :
    iprop(ownFragCore V DivW (fragSigActionsCore a1) ∗
      ownFragCore V DivW (fragSigActionsCore a2)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ownFragCore_fragSigAltStack_disjoint {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {s1 s2 : SigAltStack} :
    iprop(ownFragCore V DivW (fragSigAltStackCore s1) ∗
      ownFragCore V DivW (fragSigAltStackCore s2)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ownFragCore_fragSigMask_disjoint {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {m1 m2 : BitVec 64} :
    iprop(ownFragCore V DivW (fragSigMaskCore m1) ∗
      ownFragCore V DivW (fragSigMaskCore m2)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsm, _⟩ := hrel
  exact hsm

theorem ownFragCore_fragSigPending_disjoint {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) {p1 p2 : BitVec 64} :
    iprop(ownFragCore V DivW (fragSigPendingCore p1) ∗
      ownFragCore V DivW (fragSigPendingCore p2)) ⊢ False := by
  rw [← ownFragCore_op]
  apply ownFragCore_invalid
  intro s hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp, _⟩ := hrel
  exact hsp

theorem ownFragCore_fragFdOwn_agree {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {fd : BitVec 64} {dq1 dq2 : Iris.DFrac} {e1 e2 : FdEntry} :
    iprop(ownFragCore V DivW (fragFdOwnCore fd dq1 e1) ∗
      ownFragCore V DivW (fragFdOwnCore fd dq2 e2)) ⊢ ⌜e1 = e2⌝ := by
  rw [← ownFragCore_op]
  apply ownFragCore_pure_of_rel
  intro s hrel
  by_cases h0 : (fd == 0#64) = true
  · exfalso
    have hr1 : MachineRelPropCore V s (fragFdOwnCore fd dq1 e1) :=
      machineRelPropCore_mono V hrel ⟨_, rfl⟩
    have hfd0 : (fragFdOwnCore (Regs := Regs) fd dq1 e1).fds 0#64 = some (.discard, badAgreeFd) := by
      simp [fragFdOwnCore, h0]
    obtain ⟨hne, _⟩ := hr1.2.2.2.2.2.2.2.1.2 0#64 _ hfd0
    exact hne.1 rfl
  · have hfd1 : (fragFdOwnCore (Regs := Regs) fd dq1 e1).fds fd =
        some (dq1, Iris.toAgree (DiscreteVal.mk e1)) := by
      simp [fragFdOwnCore, h0]
    have hfd2 : (fragFdOwnCore (Regs := Regs) fd dq2 e2).fds fd =
        some (dq2, Iris.toAgree (DiscreteVal.mk e2)) := by
      simp [fragFdOwnCore, h0]
    have hfd12 : (fragFdOwnCore (Regs := Regs) fd dq1 e1 • fragFdOwnCore fd dq2 e2).fds fd =
        some (dq1 • dq2, Iris.toAgree (DiscreteVal.mk e1) • Iris.toAgree (DiscreteVal.mk e2)) := by
      change (fragFdOwnCore (Regs := Regs) fd dq1 e1).fds fd •
        (fragFdOwnCore (Regs := Regs) fd dq2 e2).fds fd = _
      rw [hfd1, hfd2]; rfl
    obtain ⟨_, _, entry, hag, _⟩ := hrel.2.2.2.2.2.2.2.1.2 fd _ hfd12
    have h1 : Iris.toAgree (DiscreteVal.mk e1) = Iris.toAgree (DiscreteVal.mk entry) :=
      agree_eq_of_op_eq_toAgree hag
    have h2 : Iris.toAgree (DiscreteVal.mk e2) = Iris.toAgree (DiscreteVal.mk entry) :=
      agree_eq_of_op_eq_toAgree (Iris.ORA.comm.trans hag)
    have heq1 : (⟨e1⟩ : DiscreteVal FdEntry) = ⟨entry⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h1)
    have heq2 : (⟨e2⟩ : DiscreteVal FdEntry) = ⟨entry⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h2)
    cases heq1; cases heq2; rfl

/-! ## 12. OS-Independent CPU & Linux Relation Decomposition (`CpuDataCellRel`, `CpuRelPropCore`) -/

/-- For Linux `Memory`, `Mem.metaReadable` is definitionally the negation of `Mem.isLazyFree`. -/
theorem mem_metaReadable_iff_not_isLazyFree (m : Memory) (a : BitVec 64) :
    m.metaReadable a = true ↔ m.isLazyFree a = false := by
  unfold Mem.metaReadable Mem.isLazyFree
  cases h : m.cells a with
  | none => simp
  | some p =>
    rcases p with ⟨pv, b⟩
    cases pv with
    | none => simp
    | some pv' =>
      rcases pv' with ⟨perm, vm⟩
      simp [VmMeta.readable]

/-- OS-independent per-byte tie between `DataCellUR` and `AsmCore.Mem V` at address `a`. -/
@[expose] def CpuDataCellRel {V : Type} [VmMeta V] (m : Mem V) (a : BitVec 64)
    (c : DataCellUR) : Prop :=
  match c with
  | .inl (.excl ⟨.uninit⟩) =>
    m.perm a = some Perm.rw ∧ m.metaReadable a = true
  | .inl (.excl ⟨.protNone⟩) =>
    m.perm a = some Perm.protNone ∧ m.metaReadable a = true
  | .inl (.excl ⟨.protNoneZero⟩) =>
    m.perm a = some Perm.protNone ∧ m.read8 a = 0#8 ∧ m.metaReadable a = true
  | .inl (.excl ⟨.lazyFree⟩) =>
    m.perm a = some Perm.rw
  | .inl .invalid =>
    False
  | .invalid =>
    False
  | .inr (dq, ag) =>
    ✓ dq ∧
    ∃ b : BitVec 8,
      ag = Iris.toAgree ⟨b⟩ ∧
      m.metaReadable a = true ∧
      m.read8 a = b ∧
      match dq with
      | .discard => (m.perm a).r = true
      | .own _ | .ownDiscard _ => m.perm a = some Perm.rw

theorem cpuDataCellRel_linux_iff (m : Memory) (a : BitVec 64) (c : DataCellUR) :
    CpuDataCellRel m a c ↔ DataCellRel m a c := by
  have hmr := mem_metaReadable_iff_not_isLazyFree m a
  rcases c with (⟨⟨_ | _ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
  all_goals try cases dq
  all_goals simp [CpuDataCellRel, DataCellRel, hmr]

private theorem cpuDataCellRel_valid {V : Type} [VmMeta V] {m : Mem V} {a : BitVec 64}
    {c : DataCellUR} (h : CpuDataCellRel m a c) : ✓ c := by
  rcases c with (_ | _) | ⟨dq, ag⟩ | _
  · trivial
  · exact h.elim
  · obtain ⟨hdq, b, rfl, _⟩ := h
    exact ⟨hdq, Iris.Agree.toAgree_valid⟩
  · exact h.elim

private theorem cpuDataCellRel_mono_left {V : Type} [VmMeta V] {m : Mem V} {a : BitVec 64}
    {c1 c2 : DataCellUR} (h : CpuDataCellRel m a (c1 • c2)) : CpuDataCellRel m a c1 := by
  rcases c1 with (⟨⟨_ | _ | _ | _⟩⟩ | _) | ⟨dq1, ag1⟩ | _ <;>
    rcases c2 with (⟨⟨_ | _ | _ | _⟩⟩ | _) | ⟨dq2, ag2⟩ | _
  all_goals try exact False.elim h
  obtain ⟨hdq, b, hag, hmr, hr8, hperm⟩ := h
  have hdq1 : ✓ dq1 := Iris.ORA.valid_op_left hdq
  have hag1 : ag1 = Iris.toAgree ⟨b⟩ := agree_eq_of_op_eq_toAgree hag
  refine ⟨hdq1, b, hag1, hmr, hr8, ?_⟩
  cases dq1 with
  | discard =>
    cases dq2 with
    | discard => exact hperm
    | own _ | ownDiscard _ =>
      change m.perm a = some Perm.rw at hperm
      rw [hperm]; rfl
  | own _ | ownDiscard _ =>
    cases dq2 <;> exact hperm

/-- Universal ISA- and OS-independent CPU authoritative-fragment relation (6 fields). -/
@[expose] def CpuRelPropCore {Regs V : Type} [VmMeta V]
    (regs : Regs) (tpidrEl0 : BitVec 64) (mem : Mem V) (exclFails : List Bool)
    (f : CpuFragFor Regs) (icacheRank : BitVec 64 → Nat := fun _ => 5) : Prop :=
  ExclOptRel (fun rb => regs = rb) f.regs ∧
  DfracAgreeOptRel tpidrEl0 f.tpidr ∧
  (∀ a cell, f.dataMem a = some cell → CpuDataCellRel mem a cell) ∧
  (∀ a ag, f.codeMem a = some ag →
    ∃ b : BitVec 8,
      ag = Iris.toAgree ⟨b⟩ ∧
      mem.perm a = some Perm.rx ∧
      mem.metaReadable a = true ∧
      mem.read8 a = b) ∧
  (∀ k, f.exclBound.bound = some k → exclFails.length ≤ k) ∧
  (∀ a ag, f.codeMem a = some ag → 5 ≤ icacheRank a) ∧
  (∀ a r, f.rxStage a = some r →
    ∃ b : BitVec 8,
      r.1 = Iris.toAgree ⟨b⟩ ∧
      mem.perm a = some Perm.rx ∧
      mem.metaReadable a = true ∧
      mem.read8 a = b ∧
      r.2.val ≤ icacheRank a)

/-- Linux-specific authoritative-fragment relation (15 OS fields), parameterized by `vaCfg`. -/
@[expose] def LinuxRelPropCore (vaCfg : VaSlotConfig) (m : Memory) (os : LinuxOsState)
    (f : LinuxUR) : Prop :=
  (∀ a ag, f.anonMem a = some ag →
    ag = Iris.toAgree ⟨true⟩ ∧
      ((m.perm a).mapped = true → m.isAnon a = true) ∧ os.isStackByte a = false) ∧
  ExclOptRel (fun p => os.brkStart = p.1 ∧ os.brk = p.2) f.brk ∧
  (f.physBudget.val ≤ os.physMemAvail) ∧
  FdsRel os.fs f ∧
  (f.fdCredit.val ≤ freeDynamicFds os.fs) ∧
  ExclOptRel (StdinViewRel os f.stdout) f.stdin ∧
  ExclOptRel (StdoutViewRel os f.stderr) f.stdout ∧
  ExclOptRel (StderrViewRel os) f.stderr ∧
  DfracAgreePredOptRel (FsViewRel os) f.fsEntries ∧
  VaSlotsRelCore vaCfg m f.vaSlots ∧
  ExclOptRel (fun acts => os.sigActions = acts) f.sigActions ∧
  ExclOptRel (fun sas => os.sigAltStack = sas) f.sigAltStack ∧
  ExclOptRel (fun mask => os.sigMask = mask) f.sigMask ∧
  ExclOptRel (fun pend => os.sigPending = pend) f.sigPending ∧
  (∀ ag, f.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk false)) ∧
  (∀ p : Nat, MappedPageOptRel m p (f.mappedPages p))

theorem machineRelPropCore_iff_cpu_linux {State Regs : Type} (V : LinuxCpuView State Regs)
    (s : State) (f : MachineFragCore Regs LinuxUR) :
    MachineRelPropCore V s f ↔
      CpuRelPropCore (V.stateRegs s) (V.stateTpidr s) (V.stateMem s) (V.stateExclFails s) f.cpu
        (V.stateIcacheRank s) ∧
      LinuxRelPropCore V.vaCfg (V.stateMem s) (V.stateOs s) f.os := by
  unfold MachineRelPropCore MachineRelPropOomCore CpuRelPropCore LinuxRelPropCore IcacheRelCore
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ⟨h21c, h21r⟩, h22⟩
    refine ⟨⟨h1, h2, ?_, ?_, h17, h21c, ?_⟩, ⟨h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h19, h20, h22⟩⟩
    · intro a cell hc
      exact (cpuDataCellRel_linux_iff (V.stateMem s) a cell).mpr (h3 a cell hc)
    · intro a ag hc
      obtain ⟨b, hag, hperm, hnlf, hr8⟩ := h4 a ag hc
      exact ⟨b, hag, hperm, (mem_metaReadable_iff_not_isLazyFree (V.stateMem s) a).mpr hnlf, hr8⟩
    · intro a r hr
      obtain ⟨b, hag, hperm, hnlf, hr8, hrank⟩ := h21r a r hr
      exact ⟨b, hag, hperm, (mem_metaReadable_iff_not_isLazyFree (V.stateMem s) a).mpr hnlf, hr8, hrank⟩
  · rintro ⟨⟨h1, h2, h3, h4, h17, h21c, h21r⟩, ⟨h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h19, h20, h22⟩⟩
    refine ⟨h1, h2, ?_, ?_, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ⟨h21c, ?_⟩, h22⟩
    · intro a cell hc
      exact (cpuDataCellRel_linux_iff (V.stateMem s) a cell).mp (h3 a cell hc)
    · intro a ag hc
      obtain ⟨b, hag, hperm, hmr, hr8⟩ := h4 a ag hc
      exact ⟨b, hag, hperm, (mem_metaReadable_iff_not_isLazyFree (V.stateMem s) a).mp hmr, hr8⟩
    · intro a r hr
      obtain ⟨b, hag, hperm, hmr, hr8, hrank⟩ := h21r a r hr
      exact ⟨b, hag, hperm, (mem_metaReadable_iff_not_isLazyFree (V.stateMem s) a).mp hmr, hr8, hrank⟩

theorem cpuRelPropCore_unit {Regs V : Type} [VmMeta V]
    (regs : Regs) (tpidrEl0 : BitVec 64) (mem : Mem V) (exclFails : List Bool)
    (icacheRank : BitVec 64 → Nat := fun _ => 5) :
    CpuRelPropCore regs tpidrEl0 mem exclFails ({} : CpuFragFor Regs) icacheRank :=
  ⟨trivial, trivial, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem cpuRelPropCore_valid {Regs V : Type} [VmMeta V]
    {regs : Regs} {tpidrEl0 : BitVec 64} {mem : Mem V} {exclFails : List Bool}
    {f : CpuFragFor Regs} {icacheRank : BitVec 64 → Nat}
    (h : CpuRelPropCore regs tpidrEl0 mem exclFails f icacheRank)
    (hmon : ✓ f.exclMon := by trivial)
    (hhw : ✓ f.hwMon := by first | assumption | trivial) : ✓ f := by
  rcases h with ⟨hregs, htpidr, hdata, hcode, hexcl, _, hrx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hhw⟩
  · cases hr : f.regs with
    | none => trivial
    | some e =>
      rw [hr] at hregs
      cases e with
      | excl _ => trivial
      | invalid => exact hregs.elim
  · cases ht : f.tpidr with
    | none => trivial
    | some p => rw [ht] at htpidr; exact ⟨htpidr.1, htpidr.2 ▸ Iris.Agree.toAgree_valid⟩
  · intro a
    cases hd : f.dataMem a with
    | none => trivial
    | some cell => exact cpuDataCellRel_valid (hdata a cell hd)
  · intro a
    cases hc : f.codeMem a with
    | none => trivial
    | some ag =>
      obtain ⟨b, rfl, _⟩ := hcode a ag hc
      exact Iris.Agree.toAgree_valid
  · trivial
  · exact hmon
  · intro a
    cases hr : f.rxStage a with
    | none => trivial
    | some r =>
      obtain ⟨b, hag, _⟩ := hrx a r hr
      exact ⟨by rw [hag]; exact Iris.Agree.toAgree_valid, trivial⟩

theorem cpuRelPropCore_mono_left {Regs V : Type} [VmMeta V]
    {regs : Regs} {tpidrEl0 : BitVec 64} {mem : Mem V} {exclFails : List Bool}
    {f1 f2 : CpuFragFor Regs} {icacheRank : BitVec 64 → Nat}
    (h : CpuRelPropCore regs tpidrEl0 mem exclFails (f1 • f2) icacheRank) :
    CpuRelPropCore regs tpidrEl0 mem exclFails f1 icacheRank := by
  rcases h with ⟨hregs, htpidr, hdata, hcode, hexcl, hicc, hrx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exclOptRel_mono_left hregs
  · exact dfracAgreeOptRel_mono_left htpidr
  · intro a cell hc1
    cases hc2 : f2.dataMem a with
    | none =>
      have hsum : (f1 • f2).dataMem a = some cell := by
        change f1.dataMem a • f2.dataMem a = some cell; rw [hc1, hc2]; rfl
      exact hdata a cell hsum
    | some cell2 =>
      have hsum : (f1 • f2).dataMem a = some (cell • cell2) := by
        change f1.dataMem a • f2.dataMem a = some (cell • cell2); rw [hc1, hc2]; rfl
      exact cpuDataCellRel_mono_left (hdata a (cell • cell2) hsum)
  · intro a ag1 hag1
    cases hag2 : f2.codeMem a with
    | none =>
      have hsum : (f1 • f2).codeMem a = some ag1 := by
        change f1.codeMem a • f2.codeMem a = some ag1; rw [hag1, hag2]; rfl
      exact hcode a ag1 hsum
    | some ag2 =>
      have hsum : (f1 • f2).codeMem a = some (ag1 • ag2) := by
        change f1.codeMem a • f2.codeMem a = some (ag1 • ag2); rw [hag1, hag2]; rfl
      obtain ⟨b, hbeq, hperm, hnl, hbyte⟩ := hcode a (ag1 • ag2) hsum
      exact ⟨b, agree_eq_of_op_eq_toAgree hbeq, hperm, hnl, hbyte⟩
  · intro k hk
    cases hb2 : f2.exclBound.bound with
    | none =>
      exact hexcl k (by
        change ExclBound.opOpt f1.exclBound.bound f2.exclBound.bound = some k
        simp [ExclBound.opOpt, hk, hb2])
    | some k2 =>
      have hmin := hexcl (Nat.min k k2) (by
        change ExclBound.opOpt f1.exclBound.bound f2.exclBound.bound = some (Nat.min k k2)
        simp [ExclBound.opOpt, hk, hb2])
      exact Nat.le_trans hmin (Nat.min_le_left k k2)
  · intro a ag1 hag1
    cases hag2 : f2.codeMem a with
    | none =>
      have hsum : (f1 • f2).codeMem a = some ag1 := by
        change f1.codeMem a • f2.codeMem a = some ag1; rw [hag1, hag2]; rfl
      exact hicc a ag1 hsum
    | some ag2 =>
      have hsum : (f1 • f2).codeMem a = some (ag1 • ag2) := by
        change f1.codeMem a • f2.codeMem a = some (ag1 • ag2); rw [hag1, hag2]; rfl
      exact hicc a (ag1 • ag2) hsum
  · intro a r1 hr1
    cases hr2 : f2.rxStage a with
    | none =>
      have hsum : (f1 • f2).rxStage a = some r1 := by
        change f1.rxStage a • f2.rxStage a = some r1; rw [hr1, hr2]; rfl
      exact hrx a r1 hsum
    | some r2 =>
      have hsum : (f1 • f2).rxStage a = some (r1 • r2) := by
        change f1.rxStage a • f2.rxStage a = some (r1 • r2); rw [hr1, hr2]; rfl
      obtain ⟨b, hbeq, hperm, hmr, hbyte, hrank⟩ := hrx a (r1 • r2) hsum
      exact ⟨b, agree_eq_of_op_eq_toAgree hbeq, hperm, hmr, hbyte,
        Nat.le_trans (Nat.le_max_left r1.2.val r2.2.val) hrank⟩

theorem cpuRelPropCore_mono {Regs V : Type} [VmMeta V]
    {regs : Regs} {tpidrEl0 : BitVec 64} {mem : Mem V} {exclFails : List Bool}
    {f1 f2 : CpuFragFor Regs} {icacheRank : BitVec 64 → Nat}
    (h : CpuRelPropCore regs tpidrEl0 mem exclFails f1 icacheRank) (hle : f2 ≼ f1) :
    CpuRelPropCore regs tpidrEl0 mem exclFails f2 icacheRank := by
  rcases hle with ⟨bf, hbf⟩
  rw [hbf] at h
  exact cpuRelPropCore_mono_left h

/-! ### OOM-Mode Stop-Trace & Strict-to-OOM Lifting Lemmas -/

private theorem authStopTraceEffOomMonCore_op_unit {State DivW : Type}
    (onOomStop : Bool → State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) (synced : Bool := false) :
    Iris.ORA.op (authStopTraceEffOomMonCore (State := State) onOomStop trackEff eff dit memCap oomDm synced)
      (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)) =
      authStopTraceEffOomMonCore (State := State) onOomStop trackEff eff dit memCap oomDm synced := by
  change Iris.ORA.op (authStopTraceEffOomMonCore onOomStop trackEff eff dit memCap oomDm synced) Iris.UORA.unit = _
  rw [Iris.ORA.comm, Iris.UORA.unit_left_id]

theorem stopTraceEffInterpOomMonCore_ownStopTraceMon_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat)
    (onStop : StopPredMonCore State)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomMonCore V DivW onOomStop trackEff eff dit memCap oomDm ∗
      ownStopTraceMonCore V DivW onStop) ⊢ False := by
  have hop :
      iprop(StopTraceEffInterpOomMonCore V DivW onOomStop trackEff eff dit memCap oomDm ∗
        ownStopTraceMonCore V DivW onStop) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop trackEff eff dit memCap oomDm)
            (fragStopTraceMonCore onStop))) := by
    unfold StopTraceEffInterpOomMonCore ownStopTraceMonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop trackEff eff dit memCap oomDm)
        (fragStopTraceMonCore onStop)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  have hdist := hrel.1 (Iris.toAgree ⟨Sum.inl onStop⟩) rfl
  have heq : DiscreteVal.mk (Sum.inl onStop : Sum (StopPredMonCore State) (Bool → State → Prop)) =
      DiscreteVal.mk (Sum.inr onOomStop) :=
    Iris.Agree.toAgree_injN hdist
  injection heq with h
  exact nomatch h

theorem stopTraceEffInterpOomCore_ownStopTrace_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat)
    (onStop : StopPredCore State)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomCore V DivW onOomStop trackEff eff dit memCap oomDm ∗
      ownStopTraceCore V DivW onStop) ⊢ False :=
  stopTraceEffInterpOomMonCore_ownStopTraceMon_false V DivW (fun _ => onOomStop) trackEff eff dit
    memCap (fun _ => onStop) oomDm

theorem stopTraceInterpOomMonCore_ownStopTraceMon_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (onStop : StopPredMonCore State)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownStopTraceMonCore V DivW onStop) ⊢ False :=
  stopTraceEffInterpOomMonCore_ownStopTraceMon_false V DivW onOomStop false [] false none onStop oomDm

theorem stopTraceInterpOomCore_ownStopTrace_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (onStop : StopPredCore State)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomCore V DivW onOomStop oomDm ∗ ownStopTraceCore V DivW onStop) ⊢ False :=
  stopTraceEffInterpOomCore_ownStopTrace_false V DivW onOomStop false [] false none onStop oomDm

theorem stopTraceInterpOomMonCore_ownStopAllowed_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (onStop : State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownStopAllowedCore V DivW onStop) ⊢ False :=
  stopTraceInterpOomMonCore_ownStopTraceMon_false V DivW onOomStop (fun _ _ s => onStop s) oomDm

theorem stopTraceInterpOomCore_ownStopAllowed_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (onStop : State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomCore V DivW onOomStop oomDm ∗ ownStopAllowedCore V DivW onStop) ⊢ False :=
  stopTraceInterpOomCore_ownStopTrace_false V DivW onOomStop (fun _ s => onStop s) oomDm

theorem stopTraceEffInterpMonCore_ownOomStopMon_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none)
    (onOomStop : Bool → State → Prop) :
    iprop(StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ∗
      ownOomStopMonCore V DivW onOomStop) ⊢ False := by
  have hop :
      iprop(StopTraceEffInterpMonCore V DivW onStop tr trackEff eff dit memCap horizon ∗
        ownOomStopMonCore V DivW onOomStop) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon)
            (fragOomStopMonCore onOomStop))) := by
    unfold StopTraceEffInterpMonCore ownOomStopMonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffMonCore onStop tr trackEff eff dit memCap horizon)
        (fragOomStopMonCore onOomStop)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  have hdist := hrel.1 (Iris.toAgree ⟨Sum.inr onOomStop⟩) rfl
  have heq : DiscreteVal.mk (Sum.inr onOomStop : Sum (StopPredMonCore State) (Bool → State → Prop)) =
      DiscreteVal.mk (Sum.inl onStop) :=
    Iris.Agree.toAgree_injN hdist
  injection heq with h
  exact nomatch h

theorem stopTraceEffInterpCore_ownOomStop_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State)
    (tr : List State) (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none)
    (onOomStop : State → Prop) :
    iprop(StopTraceEffInterpCore V DivW onStop tr trackEff eff dit memCap horizon ∗
      ownOomStopCore V DivW onOomStop) ⊢ False :=
  stopTraceEffInterpMonCore_ownOomStopMon_false V DivW (fun _ => onStop) tr trackEff eff dit
    memCap horizon (fun _ => onOomStop)

theorem stopTraceInterpHMonCore_ownOomStopMon_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredMonCore State)
    (horizon : Option Nat) (tr : List State) (onOomStop : Bool → State → Prop) :
    iprop(StopTraceInterpHMonCore V DivW onStop horizon tr ∗
      ownOomStopMonCore V DivW onOomStop) ⊢ False :=
  stopTraceEffInterpMonCore_ownOomStopMon_false V DivW onStop tr false [] false none horizon onOomStop

theorem stopTraceInterpHCore_ownOomStop_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onStop : StopPredCore State)
    (horizon : Option Nat) (tr : List State) (onOomStop : State → Prop) :
    iprop(StopTraceInterpHCore V DivW onStop horizon tr ∗ ownOomStopCore V DivW onOomStop) ⊢ False :=
  stopTraceInterpHMonCore_ownOomStopMon_false V DivW (fun _ => onStop) horizon tr (fun _ => onOomStop)

theorem stopTraceEffInterpOomMonCore_ownOomStopMon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop1 onOomStop2 : Bool → State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomMonCore V DivW onOomStop1 trackEff eff dit memCap oomDm ∗
      ownOomStopMonCore V DivW onOomStop2) ⊢
      ⌜onOomStop1 = onOomStop2⌝ := by
  have hop :
      iprop(StopTraceEffInterpOomMonCore V DivW onOomStop1 trackEff eff dit memCap oomDm ∗
        ownOomStopMonCore V DivW onOomStop2) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop1 trackEff eff dit memCap oomDm)
            (fragOomStopMonCore onOomStop2))) := by
    unfold StopTraceEffInterpOomMonCore ownOomStopMonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop1 trackEff eff dit memCap oomDm)
        (fragOomStopMonCore onOomStop2)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  have hdist := hrel.1 (Iris.toAgree ⟨Sum.inr onOomStop2⟩) rfl
  have heq : DiscreteVal.mk (Sum.inr onOomStop2 : Sum (StopPredMonCore State) (Bool → State → Prop)) =
      DiscreteVal.mk (Sum.inr onOomStop1) :=
    Iris.Agree.toAgree_injN hdist
  injection heq with h
  injection h with hs
  exact hs.symm

theorem stopTraceEffInterpOomCore_ownOomStop_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop1 onOomStop2 : State → Prop)
    (trackEff : Bool) (eff : List (Effect DivW)) (dit : Bool := false)
    (memCap : Option Nat := none)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomCore V DivW onOomStop1 trackEff eff dit memCap oomDm ∗
      ownOomStopCore V DivW onOomStop2) ⊢
      ⌜onOomStop1 = onOomStop2⌝ :=
  (stopTraceEffInterpOomMonCore_ownOomStopMon_agree V DivW (fun _ => onOomStop1)
    (fun _ => onOomStop2) trackEff eff dit memCap oomDm).trans
    (Iris.BI.pure_mono fun h => congrFun h false)

theorem stopTraceInterpOomMonCore_ownOomStopMon_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop1 onOomStop2 : Bool → State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomMonCore V DivW onOomStop1 oomDm ∗ ownOomStopMonCore V DivW onOomStop2) ⊢
      ⌜onOomStop1 = onOomStop2⌝ :=
  stopTraceEffInterpOomMonCore_ownOomStopMon_agree V DivW onOomStop1 onOomStop2 false [] false none oomDm

theorem stopTraceInterpOomCore_ownOomStop_agree {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop1 onOomStop2 : State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomCore V DivW onOomStop1 oomDm ∗ ownOomStopCore V DivW onOomStop2) ⊢
      ⌜onOomStop1 = onOomStop2⌝ :=
  stopTraceEffInterpOomCore_ownOomStop_agree V DivW onOomStop1 onOomStop2 false [] false none oomDm

theorem stopTraceInterpOomMonCore_ownHorizon_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop) (M : Nat)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownHorizonCore V DivW M) ⊢ False := by
  have hop :
      iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownHorizonCore V DivW M) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
            (fragHorizonCore M))) := by
    unfold StopTraceInterpOomMonCore StopTraceEffInterpOomMonCore ownHorizonCore authStopTraceOomMonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
        (fragHorizonCore M)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  obtain ⟨v, hsome, hdist⟩ := hrel.2.1 (Iris.toAgree ⟨Sum.inl M⟩) rfl
  change some (Sum.inr oomDm) = some v at hsome
  injection hsome with hv
  subst hv
  have heq : DiscreteVal.mk (Sum.inl M : Sum Nat (BitVec 64 → Option DataCellUR)) =
      DiscreteVal.mk (Sum.inr oomDm) := Iris.Agree.toAgree_injN hdist
  injection heq with h
  exact nomatch h

theorem stopTraceInterpOomCore_ownHorizon_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop) (M : Nat)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomCore V DivW onOomStop oomDm ∗ ownHorizonCore V DivW M) ⊢ False :=
  stopTraceInterpOomMonCore_ownHorizon_false V DivW (fun _ => onOomStop) M oomDm

theorem stopTraceInterpOomMonCore_ownTraceAt_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (idx : Nat) (st : State)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownTraceAtCore V DivW idx st) ⊢ False := by
  have hop :
      iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownTraceAtCore V DivW idx st) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
            (fragTraceAtCore idx st))) := by
    unfold StopTraceInterpOomMonCore StopTraceEffInterpOomMonCore ownTraceAtCore authStopTraceOomMonCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
        (fragTraceAtCore idx st)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  obtain ⟨_, _, hget⟩ := hrel.2.2.1 idx (Iris.toAgree ⟨st⟩) (by simp)
  exact nomatch hget

theorem stopTraceInterpOomCore_ownTraceAt_false {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (idx : Nat) (st : State)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceInterpOomCore V DivW onOomStop oomDm ∗ ownTraceAtCore V DivW idx st) ⊢ False :=
  stopTraceInterpOomMonCore_ownTraceAt_false V DivW (fun _ => onOomStop) idx st oomDm

theorem stopTraceEffInterpOomMonCore_step_update_general {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (eff delta : List (Effect DivW)) (oldDit newDit : Bool) (memCap : Option Nat)
    (fPre fPost : EffFragCore DivW) {synced : Bool}
    (hupd : ∀ bf : EffFragCore DivW,
      EffFragRelCore ⟨eff, oldDit, memCap, synced⟩ (fPre • bf) →
      EffFragRelCore ⟨eff ++ delta, newDit, memCap, synced⟩ (fPost • bf))
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true eff oldDit memCap oomDm synced ∗
        ownEffFragCore V DivW fPre) ⊢
      |==> iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true (eff ++ delta) newDit memCap oomDm synced ∗
        ownEffFragCore V DivW fPost) := by
  have hop_in :
      iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true eff oldDit memCap oomDm synced ∗
          ownEffFragCore V DivW fPre) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop true eff oldDit memCap oomDm synced)
            (fragEffCore fPre))) := by
    unfold StopTraceEffInterpOomMonCore ownEffFragCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  have hop_out :
      iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true (eff ++ delta) newDit memCap oomDm synced ∗
        ownEffFragCore V DivW fPost) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop true (eff ++ delta) newDit memCap oomDm synced)
            (fragEffCore fPost))) := by
    unfold StopTraceEffInterpOomMonCore ownEffFragCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hupd bf.2 hr.2.2.2⟩

theorem stopTraceEffInterpOomCore_step_update_general {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (eff delta : List (Effect DivW)) (oldDit newDit : Bool) (memCap : Option Nat)
    (fPre fPost : EffFragCore DivW) {synced : Bool}
    (hupd : ∀ bf : EffFragCore DivW,
      EffFragRelCore ⟨eff, oldDit, memCap, synced⟩ (fPre • bf) →
      EffFragRelCore ⟨eff ++ delta, newDit, memCap, synced⟩ (fPost • bf))
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomCore V DivW onOomStop true eff oldDit memCap oomDm synced ∗
        ownEffFragCore V DivW fPre) ⊢
      |==> iprop(StopTraceEffInterpOomCore V DivW onOomStop true (eff ++ delta) newDit memCap oomDm synced ∗
        ownEffFragCore V DivW fPost) :=
  stopTraceEffInterpOomMonCore_step_update_general V DivW (fun _ => onOomStop) eff delta oldDit
    newDit memCap fPre fPost hupd oomDm

theorem stopTraceEffInterpOomMonCore_ownEffFrag_extract {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (f : EffFragCore DivW)
    {φ : Prop} {synced : Bool}
    (h : EffFragRelCore ⟨eff, dit, memCap, synced⟩ f → φ)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true eff dit memCap oomDm synced ∗
      ownEffFragCore V DivW f) ⊢ ⌜φ⌝ := by
  have hop :
      iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true eff dit memCap oomDm synced ∗
          ownEffFragCore V DivW f) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop true eff dit memCap oomDm synced) (fragEffCore f))) := by
    unfold StopTraceEffInterpOomMonCore ownEffFragCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop]
  intro n x hx
  have hv0 : ✓{0} stopTraceWorldCore V DivW
      (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop true eff dit memCap oomDm synced) (fragEffCore f)) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  have hrel :=
    (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hv0.2.1
  exact h hrel.2.2.2

theorem stopTraceEffInterpOomCore_ownEffFrag_extract {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat) (f : EffFragCore DivW)
    {φ : Prop} {synced : Bool}
    (h : EffFragRelCore ⟨eff, dit, memCap, synced⟩ f → φ)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    iprop(StopTraceEffInterpOomCore V DivW onOomStop true eff dit memCap oomDm synced ∗
      ownEffFragCore V DivW f) ⊢ ⌜φ⌝ :=
  stopTraceEffInterpOomMonCore_ownEffFrag_extract V DivW (fun _ => onOomStop) eff dit memCap f h oomDm

theorem stopTraceInterpOomMonCore_alloc_effErased {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onOomStop : Bool → State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    StopTraceInterpOomMonCore V DivW onOomStop oomDm ⊢
      |==> iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownEffErasedCore V DivW) := by
  have hop_in :
      StopTraceInterpOomMonCore V DivW onOomStop oomDm =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
            (◯V (Iris.UORA.unit : StopTraceFragURCore State DivW)))) := by
    unfold StopTraceInterpOomMonCore StopTraceEffInterpOomMonCore authStopTraceOomMonCore
    exact congrArg (fun x => UPred.ownM (stopTraceWorldCore V DivW x))
      (authStopTraceEffOomMonCore_op_unit onOomStop false [] false none oomDm).symm
  have hop_out :
      iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownEffErasedCore V DivW) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
            fragEffErasedCore)) := by
    unfold StopTraceInterpOomMonCore StopTraceEffInterpOomMonCore authStopTraceOomMonCore ownEffErasedCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_out, hop_in]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have hbf : bf.2.isErasedOnly := by
    have hunit := hr.2.2.2
    change (Iris.UORA.unit • bf.2).isErasedOnly at hunit
    rw [Iris.UORA.unit_left_id] at hunit
    exact hunit
  exact EffFragCore.isErasedOnly_op ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, rfl, rfl, rfl⟩ hbf

theorem stopTraceInterpOomCore_alloc_effErased {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (onOomStop : State → Prop)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) :
    StopTraceInterpOomCore V DivW onOomStop oomDm ⊢
      |==> iprop(StopTraceInterpOomCore V DivW onOomStop oomDm ∗ ownEffErasedCore V DivW) :=
  stopTraceInterpOomMonCore_alloc_effErased V DivW (fun _ => onOomStop) oomDm

theorem stopTraceEffInterpOomMonCore_to_untracked_of_erased {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : Bool → State → Prop)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) (synced : Bool := false) :
    iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true eff dit memCap oomDm synced ∗
        ownEffErasedCore V DivW) ⊢
      |==> iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownEffErasedCore V DivW) := by
  have hop_in :
      iprop(StopTraceEffInterpOomMonCore V DivW onOomStop true eff dit memCap oomDm synced ∗
          ownEffErasedCore V DivW) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceEffOomMonCore onOomStop true eff dit memCap oomDm synced)
            fragEffErasedCore)) := by
    unfold StopTraceEffInterpOomMonCore ownEffErasedCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  have hop_out :
      iprop(StopTraceInterpOomMonCore V DivW onOomStop oomDm ∗ ownEffErasedCore V DivW) =
        UPred.ownM (stopTraceWorldCore V DivW
          (Iris.ORA.op (authStopTraceOomMonCore (State := State) (DivW := DivW) onOomStop oomDm)
            fragEffErasedCore)) := by
    unfold StopTraceInterpOomMonCore StopTraceEffInterpOomMonCore authStopTraceOomMonCore ownEffErasedCore
    rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
  rw [hop_in, hop_out]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ Iris.Update.id (Iris.Update.prod _ ?_ Iris.Update.id)
  refine Iris.View.auth_one_op_frag_update (R := StopTraceViewRelCore State DivW) fun _ bf hr => ?_
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1 rfl⟩

theorem stopTraceEffInterpOomCore_to_untracked_of_erased {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (onOomStop : State → Prop)
    (eff : List (Effect DivW)) (dit : Bool) (memCap : Option Nat)
    (oomDm : BitVec 64 → Option DataCellUR := fun _ => none) (synced : Bool := false) :
    iprop(StopTraceEffInterpOomCore V DivW onOomStop true eff dit memCap oomDm synced ∗
        ownEffErasedCore V DivW) ⊢
      |==> iprop(StopTraceInterpOomCore V DivW onOomStop oomDm ∗ ownEffErasedCore V DivW) :=
  stopTraceEffInterpOomMonCore_to_untracked_of_erased V DivW (fun _ => onOomStop) eff dit memCap oomDm synced

/-! ### OOM-Neutral `UPred` Stripping & Automatic Strict-to-OOM Step Lifting -/

/-- Strip the authoritative component and `physBudget`, `vaSlots`, and `oomMode` from the fragment
    of a `MachineURCore` element. -/
@[expose] def stripOomMachineURCore {State Regs : Type} {V : LinuxCpuView State Regs}
    (m : MachineURCore V) : MachineURCore V :=
  ⟨none, m.frag.stripOom⟩

/-- Strip `physBudget`, `vaSlots`, and `oomMode` from a `WorldURCore` element (leaving stop-trace
    and ghost components untouched). -/
@[expose] def stripOomWorldCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w : WorldURCore V DivW) : WorldURCore V DivW :=
  (stripOomMachineURCore w.1, w.2)

theorem stripOom_op_core {Regs : Type} (a b : MachineFragCore Regs LinuxUR) :
    (a • b).stripOom = a.stripOom • b.stripOom :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by change ({} : VaAccount) = Iris.ORA.op ({} : VaAccount) {}; exact (Iris.UORA.unit_left_id).symm)
    rfl rfl rfl rfl rfl rfl

theorem stripOom_of_neutral {Regs : Type} (b : MachineFragCore Regs LinuxUR) [h : FragOomNeutral b] :
    b.stripOom = b :=
  MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl h.physBudget_eq.symm rfl rfl rfl rfl rfl rfl
    h.vaSlots_eq.symm rfl rfl rfl rfl rfl h.oomMode_eq.symm

theorem stripOomMachineURCore_op {State Regs : Type} {V : LinuxCpuView State Regs}
    (m1 m2 : MachineURCore V) :
    stripOomMachineURCore (m1 • m2) = stripOomMachineURCore m1 • stripOomMachineURCore m2 := by
  change (⟨none, (m1.frag • m2.frag).stripOom⟩ : MachineURCore V) =
    ⟨none, m1.frag.stripOom • m2.frag.stripOom⟩
  rw [stripOom_op_core]

theorem stripOomWorldCore_op {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (w1 w2 : WorldURCore V DivW) :
    stripOomWorldCore V DivW (w1 • w2) = stripOomWorldCore V DivW w1 • stripOomWorldCore V DivW w2 :=
  Prod.ext (stripOomMachineURCore_op w1.1 w2.1) rfl

theorem stripOomMachineURCore_validN {State Regs : Type} {V : LinuxCpuView State Regs}
    {n : Nat} {m : MachineURCore V} (hv : ✓{n} m) :
    ✓{n} (stripOomMachineURCore m) := by
  rcases m with ⟨auth, frag⟩
  cases auth with
  | none =>
    rcases hv with ⟨⟨s, allowOom, mon⟩, hrel⟩
    exact ⟨DiscreteVal.mk (s, false, mon), hrel.1, hrel.2.1, hrel.2.2.1,
      machineRelPropOomCore_stripOom V hrel.2.2.2.1, hrel.2.2.2.2⟩
  | some p =>
    rcases p with ⟨dq, ag⟩
    rcases hv with ⟨_, ⟨⟨s, allowOom, mon⟩, _, hrel⟩⟩
    exact ⟨DiscreteVal.mk (s, false, mon), hrel.1, hrel.2.1, hrel.2.2.1,
      machineRelPropOomCore_stripOom V hrel.2.2.2.1, hrel.2.2.2.2⟩

theorem stripOomWorldCore_validN {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {n : Nat} {w : WorldURCore V DivW} (hv : ✓{n} w) :
    ✓{n} (stripOomWorldCore V DivW w) :=
  ⟨stripOomMachineURCore_validN hv.1, hv.2⟩

/-- Predicates that do not depend on `physBudget`, `vaSlots`, `oomMode`, or `authState`. -/
class NoOomUPredCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P : Iris.UPred (WorldURCore V DivW)) : Prop where
  strip : ∀ (n : Nat) (w : WorldURCore V DivW) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨stripOomWorldCore V DivW w, stripOomWorldCore_validN V DivW hv⟩

instance instNoOomUPredCore_ownFrag {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (b : MachineFragCore Regs LinuxUR) [FragOomNeutral b] :
    NoOomUPredCore V DivW (ownFragCore V DivW b) where
  strip n w hv h := by
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN h
    have hweq : w = machineFragWorldCore V DivW b • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
    refine Iris.IncOrd.incN_ordN ⟨stripOomWorldCore V DivW z, Iris.OFE.Dist.of_eq ?_⟩
    change stripOomWorldCore V DivW w = machineFragWorldCore V DivW b • stripOomWorldCore V DivW z
    rw [hweq, stripOomWorldCore_op]
    congr 1
    refine Prod.ext ?_ rfl
    change (⟨none, b.stripOom⟩ : MachineURCore V) = ⟨none, b⟩
    rw [stripOom_of_neutral]

instance instNoOomUPredCore_ownEffFrag {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (f : EffFragCore DivW) : NoOomUPredCore V DivW (ownEffFragCore V DivW f) where
  strip n w hv h := by
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN h
    have hweq : w = stopTraceWorldCore V DivW (fragEffCore f) • z :=
      Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
    refine Iris.IncOrd.incN_ordN ⟨stripOomWorldCore V DivW z, Iris.OFE.Dist.of_eq ?_⟩
    change stripOomWorldCore V DivW w = stopTraceWorldCore V DivW (fragEffCore f) • stripOomWorldCore V DivW z
    rw [hweq, stripOomWorldCore_op]
    rfl

instance instNoOomUPredCore_pure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (φ : Prop) : NoOomUPredCore V DivW (iprop(⌜φ⌝) : Iris.UPred (WorldURCore V DivW)) where
  strip _ _ _ h := h

instance instNoOomUPredCore_true {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    NoOomUPredCore V DivW (iprop(True) : Iris.UPred (WorldURCore V DivW)) where
  strip _ _ _ _ := trivial

instance instNoOomUPredCore_false {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    NoOomUPredCore V DivW (iprop(False) : Iris.UPred (WorldURCore V DivW)) where
  strip _ _ _ h := h

instance instNoOomUPredCore_sep {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoOomUPredCore V DivW P] [hQ : NoOomUPredCore V DivW Q] :
    NoOomUPredCore V DivW iprop(P ∗ Q) where
  strip n w hv h := by
    rcases h with ⟨x1, x2, hord, hx1, hx2⟩
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
    have hweq : w = (x1 • x2) • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
    have hv12 : ✓{n} (x1 • x2) := Iris.ORA.validN_op_left (hweq ▸ hv)
    have hv1 : ✓{n} x1 := Iris.ORA.validN_op_left hv12
    have hv2 : ✓{n} x2 := Iris.ORA.validN_op_left (Iris.ORA.comm (x := x1) ▸ hv12)
    refine ⟨stripOomWorldCore V DivW x1, stripOomWorldCore V DivW x2,
      Iris.IncOrd.incN_ordN ⟨stripOomWorldCore V DivW z, Iris.OFE.Dist.of_eq ?_⟩,
      hP.strip n x1 hv1 hx1, hQ.strip n x2 hv2 hx2⟩
    change stripOomWorldCore V DivW w = (stripOomWorldCore V DivW x1 • stripOomWorldCore V DivW x2) • stripOomWorldCore V DivW z
    rw [hweq, stripOomWorldCore_op, stripOomWorldCore_op]

instance instNoOomUPredCore_or {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoOomUPredCore V DivW P] [hQ : NoOomUPredCore V DivW Q] :
    NoOomUPredCore V DivW iprop(P ∨ Q) where
  strip n w hv h := h.elim (fun h1 => Or.inl (hP.strip n w hv h1)) (fun h2 => Or.inr (hQ.strip n w hv h2))

instance instNoOomUPredCore_and {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoOomUPredCore V DivW P] [hQ : NoOomUPredCore V DivW Q] :
    NoOomUPredCore V DivW iprop(P ∧ Q) where
  strip n w hv h := ⟨hP.strip n w hv h.1, hQ.strip n w hv h.2⟩

instance instNoOomUPredCore_exists {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {α : Type _} (Φ : α → Iris.UPred (WorldURCore V DivW))
    [hΦ : ∀ a, NoOomUPredCore V DivW (Φ a)] :
    NoOomUPredCore V DivW (Iris.BI.BIBase.exists Φ) where
  strip n w hv h := by
    rcases h with ⟨Q, ⟨a, rfl⟩, ha⟩
    exact ⟨Φ a, ⟨a, rfl⟩, (hΦ a).strip n w hv ha⟩

instance instNoOomUPredCore_ite {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (c : Prop) [Decidable c] (P Q : Iris.UPred (WorldURCore V DivW))
    [hP : NoOomUPredCore V DivW P] [hQ : NoOomUPredCore V DivW Q] :
    NoOomUPredCore V DivW (if c then P else Q) where
  strip n w hv h := by
    by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢
    · exact hP.strip n w hv h
    · exact hQ.strip n w hv h

private theorem machineURCore_auth_op_none {State Regs : Type} {V : LinuxCpuView State Regs}
    {allowOom mon : Bool} {s : State} {m : MachineURCore V}
    (hv : ✓{0} (Iris.ORA.op (authStateOomMonCore V allowOom mon s) m)) : m.auth = none := by
  rcases m with ⟨ma, mf⟩
  cases ma with
  | none => rfl
  | some p =>
    dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
      authStateOomMonCore, Iris.optionOp] at hv
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p.1 hv.1)

private abbrev machineAuthWorldOomMonCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (allowOom mon : Bool) (s : State) : WorldURCore V DivW :=
  (authStateOomMonCore V allowOom mon s, Iris.UORA.unit)

/-- Lift a strict pure extraction `StateInterpMonCore mon s ∗ P ⊢ |==> ⌜φ⌝` to OOM mode
    `StateInterpOomMonCore true mon s ∗ P ⊢ |==> ⌜φ⌝` whenever `P` is OOM-neutral. -/
theorem stateInterpOomMonCore_pure_of_strict {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {mon : Bool} {s : State} {P : Iris.UPred (WorldURCore V DivW)} {φ : Prop}
    [hP : NoOomUPredCore V DivW P]
    (hstrict : iprop(StateInterpMonCore V DivW mon s ∗ P) ⊢ |==> ⌜φ⌝) :
    iprop(StateInterpOomMonCore V DivW true mon s ∗ P) ⊢ |==> ⌜φ⌝ := by
  intro n x hx k yf hkn hvyf
  rcases hx with ⟨x1, x2, hord, hsi, hPx2⟩
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  have hxeq : x.val = (x1 • x2) • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hsi
  have hx1eq : x1 = machineAuthWorldOomMonCore V DivW true mon s • z1 :=
    Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le n))
  have hv12 : ✓{n} (x1 • x2) := Iris.ORA.validN_op_left (hxeq ▸ x.property)
  have hv2 : ✓{n} x2 := Iris.ORA.validN_op_left (Iris.ORA.comm (x := x1) ▸ hv12)
  have hm12 : ✓{0} (Iris.ORA.op (authStateOomMonCore V true mon s) (z1.1 • x2.1)) := by
    have h0 := Iris.ORA.validN_of_le (Nat.zero_le n) hv12.1
    rw [hx1eq] at h0
    change ✓{0} ((authStateOomMonCore V true mon s • z1.1) • x2.1) at h0
    rwa [← Iris.ORA.assoc] at h0
  have hz1_x2_none := machineURCore_auth_op_none hm12
  have hrel12 : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
      SigStateInvCore (V.stateOs s) ∧
      V.stateInv s ∧
      MachineRelPropOomCore V true s (z1.1.frag • x2.1.frag) ∧
      ExclMonOptRel mon (z1.1.frag • x2.1.frag).exclMon ∧
      HwMonRel V s (z1.1.frag • x2.1.frag).hwMon := by
    rcases hm_eq : (z1.1 • x2.1) with ⟨a, f⟩
    rw [hm_eq] at hz1_x2_none hm12
    dsimp only at hz1_x2_none; subst hz1_x2_none
    have hf : f = z1.1.frag • x2.1.frag := (congrArg Iris.View.frag hm_eq).symm
    subst hf
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm12
  let x1_s : WorldURCore V DivW := machineAuthWorldOomMonCore V DivW false mon s
  let x2_s : WorldURCore V DivW := stripOomWorldCore V DivW x2
  have hv_x12s : ✓{n} (x1_s • x2_s) := by
    refine ⟨?_, ?_⟩
    · change ✓{n} (Iris.ORA.op (authStateMonCore V mon s) (◯V x2.1.frag.stripOom))
      refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := n)).mpr
        ⟨hrel12.1, hrel12.2.1, hrel12.2.2.1, ?_, ?_, ?_⟩
      · exact machineRelPropOomCore_stripOom V
          (machineRelPropOomCore_mono V hrel12.2.2.2.1 ⟨z1.1.frag, Iris.ORA.comm⟩)
      · have h1 : ExclMonOptRel mon (z1.1.frag.exclMon • x2.1.frag.exclMon) := hrel12.2.2.2.2.1
        rw [Iris.ORA.comm] at h1
        exact exclMonOptRel_mono_left h1
      · have h1 : HwMonRel V s (z1.1.frag.hwMon • x2.1.frag.hwMon) := hrel12.2.2.2.2.2
        rw [Iris.ORA.comm] at h1
        exact hwMonRel_mono_left V h1
    · change ✓{n} (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR) x2.2)
      rw [Iris.UORA.unit_left_id]; exact hv2.2
  have hcomb : iprop(StateInterpMonCore V DivW mon s ∗ P) n ⟨x1_s • x2_s, hv_x12s⟩ :=
    ⟨x1_s, x2_s, .rfl, Iris.ORA.ordN_refl _, hP.strip n x2 hv2 hPx2⟩
  have hbupd := hstrict n ⟨x1_s • x2_s, hv_x12s⟩ hcomb
  have hv_unit : ✓{0} ((x1_s • x2_s) • (Iris.UORA.unit : WorldURCore V DivW)) := by
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
    exact Iris.ORA.validN_of_le (Nat.zero_le n) hv_x12s
  rcases hbupd 0 Iris.UORA.unit (Nat.zero_le n) hv_unit with ⟨_, _, hφ⟩
  exact ⟨x.val, hvyf, hφ⟩

theorem stateInterpOomCore_pure_of_strict {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {s : State} {P : Iris.UPred (WorldURCore V DivW)} {φ : Prop}
    [hP : NoOomUPredCore V DivW P]
    (hstrict : iprop(StateInterpCore V DivW s ∗ P) ⊢ |==> ⌜φ⌝) :
    iprop(StateInterpOomCore V DivW true s ∗ P) ⊢ |==> ⌜φ⌝ :=
  stateInterpOomMonCore_pure_of_strict V DivW (mon := false) hstrict

/-- Lift any strict state transition `StateInterpMonCore mon s ∗ P ⊢ |==> (StateInterpMonCore mon' s' ∗ Q)`
    to OOM mode `StateInterpOomMonCore true mon s ∗ P ⊢ |==> (StateInterpOomMonCore true mon' s' ∗ Q)`
    whenever `P` and `Q` are OOM-neutral. -/
theorem stateInterpOomMonCore_step_of_strict {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {mon mon' : Bool} {s s' : State} {P Q : Iris.UPred (WorldURCore V DivW)}
    [hP : NoOomUPredCore V DivW P] [hQ : NoOomUPredCore V DivW Q]
    (hstrict : iprop(StateInterpMonCore V DivW mon s ∗ P) ⊢
      |==> iprop(StateInterpMonCore V DivW mon' s' ∗ Q)) :
    iprop(StateInterpOomMonCore V DivW true mon s ∗ P) ⊢
      |==> iprop(StateInterpOomMonCore V DivW true mon' s' ∗ Q) := by
  intro n x hx k yf hkn hvyf
  rcases hx with ⟨x1, x2, hord, hsi, hPx2⟩
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  have hxeq : x.val = (x1 • x2) • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hsi
  have hx1eq : x1 = machineAuthWorldOomMonCore V DivW true mon s • z1 :=
    Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le n))
  have hv12 : ✓{n} (x1 • x2) := Iris.ORA.validN_op_left (hxeq ▸ x.property)
  have hv2 : ✓{n} x2 := Iris.ORA.validN_op_left (Iris.ORA.comm (x := x1) ▸ hv12)
  let x1_s : WorldURCore V DivW := machineAuthWorldOomMonCore V DivW false mon s
  let x2_s : WorldURCore V DivW := stripOomWorldCore V DivW x2
  let yRest : WorldURCore V DivW := z1 • (z • yf)
  have hxy_eq : x.val • yf = machineAuthWorldOomMonCore V DivW true mon s • (x2 • yRest) := by
    haveI : Std.Associative (α := WorldURCore V DivW) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
    haveI : Std.Commutative (α := WorldURCore V DivW) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
    rw [hxeq, hx1eq]; dsimp only [yRest]; ac_rfl
  have hvy_oom := hxy_eq ▸ hvyf
  have h_x2y_none : (x2.1 • yRest.1).auth = none :=
    machineURCore_auth_op_none (Iris.ORA.validN_of_le (Nat.zero_le k) hvy_oom.1)
  have h_x2y_eq : (x2.1 • yRest.1) = ◯V (x2.1.frag • yRest.1.frag) := by
    rcases h : (x2.1 • yRest.1) with ⟨a, f⟩
    rw [h] at h_x2y_none; dsimp only at h_x2y_none; subst h_x2y_none
    have hf : f = x2.1.frag • yRest.1.frag := (congrArg Iris.View.frag h).symm
    subst hf; rfl
  have hrel_s_all : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s) ∧
      SigStateInvCore (V.stateOs s) ∧
      V.stateInv s ∧
      MachineRelPropOomCore V true s (x2.1.frag • yRest.1.frag) ∧
      ExclMonOptRel mon (x2.1.frag • yRest.1.frag).exclMon ∧
      HwMonRel V s (x2.1.frag • yRest.1.frag).hwMon := by
    have hm := Iris.ORA.validN_of_le (Nat.zero_le k) hvy_oom.1
    change ✓{0} (Iris.ORA.op (authStateOomMonCore V true mon s) (x2.1 • yRest.1)) at hm
    rw [h_x2y_eq] at hm
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm
  have hstrict_in_valid : ∀ (fExtra : MachineFragCore Regs LinuxUR),
      MachineRelPropCore V s ((x2.1.frag.stripOom • yRest.1.frag.stripOom) • fExtra) →
      fExtra.exclMon = none →
      fExtra.hwMon = {} →
      ✓{k} ((x1_s • x2_s) • (stripOomWorldCore V DivW yRest • machineFragWorldCore V DivW fExtra)) := by
    intro fExtra hrel_ex hfEx_mon hfEx_hw
    refine ⟨?_, ?_⟩
    · have hm_eq : ((x1_s • x2_s) • (stripOomWorldCore V DivW yRest • machineFragWorldCore V DivW fExtra)).1 =
          Iris.ORA.op (authStateMonCore V mon s) (◯V ((x2.1.frag.stripOom • yRest.1.frag.stripOom) • fExtra)) := by
        change (⟨some (.own 1, Iris.toAgree (DiscreteVal.mk (s, false, mon))),
          Iris.ORA.op (Iris.ORA.op Iris.UORA.unit x2.1.frag.stripOom)
            (Iris.ORA.op yRest.1.frag.stripOom fExtra)⟩ : MachineURCore V) =
          ⟨some (.own 1, Iris.toAgree (DiscreteVal.mk (s, false, mon))),
            Iris.ORA.op Iris.UORA.unit (Iris.ORA.op (Iris.ORA.op x2.1.frag.stripOom yRest.1.frag.stripOom) fExtra)⟩
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.ORA.assoc]
      rw [hm_eq]
      refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := k)).mpr
        ⟨hrel_s_all.1, hrel_s_all.2.1, hrel_s_all.2.2.1, hrel_ex, ?_, ?_⟩
      · change ExclMonOptRel mon ((x2.1.frag.exclMon • yRest.1.frag.exclMon) • fExtra.exclMon)
        rw [hfEx_mon]
        change ExclMonOptRel mon ((x2.1.frag • yRest.1.frag).exclMon • none)
        rw [Iris.ORA.comm]
        exact hrel_s_all.2.2.2.2.1
      · change HwMonRel V s ((x2.1.frag.hwMon • yRest.1.frag.hwMon) • fExtra.hwMon)
        rw [hfEx_hw]
        change HwMonRel V s ((x2.1.frag • yRest.1.frag).hwMon • Iris.UORA.unit)
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_s_all.2.2.2.2.2
    · have h2_eq : ((x1_s • x2_s) • (stripOomWorldCore V DivW yRest • machineFragWorldCore V DivW fExtra)).2 =
          (machineAuthWorldOomMonCore V DivW true mon s • (x2 • yRest)).2 := by
        change Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR) x2.2)
            (Iris.ORA.op yRest.2 (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR)) =
          Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR) (Iris.ORA.op x2.2 yRest.2)
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.ORA.comm (x := yRest.2), Iris.UORA.unit_left_id]
      rw [h2_eq]
      exact hvy_oom.2
  have hv_x12s : ✓{n} (x1_s • x2_s) := by
    have hv_k := hstrict_in_valid Iris.UORA.unit (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id, ← stripOom_op_core]
      exact machineRelPropOomCore_stripOom V hrel_s_all.2.2.2.1) rfl rfl
    have hv0 : ✓{0} (x1_s • x2_s) := Iris.ORA.validN_of_le (Nat.zero_le k) (Iris.ORA.validN_op_left hv_k)
    refine ⟨?_, ?_⟩
    · have hm0 := hv0.1
      change ✓{0} (Iris.ORA.op (authStateMonCore V mon s) (◯V x2.1.frag.stripOom)) at hm0
      have hrel0 := (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm0
      exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := n)).mpr hrel0
    · change ✓{n} (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR) x2.2)
      rw [Iris.UORA.unit_left_id]; exact hv2.2
  have hcomb_s : iprop(StateInterpMonCore V DivW mon s ∗ P) n ⟨x1_s • x2_s, hv_x12s⟩ :=
    ⟨x1_s, x2_s, .rfl, Iris.ORA.ordN_refl _, hP.strip n x2 hv2 hPx2⟩
  have hbupd := hstrict n ⟨x1_s • x2_s, hv_x12s⟩ hcomb_s
  -- Run 1: main step with empty extra frame
  have hv_main : ✓{k} ((x1_s • x2_s) • stripOomWorldCore V DivW yRest) := by
    have h := hstrict_in_valid Iris.UORA.unit (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id, ← stripOom_op_core]
      exact machineRelPropOomCore_stripOom V hrel_s_all.2.2.2.1) rfl rfl
    have heq : stripOomWorldCore V DivW yRest • machineFragWorldCore V DivW Iris.UORA.unit =
        stripOomWorldCore V DivW yRest := by
      change Iris.ORA.op (stripOomWorldCore V DivW yRest) (Iris.UORA.unit : WorldURCore V DivW) = _
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
    rwa [heq] at h
  rcases hbupd k (stripOomWorldCore V DivW yRest) hkn hv_main with ⟨wOut, hvwOut, hOut⟩
  rcases hOut with ⟨wSi', wQ, hordOut, hsi', hQwQ⟩
  obtain ⟨zOut, hzOut⟩ := Iris.OrdIncN.ordN_incN hordOut
  have hwOut_eq : wOut = (wSi' • wQ) • zOut := Iris.OFE.Discrete.discrete_0 (hzOut.le (Nat.zero_le k))
  obtain ⟨zSi', hzSi'⟩ := Iris.OrdIncN.ordN_incN hsi'
  have hwSi'_eq : wSi' = machineAuthWorldOomMonCore V DivW false mon' s' • zSi' :=
    Iris.OFE.Discrete.discrete_0 (hzSi'.le (Nat.zero_le k))
  have hvwOut_only : ✓{k} wOut := Iris.ORA.validN_op_left hvwOut
  have hv_wSiQ : ✓{k} (wSi' • wQ) := Iris.ORA.validN_op_left (hwOut_eq ▸ hvwOut_only)
  have hv_wQ : ✓{k} wQ := Iris.ORA.validN_op_left (Iris.ORA.comm (x := wSi') ▸ hv_wSiQ)
  have hrel_s'_main : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s') ∧
      SigStateInvCore (V.stateOs s') ∧
      V.stateInv s' ∧
      MachineRelPropCore V s' (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom) ∧
      ExclMonOptRel mon' (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom).exclMon ∧
      HwMonRel V s' (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom).hwMon := by
    have hm := Iris.ORA.validN_of_le (Nat.zero_le k) hvwOut.1
    rw [hwOut_eq, hwSi'_eq] at hm
    have hperm_m : (((((machineAuthWorldOomMonCore V DivW false mon' s' • zSi') • wQ) • zOut) • stripOomWorldCore V DivW yRest)).1 =
        Iris.ORA.op (authStateMonCore V mon' s') (((zSi'.1 • wQ.1) • zOut.1) • (stripOomWorldCore V DivW yRest).1) := by
      change ((((authStateMonCore V mon' s' • zSi'.1) • wQ.1) • zOut.1) • (stripOomWorldCore V DivW yRest).1) = _
      rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc]
      congr 1
      rw [Iris.ORA.assoc, Iris.ORA.assoc]
    rw [hperm_m] at hm
    have hnone := machineURCore_auth_op_none hm
    rcases hr : (((zSi'.1 • wQ.1) • zOut.1) • (stripOomWorldCore V DivW yRest).1) with ⟨a, f⟩
    rw [hr] at hnone hm; dsimp only at hnone; subst hnone
    have hf : f = (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom) :=
      (congrArg Iris.View.frag hr).symm
    subst hf
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm
  -- Run 2: prove `hperm` via single-byte `fragBrkUnmappedCore` frames
  have hperm : ∀ a : BitVec 64, (V.stateMem s).perm a = none → (V.stateMem s').perm a = none := by
    intro a ha
    by_cases hlim : a.toNat < V.vaCfg.vaLimit
    · let fBrk : MachineFragCore Regs LinuxUR := fragBrkUnmappedCore a.toNat (a.toNat + 1)
      have hrel_a : MachineRelPropCore V s
          ((x2.1.frag.stripOom • yRest.1.frag.stripOom) • fBrk) := by
        have hbase : MachineRelPropCore V s (x2.1.frag.stripOom • yRest.1.frag.stripOom) := by
          rw [← stripOom_op_core]; exact machineRelPropOomCore_stripOom V hrel_s_all.2.2.2.1
        have heq_f : ((x2.1.frag.stripOom • yRest.1.frag.stripOom) • fBrk) =
            { (x2.1.frag.stripOom • yRest.1.frag.stripOom) with
              os := { (x2.1.frag.stripOom • yRest.1.frag.stripOom).os with
                vaSlots := (LinuxMemFrag.fragBrkUnmapped a.toNat (a.toNat + 1)).os.vaSlots } } := by
          apply MachineFragCore.ext
          · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · funext b; exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · funext b; exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · apply LinuxUR.ext
            · funext b; exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · rfl
            · funext b; exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · change NatAdd.mk ((x2.1.frag.stripOom • yRest.1.frag.stripOom).fdCredit.val + 0) = _; simp
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · change Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : VaAccount) (Iris.UORA.unit : VaAccount))
                (LinuxMemFrag.fragBrkUnmapped a.toNat (a.toNat + 1)).os.vaSlots = _
              rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
            · rfl
            · funext b; exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · funext b; exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
          · exact Iris.ORA.comm.trans Iris.UORA.unit_left_id
        rw [heq_f, machineRelPropCore_iff_linux]
        rw [machineRelPropCore_iff_linux] at hbase
        rcases hbase with ⟨h1, h2, h3, hic, hd, hc, han, hbrk, hph, hfds, hfdc, hsi_, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom⟩
        refine ⟨h1, h2, h3, hic, hd, hc, han, hbrk, hph, hfds, hfdc, hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, hoom⟩
        refine ⟨fun g => ?_, by omega, by omega, fun b hlo hhi => ?_⟩
        · change VaPool.Empty (({} : VaAccount).pool g)
          rw [VaAccount.pool_unit]; exact VaPool.empty_unit
        · have hb : b = a := BitVec.eq_of_toNat_eq (by omega)
          rwa [hb]
      have hv_a := hstrict_in_valid fBrk hrel_a rfl rfl
      rcases hbupd k (stripOomWorldCore V DivW yRest • machineFragWorldCore V DivW fBrk)
          hkn hv_a with ⟨wOutA, hvwOutA, hOutA⟩
      rcases hOutA with ⟨wSiA, wQA, hordA, hsiA, _⟩
      obtain ⟨zA, hzA⟩ := Iris.OrdIncN.ordN_incN hordA
      have hwOutA_eq : wOutA = (wSiA • wQA) • zA := Iris.OFE.Discrete.discrete_0 (hzA.le (Nat.zero_le k))
      obtain ⟨zSiA, hzSiA⟩ := Iris.OrdIncN.ordN_incN hsiA
      have hwSiA_eq : wSiA = machineAuthWorldOomMonCore V DivW false mon' s' • zSiA :=
        Iris.OFE.Discrete.discrete_0 (hzSiA.le (Nat.zero_le k))
      have hmA := Iris.ORA.validN_of_le (Nat.zero_le k) hvwOutA.1
      rw [hwOutA_eq, hwSiA_eq] at hmA
      let mRestA : MachineURCore V :=
        Iris.ORA.op zSiA.1 (Iris.ORA.op wQA.1 (Iris.ORA.op zA.1
          (Iris.ORA.op (stripOomWorldCore V DivW yRest).1 (machineFragWorldCore V DivW fBrk).1)))
      have hperm_A : (((((machineAuthWorldOomMonCore V DivW false mon' s' • zSiA) • wQA) • zA) •
          (stripOomWorldCore V DivW yRest • machineFragWorldCore V DivW fBrk))).1 =
          Iris.ORA.op (authStateMonCore V mon' s') mRestA := by
        haveI : Std.Associative (α := MachineURCore V) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
        dsimp only [mRestA]
        change ((((authStateMonCore V mon' s' • zSiA.1) • wQA.1) • zA.1) •
          ((stripOomWorldCore V DivW yRest).1 • (machineFragWorldCore V DivW fBrk).1)) = _
        ac_rfl
      rw [hperm_A] at hmA
      have hnoneA := machineURCore_auth_op_none hmA
      rcases hrA : mRestA with ⟨aA, fA⟩
      rw [hrA] at hnoneA hmA; dsimp only at hnoneA; subst hnoneA
      have hfA : fA = Iris.ORA.op zSiA.1.frag (Iris.ORA.op wQA.1.frag (Iris.ORA.op zA.1.frag
          (Iris.ORA.op yRest.1.frag.stripOom fBrk))) :=
        (congrArg Iris.View.frag hrA).symm
      subst hfA
      have hrelA := ((Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hmA).2.2.2.1
      have hrelA_brk : MachineRelPropCore V s' fBrk := by
        haveI : Std.Associative (α := MachineFragCore Regs LinuxUR) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
        haveI : Std.Commutative (α := MachineFragCore Regs LinuxUR) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
        exact machineRelPropCore_mono V hrelA
          ⟨Iris.ORA.op zSiA.1.frag (Iris.ORA.op wQA.1.frag (Iris.ORA.op zA.1.frag yRest.1.frag.stripOom)), by ac_rfl⟩
      have hva_brk := (machineRelPropCore_iff_linux V s' _).mp hrelA_brk |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hva_brk.2.2.2 a (Nat.le_refl _) (Nat.lt_succ_self _)
    · cases hp : (V.stateMem s').perm a with
      | none => rfl
      | some p => exact False.elim (hlim (hrel_s'_main.1 a (by rw [hp]; rfl)))
  -- Construct OOM output world `yOut`
  let wQ_s : WorldURCore V DivW := stripOomWorldCore V DivW wQ
  let yOut : WorldURCore V DivW :=
    machineAuthWorldOomMonCore V DivW true mon' s' • (wQ_s • stripOomWorldCore V DivW (zSi' • zOut))
  have hyf_none : yf.1.auth = none := by
    have hm := Iris.ORA.validN_of_le (Nat.zero_le k) hvy_oom.1
    change ✓{0} (Iris.ORA.op (authStateOomMonCore V true mon s) (x2.1 • (z1.1 • (z.1 • yf.1)))) at hm
    have hperm : Iris.ORA.op (authStateOomMonCore V true mon s) (x2.1 • (z1.1 • (z.1 • yf.1))) =
        Iris.ORA.op (Iris.ORA.op (authStateOomMonCore V true mon s) yf.1) (x2.1 • (z1.1 • z.1)) := by
      haveI : Std.Associative (α := MachineURCore V) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
      haveI : Std.Commutative (α := MachineURCore V) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
      ac_rfl
    rw [hperm] at hm
    exact machineURCore_auth_op_none (Iris.ORA.validN_op_left hm)
  refine ⟨yOut, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hm_eq : (yOut • yf).1 =
          Iris.ORA.op (authStateOomMonCore V true mon' s')
            (◯V ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag)) := by
        rcases yf with ⟨⟨ay, fy⟩, _⟩
        dsimp only at hyf_none; subst hyf_none
        change (⟨some (.own 1, Iris.toAgree (DiscreteVal.mk (s', true, mon'))),
          Iris.ORA.op (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op wQ.1.frag.stripOom (zSi'.1.frag • zOut.1.frag).stripOom)) fy⟩ : MachineURCore V) =
          ⟨some (.own 1, Iris.toAgree (DiscreteVal.mk (s', true, mon'))),
            Iris.ORA.op Iris.UORA.unit (Iris.ORA.op (Iris.ORA.op wQ.1.frag.stripOom (Iris.ORA.op zSi'.1.frag.stripOom zOut.1.frag.stripOom)) fy)⟩
        rw [stripOom_op_core, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
      rw [hm_eq]
      refine (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := k)).mpr
        ⟨hrel_s'_main.1, hrel_s'_main.2.1, hrel_s'_main.2.2.1, ?_, ?_, ?_⟩
      · have hrel_strict_sub : MachineRelPropCore V s'
            ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag.stripOom) := by
          have h1 : MachineRelPropCore V s'
              ((((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom).stripOom) :=
            machineRelPropOomCore_stripOom V (allowOom := false) hrel_s'_main.2.2.2.1
          have hsub : ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag.stripOom) ≼
              (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom).stripOom := by
            haveI : Std.Associative (α := MachineFragCore Regs LinuxUR) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
            haveI : Std.Commutative (α := MachineFragCore Regs LinuxUR) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
            refine ⟨z1.1.frag.stripOom • z.1.frag.stripOom, ?_⟩
            have hyr : yRest.1.frag.stripOom = (z1.1.frag.stripOom • z.1.frag.stripOom) • yf.1.frag.stripOom := by
              change (z1.1.frag • (z.1.frag • yf.1.frag)).stripOom = _
              rw [stripOom_op_core, stripOom_op_core]; ac_rfl
            have hst_id : yRest.1.frag.stripOom.stripOom = yRest.1.frag.stripOom :=
              MachineFragCore.extLinux rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rw [stripOom_op_core, stripOom_op_core, stripOom_op_core, hst_id, hyr]
            ac_rfl
          exact machineRelPropCore_mono V h1 hsub
        rw [machineRelPropOomCore_iff_linux]
        rw [machineRelPropCore_iff_linux] at hrel_strict_sub
        rcases hrel_strict_sub with ⟨hr, htp, hex, hic, hlin⟩
        rcases hlin with ⟨hd, hc, han, hbrk, _, hfds, hfdc, hsi_, hso, hse, hfs, _, hsa, hsas, hsm, hsp, _, hmp⟩
        have hrel_yf : MachineRelPropOomCore V true s yf.1.frag := by
          haveI : Std.Associative (α := MachineFragCore Regs LinuxUR) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
          haveI : Std.Commutative (α := MachineFragCore Regs LinuxUR) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
          exact machineRelPropOomCore_mono V hrel_s_all.2.2.2.1 ⟨x2.1.frag • (z1.1.frag • z.1.frag), by
            change x2.1.frag • (z1.1.frag • (z.1.frag • yf.1.frag)) = _
            ac_rfl⟩
        have hva_yf_s : VaSlotsRelOomCore V.vaCfg (V.stateMem s) yf.1.frag.vaSlots :=
          (machineRelPropOomCore_iff_linux V true s yf.1.frag).mp hrel_yf |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hoom_yf : ∀ ag, yf.1.frag.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true) :=
          (machineRelPropOomCore_iff_linux V true s yf.1.frag).mp hrel_yf |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        refine ⟨hr, htp, hex, hic, hd, hc, han, hbrk, trivial, hfds, hfdc, hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, ?_, hmp⟩
        · have hva_eq : ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).vaSlots =
              yf.1.frag.vaSlots := by
            change Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : VaAccount)
              (Iris.ORA.op (Iris.UORA.unit : VaAccount) (Iris.UORA.unit : VaAccount))) yf.1.frag.vaSlots = _
            rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
          change VaSlotsRelOomCore V.vaCfg (V.stateMem s')
            ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).vaSlots
          rw [hva_eq]
          exact vaSlotsRelOomCore_mono_perm hva_yf_s hperm
        · intro ag hag
          have hoom_eq : ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).oomMode =
              yf.1.frag.oomMode := by
            change Iris.ORA.op (Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (Iris.ORA.op none none)) yf.1.frag.oomMode = _
            rfl
          change ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).oomMode = some ag at hag
          rw [hoom_eq] at hag
          exact hoom_yf ag hag
      · have hmon_sub : ExclMonOptRel mon'
            (((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).exclMon) := by
          have h1 := hrel_s'_main.2.2.2.2.1
          haveI : Std.Associative (α := Option (Iris.Excl (DiscreteVal (Option Bool)))) Iris.ORA.op :=
            ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
          haveI : Std.Commutative (α := Option (Iris.Excl (DiscreteVal (Option Bool)))) Iris.ORA.op :=
            ⟨fun _ _ => Iris.ORA.comm⟩
          have heq : (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom).exclMon =
              ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).exclMon •
                (z1.1.frag.exclMon • z.1.frag.exclMon) := by
            change (((zSi'.1.frag.exclMon • wQ.1.frag.exclMon) • zOut.1.frag.exclMon) •
              (z1.1.frag.exclMon • (z.1.frag.exclMon • yf.1.frag.exclMon))) =
              ((wQ.1.frag.exclMon • (zSi'.1.frag.exclMon • zOut.1.frag.exclMon)) • yf.1.frag.exclMon) •
                (z1.1.frag.exclMon • z.1.frag.exclMon)
            ac_rfl
          rw [heq] at h1
          exact exclMonOptRel_mono_left h1
        exact hmon_sub
      · have hhw_sub : HwMonRel V s'
            (((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).hwMon) := by
          have h1 := hrel_s'_main.2.2.2.2.2
          haveI : Std.Associative (α := HwMonFrag) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
          haveI : Std.Commutative (α := HwMonFrag) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
          have heq : (((zSi'.1.frag • wQ.1.frag) • zOut.1.frag) • yRest.1.frag.stripOom).hwMon =
              ((wQ.1.frag.stripOom • (zSi'.1.frag.stripOom • zOut.1.frag.stripOom)) • yf.1.frag).hwMon •
                (z1.1.frag.hwMon • z.1.frag.hwMon) := by
            change (((zSi'.1.frag.hwMon • wQ.1.frag.hwMon) • zOut.1.frag.hwMon) •
              (z1.1.frag.hwMon • (z.1.frag.hwMon • yf.1.frag.hwMon))) =
              ((wQ.1.frag.hwMon • (zSi'.1.frag.hwMon • zOut.1.frag.hwMon)) • yf.1.frag.hwMon) •
                (z1.1.frag.hwMon • z.1.frag.hwMon)
            ac_rfl
          rw [heq] at h1
          exact hwMonRel_mono_left V h1
        exact hhw_sub
    · have h2_out := hvwOut.2
      rw [hwOut_eq, hwSi'_eq] at h2_out
      have h2_perm : (((((machineAuthWorldOomMonCore V DivW false mon' s' • zSi') • wQ) • zOut) • stripOomWorldCore V DivW yRest)).2 =
          (yOut • yf).2 • (z1.2 • z.2) := by
        haveI : Std.Associative (α := StopTraceURCore State DivW × GhostUR) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
        haveI : Std.Commutative (α := StopTraceURCore State DivW × GhostUR) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
        change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR) zSi'.2) wQ.2) zOut.2)
            (Iris.ORA.op z1.2 (Iris.ORA.op z.2 yf.2)) =
          Iris.ORA.op (Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR) (Iris.ORA.op wQ.2 (Iris.ORA.op zSi'.2 zOut.2))) yf.2)
            (Iris.ORA.op z1.2 z.2)
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id]
        ac_rfl
      rw [h2_perm] at h2_out
      exact Iris.ORA.validN_op_left h2_out
  · refine ⟨machineAuthWorldOomMonCore V DivW true mon' s', wQ_s,
      Iris.IncOrd.incN_ordN ⟨stripOomWorldCore V DivW (zSi' • zOut), Iris.OFE.Dist.of_eq ?_⟩,
      Iris.ORA.ordN_refl _, hQ.strip k wQ hv_wQ hQwQ⟩
    dsimp only [yOut]
    rw [Iris.ORA.assoc]

theorem stateInterpOomCore_step_of_strict {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {s s' : State} {P Q : Iris.UPred (WorldURCore V DivW)}
    [hP : NoOomUPredCore V DivW P] [hQ : NoOomUPredCore V DivW Q]
    (hstrict : iprop(StateInterpCore V DivW s ∗ P) ⊢ |==> iprop(StateInterpCore V DivW s' ∗ Q)) :
    iprop(StateInterpOomCore V DivW true s ∗ P) ⊢ |==> iprop(StateInterpOomCore V DivW true s' ∗ Q) :=
  stateInterpOomMonCore_step_of_strict V DivW (mon := false) (mon' := false) hstrict

end AtomSep
