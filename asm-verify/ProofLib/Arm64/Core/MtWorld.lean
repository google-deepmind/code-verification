/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.MtSemantics
public import ProofLib.Arm64.Core.World
public import ProofLib.Arm64.Core.MtCameras
public import Iris.Algebra.IProp
public import Iris.Algebra.Auth
public import Iris.Algebra.Lib.DFracAgree
public import Iris.Algebra.Lib.ExclAuth
public import Iris.Std.CoPset
public import Iris.BI.DerivedLaws
public import Iris.BI.DerivedLawsLater
public import Iris.BI.Updates
public import Iris.Instances.UPred.Instance

/-!
# Unified Higher-Order Iris Base Logic & Multi-Threaded Machine Camera (`ProofLib.Core.MtWorld`)

- **Layer / Role**: Internal engine algebra (`ProofLib:Proof`, imported privately into
  `ProofLib.Logic.Core` via `ProofLib.Core.MtModel`).
- **Design**:
  Unifies single-threaded and multi-threaded AArch64 separation logic inside an open
  higher-order step-indexed `Iris.IProp (MtGF Extra)` with **one** shared machine camera
  (`MtMachineUR`), **one** `LinuxMemFrag` (`ptsTo`, `ptsToUninit`, `codeAt`, `brk`, `fds`,
  `vaSlots`, `physMem`, `sig*`), **one** `StopTraceUR`, **one** `GhostUR`, and Phase-2
  unified Iris cameras:
  - Slot 0: `AuthRF (GenMapOF (AgreeRF (LaterOF IdOF)))` — impredicative higher-order invariants.
  - Slot 1: `constOF CoPsetDisj` — disjoint `CoPset` mask tokens (`ownE E`).
  - Slot 2: `constOF MtMachineUR` — authoritative `MtState` paired with per-thread `ThreadCpuFrag`
    (`regs`, `tpidr`, `exclBound`, `sig*`, `dit`, `exclMon`) and shared `LinuxMemFrag`.
  - Slot 3: `constOF StopTraceUR` — legacy stop-predicate, state-trace, and effect-trace camera.
  - Slot 4: `constOF GhostUR` — dynamic ghost heap.
  - Slot 5: `constOF ExecModeUR` — persistent `.total` / `.conc` execution-mode agreement.
  - Slot 6: `constOF (Iris.Excl (DiscreteVal Nat))` — one-shot exclusive ghost tokens.
  - Slot 7: `constOF (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat))` — auth/frag `Nat` ghost vars.
  - Slot 8: `constOF LaterCreditUR` — authoritative later credits (`ownLcAuth`, `ownLcFrag`).
  - Slot 9: `constOF SpawnUR` — view-coupled single-thread / multi-threaded spawn token.
  - Slot 10: `constOF TraceChannelsUR` — orthogonal discardable 4-channel effect trace camera.
  - Slot 11: `constOF SpecStateUR` — authoritative specification state for relational refinement.
  - Slot 12: `SavedPropOF` — impredicative saved propositions (`savedProp γ P`).
  - Slot 13: `constOF ExclMonUR` — monotone-invalidation LL/SC exclusive-monitor reservation camera.
  - Slots `n + 14`: open user-extensible `Extra n` cameras via `InConstG Extra A`.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep.MtIris

open Arm64 Arm64.Process AtomSep Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 1. Disjoint `CoPset` Mask Camera (`CoPsetDisj`) -/

/-- Decidable disjointness test on `CoPset` (`E1 ∩ E2 = ∅`). -/
def coPsetDisjBool (E1 E2 : CoPset) : Bool :=
  (E1 ∩ E2) == (∅ : CoPset)

/-- Set difference `E1 \ E2` on `CoPset`. -/
abbrev coPsetDiff (E1 E2 : CoPset) : CoPset :=
  CoPset.diff E1 E2

theorem coPset_mem_diff {E1 E2 : CoPset} {p : Pos} :
    p ∈ coPsetDiff E1 E2 ↔ p ∈ E1 ∧ p ∉ E2 := by
  unfold coPsetDiff CoPset.diff
  rw [CoPset.in_inter, CoPset.in_complement]

theorem coPsetDisjBool_iff {E1 E2 : CoPset} :
    coPsetDisjBool E1 E2 = true ↔ ∀ p : Pos, ¬ (p ∈ E1 ∧ p ∈ E2) := by
  unfold coPsetDisjBool
  rw [beq_iff_eq]
  constructor
  · intro heq p ⟨h1, h2⟩
    have hm : p ∈ E1 ∩ E2 := CoPset.in_inter.mpr ⟨h1, h2⟩
    rw [heq] at hm
    exact CoPset.mem_empty hm
  · intro hdisj
    apply CoPset.ext
    intro p
    constructor
    · intro hm; exact False.elim (hdisj p (CoPset.in_inter.mp hm))
    · intro hm; exact False.elim (CoPset.mem_empty hm)

theorem coPset_union_diff_cancel {E1 E2 : CoPset} (hsub : E2 ⊆ E1) :
    E2 ∪ coPsetDiff E1 E2 = E1 := by
  apply CoPset.ext
  intro p
  rw [CoPset.in_union, coPset_mem_diff]
  constructor
  · rintro (h2 | ⟨h1, _⟩)
    · exact hsub p h2
    · exact h1
  · intro h1
    by_cases h2 : p ∈ E2
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩

theorem coPset_disj_diff {E1 E2 : CoPset} :
    coPsetDisjBool E2 (coPsetDiff E1 E2) = true := by
  rw [coPsetDisjBool_iff]
  intro p ⟨h2, hdiff⟩
  exact (coPset_mem_diff.mp hdiff).2 h2

theorem coPset_union_empty_l (E : CoPset) : (∅ : CoPset) ∪ E = E := by
  apply CoPset.ext; intro p
  rw [CoPset.in_union]
  exact ⟨fun h => h.elim (fun h0 => False.elim (CoPset.mem_empty h0)) id, Or.inr⟩

theorem coPset_union_comm (E1 E2 : CoPset) : E1 ∪ E2 = E2 ∪ E1 := by
  apply CoPset.ext; intro p
  simp only [CoPset.in_union]; exact Or.comm

theorem coPset_union_assoc (E1 E2 E3 : CoPset) : (E1 ∪ E2) ∪ E3 = E1 ∪ (E2 ∪ E3) := by
  apply CoPset.ext; intro p
  simp only [CoPset.in_union]; exact or_assoc

/-- Disjoint-union camera over `CoPset` for Iris invariant masks (`ownE E`). -/
inductive CoPsetDisj where
  | set (E : CoPset)
  | invalid

namespace CoPsetDisj

instance : Inhabited CoPsetDisj := ⟨.set ∅⟩
instance : COFE CoPsetDisj := COFE.ofDiscrete CoPsetDisj
instance : Discrete CoPsetDisj := ⟨fun h => h⟩
instance (x : CoPsetDisj) : DiscreteE x := ⟨fun h => h⟩

def opVal : CoPsetDisj → CoPsetDisj → CoPsetDisj
  | .set E1, .set E2 => if coPsetDisjBool E1 E2 then .set (E1 ∪ E2) else .invalid
  | _, _ => .invalid

def ValidProp : CoPsetDisj → Prop
  | .set _ => True
  | .invalid => False

theorem opVal_comm (a b : CoPsetDisj) : opVal a b = opVal b a := by
  cases a with
  | invalid => cases b <;> rfl
  | set E1 =>
    cases b with
    | invalid => rfl
    | set E2 =>
      unfold opVal
      by_cases h : coPsetDisjBool E1 E2 = true
      · have h' : coPsetDisjBool E2 E1 = true := by
          rw [coPsetDisjBool_iff] at h ⊢
          intro p ⟨h2, h1⟩; exact h p ⟨h1, h2⟩
        simp only [h, h', ↓reduceIte, coPset_union_comm]
      · have h' : ¬ (coPsetDisjBool E2 E1 = true) := by
          intro h2; apply h
          rw [coPsetDisjBool_iff] at h2 ⊢
          intro p ⟨h1, h2p⟩; exact h2 p ⟨h2p, h1⟩
        simp only [Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr h']
        rfl

theorem opVal_assoc (a b c : CoPsetDisj) : opVal (opVal a b) c = opVal a (opVal b c) := by
  cases a with
  | invalid => rfl
  | set E1 =>
    cases b with
    | invalid => simp only [opVal]
    | set E2 =>
      cases c with
      | invalid =>
        simp only [opVal]
        by_cases h : coPsetDisjBool E1 E2 = true <;> simp [h]
      | set E3 =>
        simp only [opVal]
        by_cases h12 : coPsetDisjBool E1 E2 = true
        · by_cases h23 : coPsetDisjBool E2 E3 = true
          · by_cases h13 : coPsetDisjBool E1 E3 = true
            · have h12_3 : coPsetDisjBool (E1 ∪ E2) E3 = true := by
                rw [coPsetDisjBool_iff] at h12 h23 h13 ⊢
                intro p ⟨h12p, h3p⟩
                rcases CoPset.in_union.mp h12p with h1p | h2p
                · exact h13 p ⟨h1p, h3p⟩
                · exact h23 p ⟨h2p, h3p⟩
              have h1_23 : coPsetDisjBool E1 (E2 ∪ E3) = true := by
                rw [coPsetDisjBool_iff] at h12 h23 h13 ⊢
                intro p ⟨h1p, h23p⟩
                rcases CoPset.in_union.mp h23p with h2p | h3p
                · exact h12 p ⟨h1p, h2p⟩
                · exact h13 p ⟨h1p, h3p⟩
              simp only [h12, h23, h12_3, h1_23, ↓reduceIte, coPset_union_assoc]
            · have h12_3 : coPsetDisjBool (E1 ∪ E2) E3 = false := by
                apply Bool.eq_false_iff.mpr; intro hc
                apply h13
                rw [coPsetDisjBool_iff] at hc ⊢
                intro p ⟨h1p, h3p⟩; exact hc p ⟨CoPset.in_union.mpr (Or.inl h1p), h3p⟩
              have h1_23 : coPsetDisjBool E1 (E2 ∪ E3) = false := by
                apply Bool.eq_false_iff.mpr; intro hc
                apply h13
                rw [coPsetDisjBool_iff] at hc ⊢
                intro p ⟨h1p, h3p⟩; exact hc p ⟨h1p, CoPset.in_union.mpr (Or.inr h3p)⟩
              simp only [h12, h23, h12_3, h1_23, ↓reduceIte, Bool.false_eq_true]
          · have h23f : coPsetDisjBool E2 E3 = false := Bool.eq_false_iff.mpr h23
            have h12_3 : coPsetDisjBool (E1 ∪ E2) E3 = false := by
              apply Bool.eq_false_iff.mpr; intro hc
              apply h23
              rw [coPsetDisjBool_iff] at hc ⊢
              intro p ⟨h2p, h3p⟩; exact hc p ⟨CoPset.in_union.mpr (Or.inr h2p), h3p⟩
            simp only [h12, h23f, h12_3, ↓reduceIte, Bool.false_eq_true]
        · have h12f : coPsetDisjBool E1 E2 = false := Bool.eq_false_iff.mpr h12
          by_cases h23 : coPsetDisjBool E2 E3 = true
          · have h1_23 : coPsetDisjBool E1 (E2 ∪ E3) = false := by
              apply Bool.eq_false_iff.mpr; intro hc
              apply h12
              rw [coPsetDisjBool_iff] at hc ⊢
              intro p ⟨h1p, h2p⟩; exact hc p ⟨h1p, CoPset.in_union.mpr (Or.inl h2p)⟩
            simp only [h12f, h23, h1_23, ↓reduceIte, Bool.false_eq_true]
          · have h23f : coPsetDisjBool E2 E3 = false := Bool.eq_false_iff.mpr h23
            simp only [h12f, h23f, Bool.false_eq_true, ↓reduceIte]

instance : CMRA CoPsetDisj :=
  CMRA.ofDiscreteTotal
    (fun _ => .set ∅) opVal ValidProp
    (fun a b c => (opVal_assoc a b c).symm)
    opVal_comm
    (fun a => by
      cases a with
      | invalid => rfl
      | set E =>
        have hdisj : coPsetDisjBool ∅ E = true := by
          rw [coPsetDisjBool_iff]; intro p ⟨h0, _⟩; exact CoPset.mem_empty h0
        simp only [opVal, hdisj, ↓reduceIte, coPset_union_empty_l])
    (fun _ => rfl)
    (fun a b hv => by
      cases a with
      | set _ => trivial
      | invalid => exact hv)
    (fun _ _ => ⟨.set ∅, by
      have hdisj : coPsetDisjBool ∅ ∅ = true := by
        rw [coPsetDisjBool_iff]; intro p ⟨h0, _⟩; exact CoPset.mem_empty h0
      simp only [opVal, hdisj, ↓reduceIte, coPset_union_empty_l]⟩)

instance : Iris.ORA.Discrete CoPsetDisj where
  discrete_valid h := h

instance : UCMRA CoPsetDisj := Iris.UORA.ofUCMRAData {
  unit := .set ∅
  unit_valid := trivial
  unit_left_id {a} := by
    cases a with
    | invalid => rfl
    | set E =>
      have hdisj : coPsetDisjBool ∅ E = true := by
        rw [coPsetDisjBool_iff]; intro p ⟨h0, _⟩; exact CoPset.mem_empty h0
      change opVal (.set ∅) (.set E) = .set E
      simp only [opVal, hdisj, ↓reduceIte, coPset_union_empty_l]
  pcore_unit := rfl
}

theorem op_set_of_disj {E1 E2 : CoPset} (h : coPsetDisjBool E1 E2 = true) :
    (CoPsetDisj.set E1 • CoPsetDisj.set E2) = CoPsetDisj.set (E1 ∪ E2) := by
  change opVal (.set E1) (.set E2) = .set (E1 ∪ E2)
  simp only [opVal, h, ↓reduceIte]

theorem valid_op_set_disj {E1 E2 : CoPset} (hv : ✓ (CoPsetDisj.set E1 • CoPsetDisj.set E2)) :
    coPsetDisjBool E1 E2 = true := by
  by_cases h : coPsetDisjBool E1 E2 = true
  · exact h
  · exfalso
    have hf : coPsetDisjBool E1 E2 = false := Bool.eq_false_iff.mpr h
    have heq : CoPsetDisj.set E1 • CoPsetDisj.set E2 = CoPsetDisj.invalid := by
      change opVal (.set E1) (.set E2) = .invalid
      simp only [opVal, hf, Bool.false_eq_true, ↓reduceIte]
    rw [heq] at hv
    exact hv

end CoPsetDisj

/-! ## 2. Execution-Mode Agreement Camera (`ExecMode`, `ExecModeUR`) -/

/-- Execution mode selected at whole-process adequacy:
    - `.total`: single-threaded total-correctness execution (`Arm64.Step` / `ElfRunsTo`).
    - `.conc`: multi-threaded concurrent Iris execution (`MtStep` / `ElfPartialRunsTo`).
    - `.totalMon mons`: auxiliary single-thread bridge mode overriding per-thread boolean
      exclusive-monitor activity bits via `mons` while preserving exact `s.exclMon`. -/
inductive ExecMode where
  | total
  | conc
  | totalMon (mons : List (Tid × Bool))
  deriving DecidableEq, Repr

/-- Persistent agreement camera pinning the active execution mode. -/
abbrev ExecModeUR := Option (Iris.Agree (DiscreteVal ExecMode))

/-! ## 3. Per-Thread CPU Fragment Camera (`ThreadCpuFrag`) & Unified `MtMachineUR` -/

/-- Project `MachineRegs` directly from a `ThreadState` (definitionally equal to
    `MachineRegs.ofState (ms.toThreadSingle ts)`). -/
def machineRegsOfThread (ts : ThreadState) : MachineRegs :=
  MachineRegs.ofState ((default : MtState).toThreadSingle ts)

theorem machineRegsOfThread_eq_toThreadSingle (ms : MtState) (ts : ThreadState) :
    machineRegsOfThread ts = MachineRegs.ofState (ms.toThreadSingle ts) := rfl

theorem machineRegsOfThread_clearExclMon (ts : ThreadState) :
    machineRegsOfThread ts.clearExclMon = machineRegsOfThread ts := rfl

theorem machineRegsOfThread_invalidateExclMonIfChanged (m1 m2 : Memory) (ts : ThreadState) :
    machineRegsOfThread (ts.invalidateExclMonIfChanged m1 m2) = machineRegsOfThread ts := rfl

/-- Per-thread CPU and per-thread signal fragment camera
    (registers, thread pointer, LL/SC failure bound, `sigAltStack`, `sigMask`, `sigPending`,
    `dit`, `exclMon`, `exclMonAddr`). -/
structure ThreadCpuFrag where
  regs        : Option (Iris.Excl (DiscreteVal MachineRegs)) := none
  tpidr       : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))) := none
  exclBound   : ExclBound := ⟨none⟩
  sigAltStack : Option (Iris.Excl (DiscreteVal SigAltStack)) := none
  sigMask     : Option (Iris.Excl (DiscreteVal (BitVec 64))) := none
  sigPending  : Option (Iris.Excl (DiscreteVal (BitVec 64))) := none
  dit             : Option (Iris.DFracAgree.DFracAgreeR (DiscreteVal Bool)) := none
  exclMon         : Option (Iris.Excl (DiscreteVal (Option Bool))) := none
  exclMonAddr     : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) := none
  concExclMonAddr : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) := none

namespace ThreadCpuFrag

@[ext]
theorem ext {a b : ThreadCpuFrag}
    (h1 : a.regs = b.regs) (h2 : a.tpidr = b.tpidr) (h3 : a.exclBound = b.exclBound)
    (h4 : a.sigAltStack = b.sigAltStack) (h5 : a.sigMask = b.sigMask)
    (h6 : a.sigPending = b.sigPending) (h7 : a.dit = b.dit) (h8 : a.exclMon = b.exclMon)
    (h9 : a.exclMonAddr = b.exclMonAddr := by rfl)
    (h10 : a.concExclMonAddr = b.concExclMonAddr := by rfl) : a = b := by
  cases a; cases b
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10; rfl

instance : Inhabited ThreadCpuFrag := ⟨{}⟩
instance : COFE ThreadCpuFrag := COFE.ofDiscrete ThreadCpuFrag
instance : Discrete ThreadCpuFrag := ⟨fun h => h⟩
instance (x : ThreadCpuFrag) : DiscreteE x := ⟨fun h => h⟩

def ValidProp (f : ThreadCpuFrag) : Prop :=
  ✓ f.regs ∧ ✓ f.tpidr ∧ ✓ f.exclBound ∧ ✓ f.sigAltStack ∧ ✓ f.sigMask ∧ ✓ f.sigPending ∧
  ✓ f.dit ∧ ✓ f.exclMon ∧ ✓ f.exclMonAddr ∧ ✓ f.concExclMonAddr

def coreVal (f : ThreadCpuFrag) : ThreadCpuFrag where
  regs := ORA.core f.regs
  tpidr := ORA.core f.tpidr
  exclBound := ORA.core f.exclBound
  sigAltStack := ORA.core f.sigAltStack
  sigMask := ORA.core f.sigMask
  sigPending := ORA.core f.sigPending
  dit := ORA.core f.dit
  exclMon := ORA.core f.exclMon
  exclMonAddr := ORA.core f.exclMonAddr
  concExclMonAddr := ORA.core f.concExclMonAddr

def opVal (a b : ThreadCpuFrag) : ThreadCpuFrag where
  regs := a.regs • b.regs
  tpidr := a.tpidr • b.tpidr
  exclBound := a.exclBound • b.exclBound
  sigAltStack := a.sigAltStack • b.sigAltStack
  sigMask := a.sigMask • b.sigMask
  sigPending := a.sigPending • b.sigPending
  dit := a.dit • b.dit
  exclMon := a.exclMon • b.exclMon
  exclMonAddr := a.exclMonAddr • b.exclMonAddr
  concExclMonAddr := a.concExclMonAddr • b.concExclMonAddr

theorem core_mono_total {α : Type} [UCMRA α] {x y : α} (h : x ≼ y) :
    ORA.core x ≼ ORA.core y := by
  have hx : ORA.pcore x = some (ORA.core x) := ORA.pcore_eq_core x
  obtain ⟨cy, hcy, hinc⟩ := ORA.pcore_mono' h hx
  rw [ORA.pcore_eq_core y] at hcy
  exact (Option.some.inj hcy) ▸ hinc

instance : CMRA ThreadCpuFrag :=
  CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (fun _ _ _ => ThreadCpuFrag.ext ORA.assoc ORA.assoc ORA.assoc ORA.assoc ORA.assoc ORA.assoc ORA.assoc ORA.assoc ORA.assoc ORA.assoc)
    (fun _ _ => ThreadCpuFrag.ext ORA.comm ORA.comm ORA.comm ORA.comm ORA.comm ORA.comm ORA.comm ORA.comm ORA.comm ORA.comm)
    (fun _ => ThreadCpuFrag.ext (ORA.core_op _) (ORA.core_op _) (ORA.core_op _)
      (ORA.core_op _) (ORA.core_op _) (ORA.core_op _) (ORA.core_op _) (ORA.core_op _) (ORA.core_op _) (ORA.core_op _))
    (fun a => ThreadCpuFrag.ext (ORA.core_idem a.regs) (ORA.core_idem a.tpidr) (ORA.core_idem a.exclBound)
      (ORA.core_idem a.sigAltStack) (ORA.core_idem a.sigMask) (ORA.core_idem a.sigPending)
      (ORA.core_idem a.dit) (ORA.core_idem a.exclMon) (ORA.core_idem a.exclMonAddr) (ORA.core_idem a.concExclMonAddr))
    (fun _ _ hv => ⟨ORA.valid_op_left hv.1, ORA.valid_op_left hv.2.1, ORA.valid_op_left hv.2.2.1,
      ORA.valid_op_left hv.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.2.1,
      ORA.valid_op_left hv.2.2.2.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.2.2.2.1,
      ORA.valid_op_left hv.2.2.2.2.2.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2⟩)
    (fun a b => by
      obtain ⟨c1, hc1⟩ := core_mono_total (x := a.regs) (y := (opVal a b).regs) ⟨b.regs, rfl⟩
      obtain ⟨c2, hc2⟩ := core_mono_total (x := a.tpidr) (y := (opVal a b).tpidr) ⟨b.tpidr, rfl⟩
      obtain ⟨c3, hc3⟩ := core_mono_total (x := a.exclBound) (y := (opVal a b).exclBound) ⟨b.exclBound, rfl⟩
      obtain ⟨c4, hc4⟩ := core_mono_total (x := a.sigAltStack) (y := (opVal a b).sigAltStack) ⟨b.sigAltStack, rfl⟩
      obtain ⟨c5, hc5⟩ := core_mono_total (x := a.sigMask) (y := (opVal a b).sigMask) ⟨b.sigMask, rfl⟩
      obtain ⟨c6, hc6⟩ := core_mono_total (x := a.sigPending) (y := (opVal a b).sigPending) ⟨b.sigPending, rfl⟩
      obtain ⟨c7, hc7⟩ := core_mono_total (x := a.dit) (y := (opVal a b).dit) ⟨b.dit, rfl⟩
      obtain ⟨c8, hc8⟩ := core_mono_total (x := a.exclMon) (y := (opVal a b).exclMon) ⟨b.exclMon, rfl⟩
      obtain ⟨c9, hc9⟩ := core_mono_total (x := a.exclMonAddr) (y := (opVal a b).exclMonAddr) ⟨b.exclMonAddr, rfl⟩
      obtain ⟨c10, hc10⟩ := core_mono_total (x := a.concExclMonAddr) (y := (opVal a b).concExclMonAddr) ⟨b.concExclMonAddr, rfl⟩
      exact ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, ThreadCpuFrag.ext hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10⟩)

instance : Iris.ORA.Discrete ThreadCpuFrag where
  discrete_valid h := h

instance : UCMRA ThreadCpuFrag := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid := ⟨UORA.unit_valid, UORA.unit_valid, UORA.unit_valid,
    UORA.unit_valid, UORA.unit_valid, UORA.unit_valid, UORA.unit_valid, UORA.unit_valid,
    UORA.unit_valid, UORA.unit_valid⟩
  unit_left_id {_} := ThreadCpuFrag.ext UORA.unit_left_id UORA.unit_left_id UORA.unit_left_id
    UORA.unit_left_id UORA.unit_left_id UORA.unit_left_id UORA.unit_left_id UORA.unit_left_id
    UORA.unit_left_id UORA.unit_left_id
  pcore_unit := congrArg some (ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
}

@[simp] theorem op_regs (a b : ThreadCpuFrag) : (a • b).regs = a.regs • b.regs := rfl
@[simp] theorem op_tpidr (a b : ThreadCpuFrag) : (a • b).tpidr = a.tpidr • b.tpidr := rfl
@[simp] theorem op_exclBound (a b : ThreadCpuFrag) : (a • b).exclBound = a.exclBound • b.exclBound := rfl
@[simp] theorem op_sigAltStack (a b : ThreadCpuFrag) : (a • b).sigAltStack = a.sigAltStack • b.sigAltStack := rfl
@[simp] theorem op_sigMask (a b : ThreadCpuFrag) : (a • b).sigMask = a.sigMask • b.sigMask := rfl
@[simp] theorem op_sigPending (a b : ThreadCpuFrag) : (a • b).sigPending = a.sigPending • b.sigPending := rfl
@[simp] theorem op_dit (a b : ThreadCpuFrag) : (a • b).dit = a.dit • b.dit := rfl
@[simp] theorem op_exclMon (a b : ThreadCpuFrag) : (a • b).exclMon = a.exclMon • b.exclMon := rfl
@[simp] theorem op_exclMonAddr (a b : ThreadCpuFrag) : (a • b).exclMonAddr = a.exclMonAddr • b.exclMonAddr := rfl
@[simp] theorem op_concExclMonAddr (a b : ThreadCpuFrag) :
    (a • b).concExclMonAddr = a.concExclMonAddr • b.concExclMonAddr := rfl
@[simp] theorem unit_eq : (UORA.unit : ThreadCpuFrag) = {} := rfl

/-- Per-thread `PSTATE.DIT` fragment with discardable fraction `dq` and value `d`. -/
def ditFrag (dq : Iris.DFrac) (d : Bool) : ThreadCpuFrag :=
  { dit := some (Iris.DFracAgree.mk dq ⟨d⟩) }

theorem ditFrag_op (dq1 dq2 : Iris.DFrac) (d : Bool) :
    ditFrag (dq1 • dq2) d = ditFrag dq1 d • ditFrag dq2 d :=
  ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl
    (congrArg some (Iris.DFracAgree.mk_op (d₁ := dq1) (d₂ := dq2) (a := DiscreteVal.mk d))) rfl rfl rfl

instance ditFrag_coreId (d : Bool) : CoreId (ditFrag .discard d) :=
  ⟨congrArg some (ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)⟩

theorem ditFrag_discard (dq : Iris.DFrac) (d : Bool) :
    ditFrag dq d ~~> ditFrag .discard d := by
  intro _ mz hv
  cases mz with
  | none =>
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨Iris.DFrac.valid_discard, Iris.Agree.toAgree_valid⟩, trivial, trivial, trivial⟩
  | some z =>
    refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, ?_,
      hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2⟩
    have hdit : ✓ (some (Iris.DFracAgree.mk dq (DiscreteVal.mk d)) • z.dit) := hv.2.2.2.2.2.2.1
    change ✓ (some (Iris.DFracAgree.mk .discard (DiscreteVal.mk d)) • z.dit)
    cases hzd : z.dit with
    | none =>
      exact ⟨Iris.DFrac.valid_discard, Iris.Agree.toAgree_valid⟩
    | some p =>
      rw [hzd] at hdit
      exact Iris.ORA.Discrete.discrete_valid
        (Iris.DFracAgree.persist (d := dq) (a := DiscreteVal.mk d) 0 (some p) hdit.validN)

end ThreadCpuFrag

/-- Predicate asserting that a `tpidr` fragment holds no `.own` / `.both` ownership (only `none`
    or persistent `.discard`). Enforced in `.conc` mode so `reaches_elim_tpidr_discarded` can
    mint `tpidrOwn .discarded ts.tpidrEl0` directly from `MtStateInterp` without conflicting with
    any concurrent frame. -/
def TpidrDiscardOnly (t : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))) : Prop :=
  match t with
  | none => True
  | some (df, _) => df = .discard

theorem tpidrDiscardOnly_none : TpidrDiscardOnly none := trivial

theorem tpidrDiscardOnly_discard (a : Iris.Agree (DiscreteVal (BitVec 64))) :
    TpidrDiscardOnly (some (.discard, a)) := rfl

theorem tpidrDiscardOnly_mono_left {a b : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : TpidrDiscardOnly (a • b)) : TpidrDiscardOnly a := by
  cases a with
  | none => trivial
  | some pa =>
    cases b with
    | none => exact h
    | some pb =>
      rcases pa with ⟨da, aa⟩
      rcases pb with ⟨db, ab⟩
      cases da <;> cases db <;> simp [TpidrDiscardOnly, ORA.op, Iris.DFrac.op] at h ⊢

theorem tpidrDiscardOnly_mono_right {a b : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : TpidrDiscardOnly (a • b)) : TpidrDiscardOnly b :=
  tpidrDiscardOnly_mono_left (ORA.comm (x := b) (y := a) ▸ h)

theorem tpidrDiscardOnly_op {a b : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (ha : TpidrDiscardOnly a) (hb : TpidrDiscardOnly b) : TpidrDiscardOnly (a • b) := by
  cases a with
  | none => simpa [ORA.op] using hb
  | some pa =>
    cases b with
    | none => simpa [ORA.op] using ha
    | some pb =>
      rcases pa with ⟨da, aa⟩
      rcases pb with ⟨db, ab⟩
      simp only [TpidrDiscardOnly] at ha hb
      subst ha; subst hb
      rfl

theorem not_tpidrDiscardOnly_own (q : Iris.Qp) (a : Iris.Agree (DiscreteVal (BitVec 64))) :
    ¬ TpidrDiscardOnly (some (.own q, a)) := by
  intro h; cases h

theorem not_tpidrDiscardOnly_ownDiscard (q : Iris.Qp) (a : Iris.Agree (DiscreteVal (BitVec 64))) :
    ¬ TpidrDiscardOnly (some (.ownDiscard q, a)) := by
  intro h; cases h

theorem tpidrDiscardOnly_core (t : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))) :
    TpidrDiscardOnly (ORA.core t) := by
  cases t with
  | none => trivial
  | some p =>
    rcases p with ⟨df, ag⟩
    cases df <;> trivial

theorem tpidrDiscardOnly_core_eq {t : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : TpidrDiscardOnly t) : ORA.core t = t := by
  cases t with
  | none => rfl
  | some p =>
    rcases p with ⟨df, ag⟩
    simp only [TpidrDiscardOnly] at h
    subst h
    rfl

private theorem exists_qp_lt_one_add_gt_one (q : Iris.Qp) :
    ∃ qTest : Iris.Qp, qTest.val < 1 ∧ 1 < q.val + qTest.val := by
  let halfQp : Iris.Qp := Iris.Qp.half 1
  let halfRat : Rat := halfQp.val
  have hhalf_pos0 : (0 : Rat) < halfRat := halfQp.property
  have hhalf_add_one : halfRat + halfRat = 1 :=
    congrArg Subtype.val (Iris.Qp.half_add_half (1 : Iris.Qp))
  have hhalf_lt1_0 : halfRat < 1 := by
    rw [← hhalf_add_one]
    have h := (Rat.add_lt_add_left (c := halfRat)).mpr hhalf_pos0
    rwa [Rat.add_zero] at h
  by_cases h1 : (1 : Rat) ≤ q.val
  · refine ⟨halfQp, hhalf_lt1_0, ?_⟩
    have h0 : (1 : Rat) < (1 : Rat) + halfRat := by
      have h := (Rat.add_lt_add_left (c := (1 : Rat))).mpr hhalf_pos0
      rwa [Rat.add_zero] at h
    have h2 : (1 : Rat) + halfRat ≤ q.val + halfRat :=
      (Rat.add_le_add_right).mpr h1
    exact Std.lt_of_lt_of_le h0 h2
  · have hq_lt1 : q.val < 1 := Rat.not_le.mp h1
    have hq_pos : (0 : Rat) < q.val := q.property
    let halfQ : Rat := q.val * halfRat
    have hhalf_pos : (0 : Rat) < halfQ := Rat.mul_pos hq_pos hhalf_pos0
    have hhalf_add : halfQ + halfQ = q.val := by
      dsimp only [halfQ]
      rw [← Rat.mul_add, hhalf_add_one, Rat.mul_one]
    have hhalf_lt1 : halfQ < 1 := by
      have hlt : halfQ < halfQ + halfQ := by
        have h := (Rat.add_lt_add_left (c := halfQ)).mpr hhalf_pos
        rwa [Rat.add_zero] at h
      rw [hhalf_add] at hlt
      exact Std.lt_trans hlt hq_lt1
    have hpos : (0 : Rat) < 1 - halfQ := by
      have h := (Rat.add_lt_add_right (c := -halfQ)).mpr hhalf_lt1
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
      exact h
    have hlt1 : 1 - halfQ < 1 := by
      have h := (Rat.add_lt_add_right (c := 1 - halfQ)).mpr hhalf_pos
      rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_comm (1 : Rat), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add] at h
      rwa [Rat.sub_eq_add_neg, Rat.add_comm]
    have hsum : 1 < q.val + (1 - halfQ) := by
      have heq : q.val + (1 - halfQ) = 1 + halfQ := by
        rw [← hhalf_add, Rat.sub_eq_add_neg, Rat.add_comm (1 : Rat), ← Rat.add_assoc,
          Rat.add_assoc halfQ halfQ (-halfQ), Rat.add_neg_cancel, Rat.add_zero, Rat.add_comm]
      rw [heq]
      have h := (Rat.add_lt_add_left (c := (1 : Rat))).mpr hhalf_pos
      rwa [Rat.add_zero] at h
    exact ⟨⟨1 - halfQ, hpos⟩, hlt1, hsum⟩

/-- Any frame-preserving update on `MachineRelProp` starting from a `TpidrDiscardOnly` fragment
    cannot conjure `.own` / `.ownDiscard` ownership on `tpidr`. -/
theorem tpidrDiscardOnly_of_machineRelPropOom_fpu {allowOom : Bool} {s s' : State} {f f' : MachineFrag}
    (hf : MachineRelPropOom allowOom s f)
    (hdisc : TpidrDiscardOnly f.tpidr)
    (hupd : ∀ bf : MachineFrag, MachineRelPropOom allowOom s (f • bf) → MachineRelPropOom allowOom s' (f' • bf)) :
    TpidrDiscardOnly f'.tpidr := by
  have hcontra : ∀ (q : Iris.Qp) (hsum_le : ∀ qTest : Iris.Qp,
      ✓ ((f' • fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0).tpidr) → q.val + qTest.val ≤ 1),
      False := by
    intro q hsum_le
    obtain ⟨qTest, hqLt1, hsumGt1⟩ := exists_qp_lt_one_add_gt_one q
    have hrel_bf : MachineRelPropOom allowOom s (f • fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0) := by
      rw [show MachineRelPropOom allowOom s (f • fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0) ↔
            MachineRelPropOomCore arm64LinuxCpuView allowOom s (f • fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0) from Iff.rfl,
          machineRelPropOomCore_iff_linux]
      have hf' := (machineRelPropOomCore_iff_linux (V := arm64LinuxCpuView) (allowOom := allowOom) s f).mp hf
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change ExclOptRel _ (f.regs • none)
        have : f.regs • none = f.regs := by cases f.regs <;> rfl
        rw [this]; exact hf'.1
      · change DfracAgreeOptRel s.tpidrEl0
          (f.tpidr • some (Iris.DFrac.own qTest, Iris.toAgree (DiscreteVal.mk s.tpidrEl0)))
        cases hft : f.tpidr with
        | none =>
          exact ⟨Rat.le_of_lt hqLt1, rfl⟩
        | some pf =>
          rcases pf with ⟨df, af⟩
          rw [hft] at hdisc hf'
          simp only [TpidrDiscardOnly] at hdisc
          subst hdisc
          have hagree : af = Iris.toAgree (DiscreteVal.mk s.tpidrEl0) := hf'.2.1.2
          subst hagree
          exact ⟨hqLt1, Iris.Agree.idemp⟩
      · intro k hk
        change (f.exclBound • (UORA.unit : ExclBound)).bound = some k at hk
        rw [ORA.comm, UORA.unit_left_id] at hk
        exact hf'.2.2.1 k hk
      · refine ⟨fun a ag hcm => ?_, fun a r hr => ?_⟩
        · have hcm' : f.codeMem a = some ag := by
            change f.codeMem a • none = some ag at hcm
            cases hc : f.codeMem a <;> rw [hc] at hcm <;> exact hcm
          exact hf'.2.2.2.1.1 a ag hcm'
        · have hr' : f.rxStage a = some r := by
            change f.rxStage a • none = some r at hr
            cases hx : f.rxStage a <;> rw [hx] at hr <;> exact hr
          exact hf'.2.2.2.1.2 a r hr'
      · have htoL : toLinuxCore (fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0) = (UORA.unit : LinuxMemFrag) := rfl
        rw [toLinuxCore_op, htoL, ORA.comm, UORA.unit_left_id]
        exact hf'.2.2.2.2
    have hrel_after := hupd (fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0) hrel_bf
    have hv_tp : ✓ ((f' • fragTpidr (Iris.DFrac.own qTest) s.tpidrEl0).tpidr) :=
      dfracAgreeOptRel_valid ((machineRelPropOomCore_iff_linux (V := arm64LinuxCpuView) (allowOom := allowOom) s' _).mp hrel_after).2.1
    exact Rat.not_le.mpr hsumGt1 (hsum_le qTest hv_tp)
  cases ht' : f'.tpidr with
  | none => trivial
  | some p' =>
    rcases p' with ⟨df', ag'⟩
    cases df' with
    | discard => rfl
    | own q =>
      exfalso
      refine hcontra q fun qTest hv_tp => ?_
      change ✓ (f'.tpidr • some (Iris.DFrac.own qTest, Iris.toAgree (DiscreteVal.mk s.tpidrEl0))) at hv_tp
      rw [ht'] at hv_tp
      exact hv_tp.1
    | ownDiscard q =>
      exfalso
      refine hcontra q fun qTest hv_tp => ?_
      change ✓ (f'.tpidr • some (Iris.DFrac.own qTest, Iris.toAgree (DiscreteVal.mk s.tpidrEl0))) at hv_tp
      rw [ht'] at hv_tp
      exact Rat.le_of_lt hv_tp.1

theorem tpidrDiscardOnly_of_machineRelProp_fpu {s s' : State} {f f' : MachineFrag}
    (hf : MachineRelProp s f)
    (hdisc : TpidrDiscardOnly f.tpidr)
    (hupd : ∀ bf : MachineFrag, MachineRelProp s (f • bf) → MachineRelProp s' (f' • bf)) :
    TpidrDiscardOnly f'.tpidr :=
  tpidrDiscardOnly_of_machineRelPropOom_fpu (allowOom := false) hf hdisc hupd

/-- Per-thread authoritative-fragment relation (intentionally independent of `exclMon`,
    `clearChildTid`, `futexWait`, and `status` so cross-thread monitor invalidation preserves
    every sibling thread's CPU ownership; per-thread `PSTATE.DIT` value agreement is enforced
    separately in `.conc` mode via `MtDitRel` so `.total` single-thread projections remain exact). -/
def ThreadCpuRel (ts : ThreadState) (tf : ThreadCpuFrag) : Prop :=
  ExclOptRel (fun rb => machineRegsOfThread ts = rb) tf.regs ∧
  DfracAgreeOptRel ts.tpidrEl0 tf.tpidr ∧
  (∀ k, tf.exclBound.bound = some k → ts.exclFails.length ≤ k) ∧
  ExclOptRel (fun sas => ts.sigAltStack = sas) tf.sigAltStack ∧
  ExclOptRel (fun sm => ts.sigMask = sm) tf.sigMask ∧
  ExclOptRel (fun sp => ts.sigPending = sp) tf.sigPending ∧
  ✓ tf.dit ∧
  ✓ tf.exclMon ∧
  ✓ tf.exclMonAddr ∧
  ✓ tf.concExclMonAddr

theorem threadCpuRel_unit (ts : ThreadState) : ThreadCpuRel ts {} :=
  ⟨trivial, trivial, (fun _ h => nomatch h), trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem threadCpuRel_clearExclMon {ts : ThreadState} {tf : ThreadCpuFrag}
    (h : ThreadCpuRel ts tf) : ThreadCpuRel ts.clearExclMon tf := h

theorem threadCpuRel_invalidateExclMonIfChanged {m1 m2 : Memory} {ts : ThreadState} {tf : ThreadCpuFrag}
    (h : ThreadCpuRel ts tf) : ThreadCpuRel (ts.invalidateExclMonIfChanged m1 m2) tf := h

theorem threadCpuRel_valid {ts : ThreadState} {tf : ThreadCpuFrag}
    (h : ThreadCpuRel ts tf) : ✓ tf :=
  ⟨exclOptRel_valid h.1, dfracAgreeOptRel_valid h.2.1, trivial,
   exclOptRel_valid h.2.2.2.1, exclOptRel_valid h.2.2.2.2.1,
   exclOptRel_valid h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem threadCpuRel_mono {ts : ThreadState} {a b : ThreadCpuFrag}
    (h : ThreadCpuRel ts (a • b)) : ThreadCpuRel ts a := by
  refine ⟨exclOptRel_mono_left h.1, dfracAgreeOptRel_mono_left h.2.1, ?_,
    exclOptRel_mono_left h.2.2.2.1, exclOptRel_mono_left h.2.2.2.2.1,
    exclOptRel_mono_left h.2.2.2.2.2.1, ORA.valid_op_left h.2.2.2.2.2.2.1,
    ORA.valid_op_left h.2.2.2.2.2.2.2.1, ORA.valid_op_left h.2.2.2.2.2.2.2.2.1,
    ORA.valid_op_left h.2.2.2.2.2.2.2.2.2⟩
  intro k hk
  have hcomb : (a.exclBound • b.exclBound).bound = ExclBound.opOpt a.exclBound.bound b.exclBound.bound := rfl
  cases hbx : b.exclBound.bound with
  | none =>
    rw [hk, hbx] at hcomb
    exact h.2.2.1 k hcomb
  | some k2 =>
    rw [hk, hbx] at hcomb
    exact Nat.le_trans (h.2.2.1 (Nat.min k k2) hcomb) (Nat.min_le_left k k2)

/-- Unified multi-threaded AArch64 machine fragment camera:
    - `threads : Tid → ThreadCpuFrag`: per-thread CPU fragments (`{}` when unowned).
    - `linux : LinuxMemFrag`: shared process-wide memory and Linux OS fragments (reusing
      `ProofLib.Core.LinuxWorld.LinuxMemFrag` unmodified!).
    - `rxStage : BitVec 64 → Option RxStageUR`: shared process-wide RX I-cache coherency stages.
    - `zvaGranule` / `cacheLine`: shared process-wide cache-line granule agreement tokens.
    - `cpuBits`: shared process-wide packed `CpuProfile` agreement token. -/
structure MtMachineFrag where
  threads    : Tid → ThreadCpuFrag := fun _ => {}
  linux      : LinuxMemFrag := {}
  rxStage    : BitVec 64 → Option RxStageUR := fun _ => none
  zvaGranule : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize)) := none
  cacheLine  : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize)) := none
  cpuBits    : Option (Iris.Agree (DiscreteVal (BitVec 64))) := none

namespace MtMachineFrag

@[ext]
theorem ext {a b : MtMachineFrag}
    (h1 : a.threads = b.threads)
    (h2 : a.linux = b.linux)
    (h3 : a.rxStage = b.rxStage := by rfl)
    (h4 : a.zvaGranule = b.zvaGranule := by rfl)
    (h5 : a.cacheLine = b.cacheLine := by rfl)
    (h6 : a.cpuBits = b.cpuBits := by rfl) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

instance : Inhabited MtMachineFrag := ⟨{}⟩
instance : COFE MtMachineFrag := COFE.ofDiscrete MtMachineFrag
instance : Discrete MtMachineFrag := ⟨fun h => h⟩
instance (x : MtMachineFrag) : DiscreteE x := ⟨fun h => h⟩

def ValidProp (f : MtMachineFrag) : Prop :=
  (∀ tid, ✓ f.threads tid) ∧ ✓ f.linux ∧ (∀ a, ✓ f.rxStage a) ∧ ✓ f.zvaGranule ∧ ✓ f.cacheLine ∧ ✓ f.cpuBits

def coreVal (f : MtMachineFrag) : MtMachineFrag where
  threads := fun tid => ORA.core (f.threads tid)
  linux := ORA.core f.linux
  rxStage := fun a => ORA.core (f.rxStage a)
  zvaGranule := ORA.core f.zvaGranule
  cacheLine := ORA.core f.cacheLine
  cpuBits := ORA.core f.cpuBits

def opVal (a b : MtMachineFrag) : MtMachineFrag where
  threads := fun tid => a.threads tid • b.threads tid
  linux := a.linux • b.linux
  rxStage := fun addr => a.rxStage addr • b.rxStage addr
  zvaGranule := a.zvaGranule • b.zvaGranule
  cacheLine := a.cacheLine • b.cacheLine
  cpuBits := a.cpuBits • b.cpuBits

theorem core_mono_total {α : Type} [UCMRA α] {x y : α} (h : x ≼ y) :
    ORA.core x ≼ ORA.core y := by
  have hx : ORA.pcore x = some (ORA.core x) := ORA.pcore_eq_core x
  obtain ⟨cy, hcy, hinc⟩ := ORA.pcore_mono' h hx
  rw [ORA.pcore_eq_core y] at hcy
  exact (Option.some.inj hcy) ▸ hinc

instance : CMRA MtMachineFrag :=
  CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (fun _ _ _ => MtMachineFrag.ext (funext fun _ => ORA.assoc) ORA.assoc
      (funext fun _ => ORA.assoc) ORA.assoc ORA.assoc ORA.assoc)
    (fun _ _ => MtMachineFrag.ext (funext fun _ => ORA.comm) ORA.comm
      (funext fun _ => ORA.comm) ORA.comm ORA.comm ORA.comm)
    (fun _ => MtMachineFrag.ext (funext fun _ => ORA.core_op _) (ORA.core_op _)
      (funext fun _ => ORA.core_op _) (ORA.core_op _) (ORA.core_op _) (ORA.core_op _))
    (fun a => MtMachineFrag.ext (funext fun t => ORA.core_idem (a.threads t)) (ORA.core_idem a.linux)
      (funext fun addr => ORA.core_idem (a.rxStage addr))
      (ORA.core_idem a.zvaGranule) (ORA.core_idem a.cacheLine) (ORA.core_idem a.cpuBits))
    (fun _ _ hv => ⟨fun t => ORA.valid_op_left (hv.1 t), ORA.valid_op_left hv.2.1,
      fun addr => ORA.valid_op_left (hv.2.2.1 addr),
      ORA.valid_op_left hv.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.2⟩)
    (fun a b => by
      have ht : ∀ t, ∃ ct, ORA.core ((opVal a b).threads t) = ORA.core (a.threads t) • ct := fun t =>
        core_mono_total ⟨b.threads t, rfl⟩
      have hl : ∃ cl, ORA.core (opVal a b).linux = ORA.core a.linux • cl :=
        core_mono_total ⟨b.linux, rfl⟩
      have hr : ∀ addr, ∃ cr, ORA.core ((opVal a b).rxStage addr) = ORA.core (a.rxStage addr) • cr := fun addr =>
        core_mono_total ⟨b.rxStage addr, rfl⟩
      obtain ⟨cz, hcz⟩ := core_mono_total (x := a.zvaGranule) (y := (opVal a b).zvaGranule) ⟨b.zvaGranule, rfl⟩
      obtain ⟨cc, hcc⟩ := core_mono_total (x := a.cacheLine) (y := (opVal a b).cacheLine) ⟨b.cacheLine, rfl⟩
      obtain ⟨cb, hcb⟩ := core_mono_total (x := a.cpuBits) (y := (opVal a b).cpuBits) ⟨b.cpuBits, rfl⟩
      rcases hl with ⟨cl, hcl⟩
      exact ⟨⟨fun t => Classical.choose (ht t), cl, fun addr => Classical.choose (hr addr), cz, cc, cb⟩,
        MtMachineFrag.ext (funext fun t => Classical.choose_spec (ht t)) hcl
          (funext fun addr => Classical.choose_spec (hr addr)) hcz hcc hcb⟩)

instance : Iris.ORA.Discrete MtMachineFrag where
  discrete_valid h := h

instance : UCMRA MtMachineFrag := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid := ⟨fun _ => UORA.unit_valid, UORA.unit_valid, fun _ => trivial,
    UORA.unit_valid, UORA.unit_valid, UORA.unit_valid⟩
  unit_left_id {_} := MtMachineFrag.ext (funext fun _ => UORA.unit_left_id) UORA.unit_left_id
    (funext fun _ => UORA.unit_left_id) UORA.unit_left_id UORA.unit_left_id UORA.unit_left_id
  pcore_unit := congrArg some (MtMachineFrag.ext (funext fun _ => rfl) rfl (funext fun _ => rfl) rfl rfl rfl)
}

@[simp] theorem op_threads (a b : MtMachineFrag) (t : Tid) :
    (a • b).threads t = a.threads t • b.threads t := rfl
@[simp] theorem op_linux (a b : MtMachineFrag) :
    (a • b).linux = a.linux • b.linux := rfl
@[simp] theorem op_rxStage (a b : MtMachineFrag) (addr : BitVec 64) :
    (a • b).rxStage addr = a.rxStage addr • b.rxStage addr := rfl
@[simp] theorem op_zvaGranule (a b : MtMachineFrag) :
    (a • b).zvaGranule = a.zvaGranule • b.zvaGranule := rfl
@[simp] theorem op_cacheLine (a b : MtMachineFrag) :
    (a • b).cacheLine = a.cacheLine • b.cacheLine := rfl
@[simp] theorem op_cpuBits (a b : MtMachineFrag) :
    (a • b).cpuBits = a.cpuBits • b.cpuBits := rfl
@[simp] theorem unit_eq : (UORA.unit : MtMachineFrag) = {} := rfl

end MtMachineFrag

/-- Predicate that a `LinuxMemFrag` leaves the 3 per-thread signal fields empty (they live in
    `ThreadCpuFrag` in the unified multi-threaded machine camera). -/
def SharedLinuxOnly (l : LinuxMemFrag) : Prop :=
  l.os.sigAltStack = none ∧ l.os.sigMask = none ∧ l.os.sigPending = none

/-! ## 3b. Untrusted Ghost Logical-Thread State (`GhostMtState`) -/

/-- Untrusted ghost wrapper around trusted `MtState` that indexes per-thread Iris ownership by
    monotonically allocated logical thread IDs (`1 ≤ ltid < nextLtid`).
    Because `MtCloneStep` chooses OS thread IDs existentially and may reuse an exited non-leader
    OS TID, exited logical threads remain frozen in `lthreads` (keeping persistent/discarded
    fragments such as `tpidrOwnAt lt .discard v` and `ditOwnAt lt .discard d` valid forever),
    while every newly spawned OS thread receives a fresh logical `ltid = nextLtid`. -/
@[ext]
structure GhostMtState where
  ms       : MtState
  lthreads : Tid → Option (Tid × ThreadState)
  nextLtid : Tid := 2

instance : Inhabited GhostMtState :=
  ⟨{ ms := default, lthreads := fun _ => none, nextLtid := 2 }⟩

namespace GhostMtState

/-- Embed a single-threaded `Arm64.State` as a 1-thread `GhostMtState` (`ltid = mainTid = 1`). -/
def ofSingle (s : Arm64.State) : GhostMtState where
  ms       := MtState.ofSingle s
  lthreads := fun lt => if lt == mainTid then some (mainTid, ThreadState.ofSingle s) else none
  nextLtid := 2

/-- Process-wide shared state of the underlying `MtState`. -/
abbrev shared (g : GhostMtState) : SharedState := g.ms.shared

/-- Per-logical-thread state lookup (`(g.lthreads lt).map Prod.snd`). -/
def threads (g : GhostMtState) (lt : Tid) : Option ThreadState :=
  (g.lthreads lt).map Prod.snd

/-- OS thread ID associated with logical thread `lt`. -/
def osTid (g : GhostMtState) (lt : Tid) : Option Tid :=
  (g.lthreads lt).map Prod.fst

/-- Next fresh logical thread ID (monotonically increasing, starts at `2`). -/
abbrev nextTid (g : GhostMtState) : Tid := g.nextLtid

/-- Process-level execution status of the underlying `MtState`. -/
abbrev procStatus (g : GhostMtState) : ExecStatus := g.ms.procStatus

/-- Reconstructed `LinuxOsState` of the underlying `MtState`. -/
abbrev toLinuxOsState (g : GhostMtState) : LinuxOsState := g.ms.toLinuxOsState

/-- Materialize thread `ts` with `g.shared` as a temporary single-threaded `Arm64.State`. -/
abbrev toThreadSingle (g : GhostMtState) (ts : ThreadState) : Arm64.State :=
  g.ms.toThreadSingle ts

/-- Update a single logical thread entry `ltid` (and its mapped OS thread in `g.ms`). -/
def setThread (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) : GhostMtState :=
  let os := (g.osTid ltid).getD ltid
  { ms := g.ms.setThread os ts'
    lthreads := fun lt => if lt == ltid then some (os, ts') else g.lthreads lt
    nextLtid := g.nextLtid }

/-- Clear exclusive reservation monitors on logical threads other than `writerLtid` whose reserved
    range changed between `m1` and `m2`. -/
def invalidateOtherLMonitors (lthreads : Tid → Option (Tid × ThreadState)) (writerLtid : Tid)
    (m1 m2 : Memory) : Tid → Option (Tid × ThreadState) :=
  fun lt =>
    if lt == writerLtid then lthreads lt
    else (lthreads lt).map fun (o, ts) => (o, ts.invalidateExclMonIfChanged m1 m2)

/-- Apply a single-threaded instruction or non-threading syscall post-state `s'` on logical thread
    `ltid` (and its mapped OS thread in `g.ms`). -/
def applyThreadSingle (g : GhostMtState) (ltid : Tid) (ts : ThreadState) (s' : Arm64.State)
    (newMon : Option ExclMonitor := ts.exclMon) (invalidateOthers : Bool := false) : GhostMtState :=
  let os := (g.osTid ltid).getD ltid
  let ms' := g.ms.applyThreadSingle os ts s' newMon invalidateOthers
  let ts' : ThreadState := {
    regs          := s'.regs
    vregs         := s'.vregs
    sp            := s'.sp
    pc            := s'.pc
    pstate        := s'.pstate
    tpidrEl0      := s'.tpidrEl0
    fpsr          := s'.fpsr
    fpcr          := s'.fpcr
    tbi0          := s'.tbi0
    dit           := s'.dit
    exclFails     := s'.exclFails
    sve           := s'.sve
    exclMon       := newMon
    status        := s'.status
    sigAltStack   := s'.os.sigAltStack
    sigMask       := s'.os.sigMask
    sigPending    := s'.os.sigPending
    clearChildTid := ts.clearChildTid
    futexWait     := none
    sigTrampolineDepth := ts.sigTrampolineDepth
  }
  let lthreads1 := fun lt => if lt == ltid then some (os, ts') else g.lthreads lt
  let lthreads2 :=
    if invalidateOthers then invalidateOtherLMonitors lthreads1 ltid g.ms.shared.mem s'.mem
    else lthreads1
  { ms := ms', lthreads := lthreads2, nextLtid := g.nextLtid }

/-- Update `g` for a successful `SYS_clone` spawning OS thread `childOsTid` under fresh logical
    TID `g.nextLtid`. -/
def spawnChild (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (childOsTid : Tid) (childTs : ThreadState) (mem1 : Memory) (didWrite : Bool) : GhostMtState :=
  let os := (g.osTid ltid).getD ltid
  let msThreadsBase :=
    if didWrite then MtState.invalidateOtherMonitors g.ms.threads os g.ms.shared.mem mem1
    else g.ms.threads
  let ms' : MtState := {
    shared := { g.ms.shared with mem := mem1 }
    threads := fun t =>
      if t == childOsTid then some childTs
      else if t == os then some parentTs
      else msThreadsBase t
  }
  let lthreadsBase :=
    if didWrite then invalidateOtherLMonitors g.lthreads ltid g.ms.shared.mem mem1
    else g.lthreads
  let lthreads' := fun lt =>
    if lt == g.nextLtid then some (childOsTid, childTs)
    else if lt == ltid then some (os, parentTs)
    else lthreadsBase lt
  { ms := ms', lthreads := lthreads', nextLtid := g.nextLtid + 1 }

/-- Update `g` for a `SYS_exit` thread termination on logical thread `ltid`. -/
def exitThread (g : GhostMtState) (ltid : Tid) (ts' : ThreadState)
    (mem' : Memory) (didClear : Bool) (groupExit' : Option ExecStatus) : GhostMtState :=
  let os := (g.osTid ltid).getD ltid
  let msThreadsBase :=
    if didClear then MtState.invalidateOtherMonitors g.ms.threads os g.ms.shared.mem mem'
    else g.ms.threads
  let ms' : MtState := {
    shared := { g.ms.shared with mem := mem', groupExit := groupExit' }
    threads := fun t => if t == os then some ts' else msThreadsBase t
  }
  let lthreadsBase :=
    if didClear then invalidateOtherLMonitors g.lthreads ltid g.ms.shared.mem mem'
    else g.lthreads
  let lthreads' := fun lt => if lt == ltid then some (os, ts') else lthreadsBase lt
  { ms := ms', lthreads := lthreads', nextLtid := g.nextLtid }

/-- Update `g` for a `SYS_futex` `FUTEX_WAKE` waking the live OS threads in `woken`.
    Only `.Running` logical threads are updated; exited logical threads with a reused OS TID
    remain frozen. -/
def wakeThreads (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (woken : List Tid) (wokenSves : Tid → SveState) : GhostMtState :=
  let os := (g.osTid ltid).getD ltid
  let ms' : MtState := {
    g.ms with
    threads := fun t =>
      if t == os then some parentTs
      else if t ∈ woken then
        (g.ms.threads t).map fun wts =>
          { wts with
            regs := wts.regs.write 0#5 0#64
            pc := wts.pc + 4#64
            futexWait := none
            exclMon := none
            sve := wokenSves t }
      else g.ms.threads t
  }
  let lthreads' := fun lt =>
    if lt == ltid then some (os, parentTs)
    else
      match g.lthreads lt with
      | none => none
      | some (o, wts) =>
        if wts.status == .Running && decide (o ∈ woken) then
          some (o, { wts with
            regs := wts.regs.write 0#5 0#64
            pc := wts.pc + 4#64
            futexWait := none
            exclMon := none
            sve := wokenSves o })
        else some (o, wts)
  { ms := ms', lthreads := lthreads', nextLtid := g.nextLtid }

/-- Coupling invariant between logical threads `g.lthreads` and concrete OS threads `g.ms.threads`:
    1. `mainTid` is mapped to and only to `mainTid` (`lt = mainTid ↔ os = mainTid`).
    2. Every live logical thread `(lt, os, ts)` has `1 ≤ os < PID_MAX_LIMIT` and agrees with `g.ms.threads os`.
    3. Distinct live logical threads have distinct OS TIDs (injective on live threads).
    4. Every live OS thread in `g.ms.threads` is witnessed by a live logical thread (surjective). -/
def Coupled (g : GhostMtState) : Prop :=
  (∀ lt os ts, g.lthreads lt = some (os, ts) → (lt = mainTid ↔ os = mainTid)) ∧
  (∀ lt os ts, g.lthreads lt = some (os, ts) → ts.status = .Running →
    1 ≤ os ∧ os < Arm64.Process.PID_MAX_LIMIT ∧ g.ms.threads os = some ts) ∧
  (∀ lt1 lt2 os ts1 ts2,
    g.lthreads lt1 = some (os, ts1) → ts1.status = .Running →
    g.lthreads lt2 = some (os, ts2) → ts2.status = .Running →
    lt1 = lt2) ∧
  (∀ os ts, g.ms.threads os = some ts → ts.status = .Running →
    ∃ lt, g.lthreads lt = some (os, ts))

@[simp] theorem threads_ofSingle (s : Arm64.State) (lt : Tid) :
    (ofSingle s).threads lt = if lt == mainTid then some (ThreadState.ofSingle s) else none := by
  unfold threads ofSingle
  by_cases h : lt = mainTid <;> simp [h]

@[simp] theorem osTid_ofSingle (s : Arm64.State) (lt : Tid) :
    (ofSingle s).osTid lt = if lt == mainTid then some mainTid else none := by
  unfold osTid ofSingle
  by_cases h : lt = mainTid <;> simp [h]

@[simp] theorem threads_setThread (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) (lt : Tid) :
    (g.setThread ltid ts').threads lt = if lt == ltid then some ts' else g.threads lt := by
  unfold threads setThread
  by_cases h : lt = ltid <;> simp [h]

@[simp] theorem osTid_setThread (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) (lt : Tid) :
    (g.setThread ltid ts').osTid lt =
      if lt == ltid then some ((g.osTid ltid).getD ltid) else g.osTid lt := by
  by_cases h : lt = ltid
  · subst h; simp [osTid, setThread]
  · simp [osTid, setThread, h]

theorem threads_applyThreadSingle_self (g : GhostMtState) (ltid : Tid) (ts : ThreadState)
    (s' : Arm64.State) (newMon : Option ExclMonitor) (invOthers : Bool) :
    (g.applyThreadSingle ltid ts s' newMon invOthers).threads ltid =
      some {
        regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
        tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit,
        exclFails := s'.exclFails, sve := s'.sve, exclMon := newMon, status := s'.status,
        sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
        clearChildTid := ts.clearChildTid, futexWait := none,
        sigTrampolineDepth := ts.sigTrampolineDepth } := by
  unfold threads applyThreadSingle
  cases invOthers <;> simp [invalidateOtherLMonitors]

theorem threads_applyThreadSingle_ne (g : GhostMtState) (ltid : Tid) (ts : ThreadState)
    (s' : Arm64.State) (newMon : Option ExclMonitor) (invOthers : Bool) {lt : Tid} (hne : lt ≠ ltid) :
    (g.applyThreadSingle ltid ts s' newMon invOthers).threads lt =
      if invOthers then
        (g.threads lt).map (ThreadState.invalidateExclMonIfChanged g.shared.mem s'.mem)
      else g.threads lt := by
  unfold threads applyThreadSingle
  cases invOthers with
  | false => simp [hne]
  | true =>
    simp only [↓reduceIte, invalidateOtherLMonitors, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, Option.map_map]
    cases h : g.lthreads lt <;> rfl

theorem threads_eq_none_iff (g : GhostMtState) (lt : Tid) :
    g.threads lt = none ↔ g.lthreads lt = none := by
  unfold threads
  cases g.lthreads lt <;> simp

theorem threads_eq_some_iff (g : GhostMtState) (lt : Tid) (ts : ThreadState) :
    g.threads lt = some ts ↔ ∃ os, g.lthreads lt = some (os, ts) := by
  unfold threads
  cases h : g.lthreads lt with
  | none => simp
  | some p => rcases p with ⟨o, t⟩; simp [eq_comm]

theorem osTid_of_lthreads {g : GhostMtState} {lt os : Tid} {ts : ThreadState}
    (h : g.lthreads lt = some (os, ts)) : g.osTid lt = some os := by
  simp [osTid, h]

theorem threads_of_lthreads {g : GhostMtState} {lt os : Tid} {ts : ThreadState}
    (h : g.lthreads lt = some (os, ts)) : g.threads lt = some ts := by
  simp [threads, h]

theorem lthreads_of_threads_osTid {g : GhostMtState} {lt os : Tid} {ts : ThreadState}
    (ht : g.threads lt = some ts) (ho : g.osTid lt = some os) :
    g.lthreads lt = some (os, ts) := by
  unfold threads at ht
  unfold osTid at ho
  cases h : g.lthreads lt with
  | none => simp [h] at ht
  | some p =>
    rcases p with ⟨o, t⟩
    simp [h] at ht ho
    subst ht; subst ho; rfl

theorem coupled_ofSingle (s : Arm64.State) : Coupled (ofSingle s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lt os ts h
    simp only [ofSingle] at h
    split at h
    · rename_i hlt; cases h; simp [beq_iff_eq.mp hlt]
    · cases h
  · intro lt os ts h _
    simp only [ofSingle] at h
    split at h
    · rename_i hlt; cases h
      refine ⟨by decide, by decide, ?_⟩
      simp [ofSingle, MtState.ofSingle]
    · cases h
  · intro lt1 lt2 os ts1 ts2 h1 _ h2 _
    simp only [ofSingle] at h1 h2
    split at h1
    · rename_i hlt1
      split at h2
      · rename_i hlt2
        exact (beq_iff_eq.mp hlt1).trans (beq_iff_eq.mp hlt2).symm
      · cases h2
    · cases h1
  · intro os ts h _
    simp only [ofSingle, MtState.ofSingle] at h
    split at h
    · rename_i hos; cases h
      exact ⟨mainTid, by simp [ofSingle, beq_iff_eq.mp hos]⟩
    · cases h

theorem coupled_setThread {g : GhostMtState} {ltid os : Tid} {ts ts' : ThreadState}
    (hc : Coupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running) :
    Coupled (g.setThread ltid ts') := by
  rcases hc with ⟨hmain, hlive, hinj, hsurj⟩
  have hos_eq : (g.osTid ltid).getD ltid = os := by simp [osTid, hl]
  have hbound : 1 ≤ os ∧ os < Arm64.Process.PID_MAX_LIMIT ∧ g.ms.threads os = some ts := hlive ltid os ts hl hrun
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lt o t h
    simp only [setThread, hos_eq] at h
    split at h
    · rename_i hlt; cases h; rw [beq_iff_eq.mp hlt]; exact hmain ltid os ts hl
    · exact hmain lt o t h
  · intro lt o t h htr
    simp only [setThread, hos_eq] at h
    split at h
    · rename_i hlt; cases h
      exact ⟨hbound.1, hbound.2.1, by simp [setThread, hos_eq, MtState.setThread]⟩
    · rename_i hlt
      have hne_lt : lt ≠ ltid := by intro heq; exact hlt (beq_iff_eq.mpr heq)
      have ho_ne : o ≠ os := by
        intro heq; subst heq
        exact hne_lt (hinj lt ltid o t ts h htr hl hrun)
      obtain ⟨h1, h2, h3⟩ := hlive lt o t h htr
      exact ⟨h1, h2, by simp only [setThread, hos_eq, MtState.setThread, beq_eq_false_iff_ne.mpr ho_ne, Bool.false_eq_true, ↓reduceIte]; exact h3⟩
  · intro lt1 lt2 o t1 t2 h1 hr1 h2 hr2
    simp only [setThread, hos_eq] at h1 h2
    by_cases hlt1 : lt1 = ltid
    · subst hlt1
      simp only [BEq.rfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨hos_o, _⟩
      subst hos_o
      by_cases hlt2 : lt2 = lt1
      · exact hlt2.symm
      · simp only [beq_eq_false_iff_ne.mpr hlt2, Bool.false_eq_true, ↓reduceIte] at h2
        exact (hinj lt2 lt1 os t2 ts h2 hr2 hl hrun).symm
    · simp only [beq_eq_false_iff_ne.mpr hlt1, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hlt2 : lt2 = ltid
      · subst hlt2
        simp only [BEq.rfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
        rcases h2 with ⟨hos_o, _⟩
        subst hos_o
        exact hinj lt1 lt2 os t1 ts h1 hr1 hl hrun
      · simp only [beq_eq_false_iff_ne.mpr hlt2, Bool.false_eq_true, ↓reduceIte] at h2
        exact hinj lt1 lt2 o t1 t2 h1 hr1 h2 hr2
  · intro o t h htr
    simp only [setThread, hos_eq, MtState.setThread] at h
    by_cases ho : o = os
    · subst ho
      simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨ltid, by simp [setThread, hos_eq]⟩
    · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨lt, hlt⟩ := hsurj o t h htr
      have hne_lt : lt ≠ ltid := by
        intro heq; subst heq; rw [hl] at hlt; cases hlt; exact ho rfl
      exact ⟨lt, by simp only [setThread, hos_eq, beq_eq_false_iff_ne.mpr hne_lt, Bool.false_eq_true, ↓reduceIte]; exact hlt⟩

theorem coupled_applyThreadSingle {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hc : Coupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running) :
    Coupled (g.applyThreadSingle ltid ts s' newMon invOthers) := by
  rcases hc with ⟨hmain, hlive, hinj, hsurj⟩
  have hos_eq : (g.osTid ltid).getD ltid = os := by simp [osTid, hl]
  have hbound : 1 ≤ os ∧ os < Arm64.Process.PID_MAX_LIMIT ∧ g.ms.threads os = some ts := hlive ltid os ts hl hrun
  let ts' : ThreadState := {
    regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
    tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit,
    exclFails := s'.exclFails, sve := s'.sve, exclMon := newMon, status := s'.status,
    sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
    clearChildTid := ts.clearChildTid, futexWait := none,
    sigTrampolineDepth := ts.sigTrampolineDepth }
  have hl_iff : ∀ lt o t,
      (g.applyThreadSingle ltid ts s' newMon invOthers).lthreads lt = some (o, t) ↔
        (lt = ltid ∧ o = os ∧ t = ts') ∨
        (lt ≠ ltid ∧ ∃ t0, g.lthreads lt = some (o, t0) ∧
          t = if invOthers then t0.invalidateExclMonIfChanged g.shared.mem s'.mem else t0) := by
    intro lt o t
    unfold applyThreadSingle
    rw [hos_eq]
    by_cases hlt : lt = ltid
    · subst hlt
      cases invOthers <;> simp [invalidateOtherLMonitors, ts', eq_comm]
    · cases invOthers with
      | false => simp [beq_eq_false_iff_ne.mpr hlt, hlt]
      | true =>
        simp only [↓reduceIte, invalidateOtherLMonitors, beq_eq_false_iff_ne.mpr hlt,
          Bool.false_eq_true, Option.map_eq_some_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨o0, t0⟩, h0, rfl, rfl⟩; exact Or.inr ⟨hlt, t0, h0, rfl⟩
        · rintro (⟨heq, _⟩ | ⟨_, t0, h0, rfl⟩)
          · exact absurd heq hlt
          · exact ⟨(o, t0), h0, rfl, rfl⟩
  have hms_iff : ∀ o t,
      (g.applyThreadSingle ltid ts s' newMon invOthers).ms.threads o = some t ↔
        (o = os ∧ t = ts') ∨
        (o ≠ os ∧ ∃ t0, g.ms.threads o = some t0 ∧
          t = if invOthers then t0.invalidateExclMonIfChanged g.shared.mem s'.mem else t0) := by
    intro o t
    unfold applyThreadSingle MtState.applyThreadSingle
    rw [hos_eq]
    by_cases ho : o = os
    · subst ho
      cases invOthers <;> simp [MtState.invalidateOtherMonitors, ts', eq_comm]
    · cases invOthers with
      | false => simp [beq_eq_false_iff_ne.mpr ho, ho]
      | true =>
        simp only [↓reduceIte, MtState.invalidateOtherMonitors, beq_eq_false_iff_ne.mpr ho,
          Bool.false_eq_true, Option.map_eq_some_iff]
        constructor
        · rintro ⟨t0, h0, rfl⟩; exact Or.inr ⟨ho, t0, h0, rfl⟩
        · rintro (⟨heq, _⟩ | ⟨_, t0, h0, rfl⟩)
          · exact absurd heq ho
          · exact ⟨t0, h0, rfl⟩
  have hstat_inv : ∀ (t0 : ThreadState),
      (if invOthers then t0.invalidateExclMonIfChanged g.shared.mem s'.mem else t0).status = t0.status := by
    intro t0; cases invOthers <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lt o t h
    rcases (hl_iff lt o t).mp h with ⟨hlt, ho, _⟩ | ⟨_, t0, h0, _⟩
    · rw [hlt, ho]; exact hmain ltid os ts hl
    · exact hmain lt o t0 h0
  · intro lt o t h htr
    rcases (hl_iff lt o t).mp h with ⟨hlt, ho, ht⟩ | ⟨hne, t0, h0, ht⟩
    · rw [ho, ht]; exact ⟨hbound.1, hbound.2.1, (hms_iff os ts').mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [ht] at htr ⊢
      have htr0 : t0.status = .Running := by rwa [hstat_inv] at htr
      have ho_ne : o ≠ os := by
        intro heq; subst heq; exact hne (hinj lt ltid o t0 ts h0 htr0 hl hrun)
      obtain ⟨h1, h2, h3⟩ := hlive lt o t0 h0 htr0
      exact ⟨h1, h2, (hms_iff o _).mpr (Or.inr ⟨ho_ne, t0, h3, rfl⟩)⟩
  · intro lt1 lt2 o t1 t2 h1 hr1 h2 hr2
    rcases (hl_iff lt1 o t1).mp h1 with ⟨hlt1, hos1, _⟩ | ⟨_, t01, h01, ht1⟩
    · rw [hlt1]; rw [hos1] at h2
      rcases (hl_iff lt2 os t2).mp h2 with ⟨hlt2, _, _⟩ | ⟨_, t02, h02, ht2⟩
      · exact hlt2.symm
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_inv] at hr2
        exact (hinj lt2 ltid os t02 ts h02 hr02 hl hrun).symm
    · rw [ht1] at hr1
      have hr01 : t01.status = .Running := by rwa [hstat_inv] at hr1
      rcases (hl_iff lt2 o t2).mp h2 with ⟨hlt2, hos2, _⟩ | ⟨_, t02, h02, ht2⟩
      · rw [hlt2]; rw [hos2] at h01
        exact hinj lt1 ltid os t01 ts h01 hr01 hl hrun
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_inv] at hr2
        exact hinj lt1 lt2 o t01 t02 h01 hr01 h02 hr02
  · intro o t h htr
    rcases (hms_iff o t).mp h with ⟨ho, ht⟩ | ⟨ho_ne, t0, h0, ht⟩
    · rw [ho, ht]; exact ⟨ltid, (hl_iff ltid os ts').mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · rw [ht] at htr ⊢
      have hr0 : t0.status = .Running := by rwa [hstat_inv] at htr
      obtain ⟨lt, hlt⟩ := hsurj o t0 h0 hr0
      have hne_lt : lt ≠ ltid := by
        intro heq; subst heq; rw [hl] at hlt; cases hlt; exact ho_ne rfl
      exact ⟨lt, (hl_iff lt o _).mpr (Or.inr ⟨hne_lt, t0, hlt, rfl⟩)⟩

theorem coupled_spawnChild {g : GhostMtState} {ltid os childOsTid : Tid}
    {ts parentTs childTs : ThreadState} {mem1 : Memory} {didWrite : Bool}
    (hc : Coupled g) (hge2 : 2 ≤ g.nextLtid)
    (hnone_ge : ∀ t, g.nextLtid ≤ t → g.lthreads t = none)
    (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running)
    (hchild_ne0 : childOsTid ≠ 0) (hchild_nemain : childOsTid ≠ mainTid)
    (hchild_lt : childOsTid < Arm64.Process.PID_MAX_LIMIT)
    (hchild_dead : ∀ ts', g.ms.threads childOsTid = some ts' → ts'.status ≠ .Running)
    (_hparent_run : parentTs.status = .Running) (_hchild_run : childTs.status = .Running) :
    Coupled (g.spawnChild ltid parentTs childOsTid childTs mem1 didWrite) := by
  rcases hc with ⟨hmain, hlive, hinj, hsurj⟩
  have hos_eq : (g.osTid ltid).getD ltid = os := by simp [osTid, hl]
  have hbound : 1 ≤ os ∧ os < Arm64.Process.PID_MAX_LIMIT ∧ g.ms.threads os = some ts := hlive ltid os ts hl hrun
  have hltid_lt : ltid < g.nextLtid := by
    by_cases h : ltid < g.nextLtid
    · exact h
    · exfalso; have := hnone_ge ltid (Nat.le_of_not_lt h); rw [hl] at this; cases this
  have hltid_ne_next : ltid ≠ g.nextLtid := Nat.ne_of_lt hltid_lt
  have hchild_ne_os : childOsTid ≠ os := by
    intro heq; subst heq; exact hchild_dead ts hbound.2.2 hrun
  have hstat_inv : ∀ (t0 : ThreadState),
      (if didWrite then t0.invalidateExclMonIfChanged g.shared.mem mem1 else t0).status = t0.status := by
    intro t0; cases didWrite <;> rfl
  have hl_iff : ∀ lt o t,
      (g.spawnChild ltid parentTs childOsTid childTs mem1 didWrite).lthreads lt = some (o, t) ↔
        (lt = g.nextLtid ∧ o = childOsTid ∧ t = childTs) ∨
        (lt = ltid ∧ o = os ∧ t = parentTs) ∨
        (lt ≠ g.nextLtid ∧ lt ≠ ltid ∧ ∃ t0, g.lthreads lt = some (o, t0) ∧
          t = if didWrite then t0.invalidateExclMonIfChanged g.shared.mem mem1 else t0) := by
    intro lt o t
    unfold spawnChild
    rw [hos_eq]
    by_cases h1 : lt = g.nextLtid
    · subst h1; simp [hltid_ne_next.symm, eq_comm]
    · by_cases h2 : lt = ltid
      · subst h2; simp [beq_eq_false_iff_ne.mpr h1, h1, eq_comm]
      · cases didWrite with
        | false => simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, h1, h2]
        | true =>
          simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true,
            ↓reduceIte, invalidateOtherLMonitors, Option.map_eq_some_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨o0, t0⟩, h0, rfl, rfl⟩; exact Or.inr (Or.inr ⟨h1, h2, t0, h0, rfl⟩)
          · rintro (⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, t0, h0, rfl⟩)
            · exact absurd heq h1
            · exact absurd heq h2
            · exact ⟨(o, t0), h0, rfl, rfl⟩
  have hms_iff : ∀ o t,
      (g.spawnChild ltid parentTs childOsTid childTs mem1 didWrite).ms.threads o = some t ↔
        (o = childOsTid ∧ t = childTs) ∨
        (o = os ∧ t = parentTs) ∨
        (o ≠ childOsTid ∧ o ≠ os ∧ ∃ t0, g.ms.threads o = some t0 ∧
          t = if didWrite then t0.invalidateExclMonIfChanged g.shared.mem mem1 else t0) := by
    intro o t
    unfold spawnChild
    rw [hos_eq]
    by_cases h1 : o = childOsTid
    · subst h1; simp [hchild_ne_os, eq_comm]
    · by_cases h2 : o = os
      · subst h2; simp [beq_eq_false_iff_ne.mpr h1, h1, eq_comm]
      · cases didWrite with
        | false => simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, h1, h2]
        | true =>
          simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true,
            ↓reduceIte, MtState.invalidateOtherMonitors, Option.map_eq_some_iff]
          constructor
          · rintro ⟨t0, h0, rfl⟩; exact Or.inr (Or.inr ⟨h1, h2, t0, h0, rfl⟩)
          · rintro (⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, t0, h0, rfl⟩)
            · exact absurd heq h1
            · exact absurd heq h2
            · exact ⟨t0, h0, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lt o t h
    rcases (hl_iff lt o t).mp h with ⟨hlt, ho, _⟩ | ⟨hlt, ho, _⟩ | ⟨_, _, t0, h0, _⟩
    · rw [hlt, ho]
      constructor
      · intro h'; exact absurd h' (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hge2))
      · intro h'; exact absurd h' hchild_nemain
    · rw [hlt, ho]; exact hmain ltid os ts hl
    · exact hmain lt o t0 h0
  · intro lt o t h htr
    rcases (hl_iff lt o t).mp h with ⟨_, ho, ht⟩ | ⟨_, ho, ht⟩ | ⟨_, hne_lt, t0, h0, ht⟩
    · rw [ho, ht]
      exact ⟨Nat.pos_of_ne_zero hchild_ne0, hchild_lt, (hms_iff childOsTid childTs).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [ho, ht]
      exact ⟨hbound.1, hbound.2.1, (hms_iff os parentTs).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · rw [ht] at htr ⊢
      have htr0 : t0.status = .Running := by rwa [hstat_inv] at htr
      obtain ⟨h1, h2, h3⟩ := hlive lt o t0 h0 htr0
      have ho_ne_child : o ≠ childOsTid := by
        intro heq; subst heq; exact hchild_dead t0 h3 htr0
      have ho_ne_os : o ≠ os := by
        intro heq; subst heq; exact hne_lt (hinj lt ltid o t0 ts h0 htr0 hl hrun)
      exact ⟨h1, h2, (hms_iff o _).mpr (Or.inr (Or.inr ⟨ho_ne_child, ho_ne_os, t0, h3, rfl⟩))⟩
  · intro lt1 lt2 o t1 t2 h1 hr1 h2 hr2
    rcases (hl_iff lt1 o t1).mp h1 with ⟨hlt1, ho1, _⟩ | ⟨hlt1, ho1, _⟩ | ⟨_, _, t01, h01, ht1⟩
    · rw [hlt1]; rw [ho1] at h2
      rcases (hl_iff lt2 childOsTid t2).mp h2 with ⟨hlt2, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, t02, h02, ht2⟩
      · exact hlt2.symm
      · exact absurd heq hchild_ne_os
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_inv] at hr2
        exact absurd hr02 (hchild_dead t02 (hlive lt2 childOsTid t02 h02 hr02).2.2)
    · rw [hlt1]; rw [ho1] at h2
      rcases (hl_iff lt2 os t2).mp h2 with ⟨_, heq, _⟩ | ⟨hlt2, _, _⟩ | ⟨_, _, t02, h02, ht2⟩
      · exact absurd heq.symm hchild_ne_os
      · exact hlt2.symm
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_inv] at hr2
        exact (hinj lt2 ltid os t02 ts h02 hr02 hl hrun).symm
    · rw [ht1] at hr1
      have hr01 : t01.status = .Running := by rwa [hstat_inv] at hr1
      rcases (hl_iff lt2 o t2).mp h2 with ⟨_, ho2, _⟩ | ⟨hlt2, ho2, _⟩ | ⟨_, _, t02, h02, ht2⟩
      · rw [ho2] at h01
        exact absurd hr01 (hchild_dead t01 (hlive lt1 childOsTid t01 h01 hr01).2.2)
      · rw [hlt2]; rw [ho2] at h01
        exact hinj lt1 ltid os t01 ts h01 hr01 hl hrun
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_inv] at hr2
        exact hinj lt1 lt2 o t01 t02 h01 hr01 h02 hr02
  · intro o t h htr
    rcases (hms_iff o t).mp h with ⟨ho, ht⟩ | ⟨ho, ht⟩ | ⟨_, ho_ne_os, t0, h0, ht⟩
    · rw [ho, ht]; exact ⟨g.nextLtid, (hl_iff g.nextLtid childOsTid childTs).mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · rw [ho, ht]; exact ⟨ltid, (hl_iff ltid os parentTs).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · rw [ht] at htr ⊢
      have hr0 : t0.status = .Running := by rwa [hstat_inv] at htr
      obtain ⟨lt, hlt⟩ := hsurj o t0 h0 hr0
      have hlt_lt : lt < g.nextLtid := by
        by_cases hlt' : lt < g.nextLtid
        · exact hlt'
        · exfalso; have := hnone_ge lt (Nat.le_of_not_lt hlt'); rw [hlt] at this; cases this
      have hne_lt : lt ≠ ltid := by
        intro heq; subst heq; rw [hl] at hlt; cases hlt; exact ho_ne_os rfl
      exact ⟨lt, (hl_iff lt o _).mpr (Or.inr (Or.inr ⟨Nat.ne_of_lt hlt_lt, hne_lt, t0, hlt, rfl⟩))⟩

theorem coupled_exitThread {g : GhostMtState} {ltid os : Tid} {ts ts' : ThreadState}
    {mem' : Memory} {didClear : Bool} {groupExit' : Option ExecStatus}
    (hc : Coupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running)
    (hdead' : ts'.status ≠ .Running) :
    Coupled (g.exitThread ltid ts' mem' didClear groupExit') := by
  rcases hc with ⟨hmain, hlive, hinj, hsurj⟩
  have hos_eq : (g.osTid ltid).getD ltid = os := by simp [osTid, hl]
  have hstat_inv : ∀ (t0 : ThreadState),
      (if didClear then t0.invalidateExclMonIfChanged g.shared.mem mem' else t0).status = t0.status := by
    intro t0; cases didClear <;> rfl
  have hl_iff : ∀ lt o t,
      (g.exitThread ltid ts' mem' didClear groupExit').lthreads lt = some (o, t) ↔
        (lt = ltid ∧ o = os ∧ t = ts') ∨
        (lt ≠ ltid ∧ ∃ t0, g.lthreads lt = some (o, t0) ∧
          t = if didClear then t0.invalidateExclMonIfChanged g.shared.mem mem' else t0) := by
    intro lt o t
    unfold exitThread
    rw [hos_eq]
    by_cases hlt : lt = ltid
    · subst hlt; simp [eq_comm]
    · cases didClear with
      | false => simp [beq_eq_false_iff_ne.mpr hlt, hlt]
      | true =>
        simp only [beq_eq_false_iff_ne.mpr hlt, Bool.false_eq_true, ↓reduceIte,
          invalidateOtherLMonitors, Option.map_eq_some_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨o0, t0⟩, h0, rfl, rfl⟩; exact Or.inr ⟨hlt, t0, h0, rfl⟩
        · rintro (⟨heq, _⟩ | ⟨_, t0, h0, rfl⟩)
          · exact absurd heq hlt
          · exact ⟨(o, t0), h0, rfl, rfl⟩
  have hms_iff : ∀ o t,
      (g.exitThread ltid ts' mem' didClear groupExit').ms.threads o = some t ↔
        (o = os ∧ t = ts') ∨
        (o ≠ os ∧ ∃ t0, g.ms.threads o = some t0 ∧
          t = if didClear then t0.invalidateExclMonIfChanged g.shared.mem mem' else t0) := by
    intro o t
    unfold exitThread
    rw [hos_eq]
    by_cases ho : o = os
    · subst ho; simp [eq_comm]
    · cases didClear with
      | false => simp [beq_eq_false_iff_ne.mpr ho, ho]
      | true =>
        simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte,
          MtState.invalidateOtherMonitors, Option.map_eq_some_iff]
        constructor
        · rintro ⟨t0, h0, rfl⟩; exact Or.inr ⟨ho, t0, h0, rfl⟩
        · rintro (⟨heq, _⟩ | ⟨_, t0, h0, rfl⟩)
          · exact absurd heq ho
          · exact ⟨t0, h0, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lt o t h
    rcases (hl_iff lt o t).mp h with ⟨hlt, ho, _⟩ | ⟨_, t0, h0, _⟩
    · rw [hlt, ho]; exact hmain ltid os ts hl
    · exact hmain lt o t0 h0
  · intro lt o t h htr
    rcases (hl_iff lt o t).mp h with ⟨_, _, ht⟩ | ⟨hne, t0, h0, ht⟩
    · rw [ht] at htr; exact absurd htr hdead'
    · rw [ht] at htr ⊢
      have htr0 : t0.status = .Running := by rwa [hstat_inv] at htr
      have ho_ne : o ≠ os := by
        intro heq; subst heq; exact hne (hinj lt ltid o t0 ts h0 htr0 hl hrun)
      obtain ⟨h1, h2, h3⟩ := hlive lt o t0 h0 htr0
      exact ⟨h1, h2, (hms_iff o _).mpr (Or.inr ⟨ho_ne, t0, h3, rfl⟩)⟩
  · intro lt1 lt2 o t1 t2 h1 hr1 h2 hr2
    rcases (hl_iff lt1 o t1).mp h1 with ⟨_, _, ht1⟩ | ⟨_, t01, h01, ht1⟩
    · rw [ht1] at hr1; exact absurd hr1 hdead'
    · rcases (hl_iff lt2 o t2).mp h2 with ⟨_, _, ht2⟩ | ⟨_, t02, h02, ht2⟩
      · rw [ht2] at hr2; exact absurd hr2 hdead'
      · rw [ht1] at hr1; rw [ht2] at hr2
        have hr01 : t01.status = .Running := by rwa [hstat_inv] at hr1
        have hr02 : t02.status = .Running := by rwa [hstat_inv] at hr2
        exact hinj lt1 lt2 o t01 t02 h01 hr01 h02 hr02
  · intro o t h htr
    rcases (hms_iff o t).mp h with ⟨_, ht⟩ | ⟨ho_ne, t0, h0, ht⟩
    · rw [ht] at htr; exact absurd htr hdead'
    · rw [ht] at htr ⊢
      have hr0 : t0.status = .Running := by rwa [hstat_inv] at htr
      obtain ⟨lt, hlt⟩ := hsurj o t0 h0 hr0
      have hne_lt : lt ≠ ltid := by
        intro heq; subst heq; rw [hl] at hlt; cases hlt; exact ho_ne rfl
      exact ⟨lt, (hl_iff lt o _).mpr (Or.inr ⟨hne_lt, t0, hlt, rfl⟩)⟩

theorem coupled_wakeThreads {g : GhostMtState} {ltid os : Tid} {ts parentTs : ThreadState}
    {woken : List Tid} {wokenSves : Tid → SveState}
    (hc : Coupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running)
    (_hparent_run : parentTs.status = .Running) :
    Coupled (g.wakeThreads ltid parentTs woken wokenSves) := by
  rcases hc with ⟨hmain, hlive, hinj, hsurj⟩
  have hos_eq : (g.osTid ltid).getD ltid = os := by simp [osTid, hl]
  have hbound : 1 ≤ os ∧ os < Arm64.Process.PID_MAX_LIMIT ∧ g.ms.threads os = some ts := hlive ltid os ts hl hrun
  let wakeFn : Tid → ThreadState → ThreadState := fun o wts =>
    { wts with regs := wts.regs.write 0#5 0#64, pc := wts.pc + 4#64,
               futexWait := none, exclMon := none, sve := wokenSves o }
  have hl_iff : ∀ lt o t,
      (g.wakeThreads ltid parentTs woken wokenSves).lthreads lt = some (o, t) ↔
        (lt = ltid ∧ o = os ∧ t = parentTs) ∨
        (lt ≠ ltid ∧ ∃ t0, g.lthreads lt = some (o, t0) ∧
          t = if t0.status == .Running && decide (o ∈ woken) then wakeFn o t0 else t0) := by
    intro lt o t
    unfold wakeThreads
    rw [hos_eq]
    by_cases hlt : lt = ltid
    · subst hlt
      simp only [BEq.rfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨ho, ht⟩; exact Or.inl ⟨trivial, ho.symm, ht.symm⟩
      · rintro (⟨_, rfl, rfl⟩ | ⟨hne, _⟩)
        · exact ⟨rfl, rfl⟩
        · exact absurd rfl hne
    · simp only [beq_eq_false_iff_ne.mpr hlt, Bool.false_eq_true, ↓reduceIte]
      cases h0 : g.lthreads lt with
      | none => simp [hlt]
      | some p =>
        rcases p with ⟨o0, t0⟩
        by_cases hcond : (t0.status == .Running && decide (o0 ∈ woken)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨hlt, t0, ⟨rfl, rfl⟩, by simp [hcond, wakeFn]⟩
          · rintro (⟨heq, _⟩ | ⟨_, t1, ⟨rfl, rfl⟩, rfl⟩)
            · exact absurd heq hlt
            · exact ⟨rfl, by simp [hcond, wakeFn]⟩
        · have hf : (t0.status == .Running && decide (o0 ∈ woken)) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨hlt, t0, ⟨rfl, rfl⟩, by simp [hf]⟩
          · rintro (⟨heq, _⟩ | ⟨_, t1, ⟨rfl, rfl⟩, rfl⟩)
            · exact absurd heq hlt
            · exact ⟨rfl, by simp [hf]⟩
  have hms_iff : ∀ o t,
      (g.wakeThreads ltid parentTs woken wokenSves).ms.threads o = some t ↔
        (o = os ∧ t = parentTs) ∨
        (o ≠ os ∧ ∃ t0, g.ms.threads o = some t0 ∧
          t = if o ∈ woken then wakeFn o t0 else t0) := by
    intro o t
    unfold wakeThreads
    rw [hos_eq]
    by_cases ho : o = os
    · subst ho; simp [eq_comm]
    · by_cases hw : o ∈ woken
      · simp only [beq_eq_false_iff_ne.mpr ho, Bool.false_eq_true, ↓reduceIte, hw,
          Option.map_eq_some_iff]
        constructor
        · rintro ⟨t0, h0, rfl⟩; exact Or.inr ⟨ho, t0, h0, rfl⟩
        · rintro (⟨heq, _⟩ | ⟨_, t0, h0, rfl⟩)
          · exact absurd heq ho
          · exact ⟨t0, h0, rfl⟩
      · simp [beq_eq_false_iff_ne.mpr ho, hw, ho]
  have hstat_wake : ∀ (o : Tid) (t0 : ThreadState),
      (if t0.status == .Running && decide (o ∈ woken) then wakeFn o t0 else t0).status = t0.status := by
    intro o t0; split <;> rfl
  have hstat_wake2 : ∀ (o : Tid) (t0 : ThreadState),
      (if o ∈ woken then wakeFn o t0 else t0).status = t0.status := by
    intro o t0; split <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lt o t h
    rcases (hl_iff lt o t).mp h with ⟨hlt, ho, _⟩ | ⟨_, t0, h0, _⟩
    · rw [hlt, ho]; exact hmain ltid os ts hl
    · exact hmain lt o t0 h0
  · intro lt o t h htr
    rcases (hl_iff lt o t).mp h with ⟨_, ho, ht⟩ | ⟨hne, t0, h0, ht⟩
    · rw [ho, ht]; exact ⟨hbound.1, hbound.2.1, (hms_iff os parentTs).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [ht] at htr ⊢
      have htr0 : t0.status = .Running := by rwa [hstat_wake] at htr
      have ho_ne : o ≠ os := by
        intro heq; subst heq; exact hne (hinj lt ltid o t0 ts h0 htr0 hl hrun)
      obtain ⟨h1, h2, h3⟩ := hlive lt o t0 h0 htr0
      refine ⟨h1, h2, (hms_iff o _).mpr (Or.inr ⟨ho_ne, t0, h3, ?_⟩)⟩
      have hrun_beq : (t0.status == ExecStatus.Running) = true := by
        rw [htr0]; rfl
      by_cases hw : o ∈ woken
      · simp [hrun_beq, hw]
      · simp [hrun_beq, hw]
  · intro lt1 lt2 o t1 t2 h1 hr1 h2 hr2
    rcases (hl_iff lt1 o t1).mp h1 with ⟨hlt1, ho1, _⟩ | ⟨_, t01, h01, ht1⟩
    · rw [hlt1]; rw [ho1] at h2
      rcases (hl_iff lt2 os t2).mp h2 with ⟨hlt2, _, _⟩ | ⟨_, t02, h02, ht2⟩
      · exact hlt2.symm
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_wake] at hr2
        exact (hinj lt2 ltid os t02 ts h02 hr02 hl hrun).symm
    · rw [ht1] at hr1
      have hr01 : t01.status = .Running := by rwa [hstat_wake] at hr1
      rcases (hl_iff lt2 o t2).mp h2 with ⟨hlt2, ho2, _⟩ | ⟨_, t02, h02, ht2⟩
      · rw [hlt2]; rw [ho2] at h01
        exact hinj lt1 ltid os t01 ts h01 hr01 hl hrun
      · rw [ht2] at hr2
        have hr02 : t02.status = .Running := by rwa [hstat_wake] at hr2
        exact hinj lt1 lt2 o t01 t02 h01 hr01 h02 hr02
  · intro o t h htr
    rcases (hms_iff o t).mp h with ⟨ho, ht⟩ | ⟨ho_ne, t0, h0, ht⟩
    · rw [ho, ht]; exact ⟨ltid, (hl_iff ltid os parentTs).mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · rw [ht] at htr ⊢
      have hr0 : t0.status = .Running := by rwa [hstat_wake2] at htr
      obtain ⟨lt, hlt⟩ := hsurj o t0 h0 hr0
      have hne_lt : lt ≠ ltid := by
        intro heq; subst heq; rw [hl] at hlt; cases hlt; exact ho_ne rfl
      refine ⟨lt, (hl_iff lt o _).mpr (Or.inr ⟨hne_lt, t0, hlt, ?_⟩)⟩
      have hrun_beq : (t0.status == ExecStatus.Running) = true := by
        rw [hr0]; rfl
      by_cases hw : o ∈ woken <;> simp [hrun_beq, hw]

theorem coupled_noOtherLiveThreads_iff {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    (hc : Coupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running) :
    g.ms.noOtherLiveThreads os ↔
      (∀ lt ts', lt ≠ ltid → g.threads lt = some ts' → ts'.status ≠ .Running) := by
  rcases hc with ⟨_, hlive, hinj, hsurj⟩
  constructor
  · intro hno lt ts' hne ht' hr'
    obtain ⟨o, ho⟩ := (threads_eq_some_iff g lt ts').mp ht'
    have ho_ne : o ≠ os := by
      intro heq; subst heq; exact hne (hinj lt ltid o ts' ts ho hr' hl hrun)
    exact hno o ts' ho_ne (hlive lt o ts' ho hr').2.2 hr'
  · intro hno o ts' ho_ne hm hr'
    obtain ⟨lt, hlt⟩ := hsurj o ts' hm hr'
    have hne : lt ≠ ltid := by
      intro heq; subst heq; rw [hl] at hlt; cases hlt; exact ho_ne rfl
    exact hno lt ts' hne (threads_of_lthreads hlt) hr'

end GhostMtState

/-- Multi-threaded I-cache coherency relation between `ms.shared.mem`, `ms.shared.icache`,
    `f.linux.codeMem`, and `f.rxStage`. -/
def MtIcacheRel (ms : GhostMtState) (f : MtMachineFrag) : Prop :=
  (∀ a ag, f.linux.codeMem a = some ag → 5 ≤ (ms.shared.icache a).rank) ∧
  (∀ a r, f.rxStage a = some r →
    ∃ b : BitVec 8,
      r.1 = Iris.toAgree ⟨b⟩ ∧
      ms.shared.mem.perm a = some Perm.rx ∧
      ms.shared.mem.isLazyFree a = false ∧
      ms.shared.mem.read8 a = b ∧
      r.2.val ≤ (ms.shared.icache a).rank)

theorem mtIcacheRel_unit (ms : GhostMtState) : MtIcacheRel ms {} :=
  ⟨(fun _ _ h => nomatch (show (none : Option CodeCellUR) = some _ from h)),
   (fun _ _ h => nomatch (show (none : Option RxStageUR) = some _ from h))⟩

theorem mtIcacheRel_valid {ms : GhostMtState} {f : MtMachineFrag} (h : MtIcacheRel ms f) :
    ∀ a, ✓ f.rxStage a := by
  intro a
  cases hr : f.rxStage a with
  | none => trivial
  | some r =>
    obtain ⟨b, hag, _, _, _, _⟩ := h.2 a r hr
    exact ⟨by rw [hag]; exact Iris.Agree.toAgree_valid, trivial⟩

theorem mtIcacheRel_mono_left {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtIcacheRel ms (a • b)) : MtIcacheRel ms a := by
  refine ⟨fun addr ag h1 => ?_, fun addr r h1 => ?_⟩
  · cases h2 : b.linux.codeMem addr with
    | none =>
      have htot : (a • b).linux.codeMem addr = some ag := by
        change a.linux.codeMem addr • b.linux.codeMem addr = some ag; rw [h1, h2]; rfl
      exact h.1 addr ag htot
    | some ag2 =>
      have htot : (a • b).linux.codeMem addr = some (ag • ag2) := by
        change a.linux.codeMem addr • b.linux.codeMem addr = some (ag • ag2); rw [h1, h2]; rfl
      exact h.1 addr (ag • ag2) htot
  · cases h2 : b.rxStage addr with
    | none =>
      have htot : (a • b).rxStage addr = some r := by
        change a.rxStage addr • b.rxStage addr = some r; rw [h1, h2]; rfl
      exact h.2 addr r htot
    | some r2 =>
      have htot : (a • b).rxStage addr = some (r • r2) := by
        change a.rxStage addr • b.rxStage addr = some (r • r2); rw [h1, h2]; rfl
      obtain ⟨byte, hag, hperm, hlf, hr8, hrank⟩ := h.2 addr (r • r2) htot
      have hvalid_ag : ✓ (r.1 • r2.1) := by
        have h1 : (r • r2).1 = r.1 • r2.1 := rfl
        rw [← h1, hag]; exact Iris.Agree.toAgree_valid
      have heq_ag : r.1 = r2.1 :=
        Iris.OFE.Discrete.discrete_0 ((Iris.Agree.op_invN (n := 0) hvalid_ag.validN).le (Nat.zero_le _))
      have hr1_eq : r.1 = Iris.toAgree ⟨byte⟩ := by
        calc r.1 = r.1 • r.1 := Iris.Agree.idemp.symm
          _ = r.1 • r2.1 := by rw [← heq_ag]
          _ = Iris.toAgree ⟨byte⟩ := hag
      exact ⟨byte, hr1_eq, hperm, hlf, hr8, Nat.le_trans (Nat.le_max_left r.2.val r2.2.val) hrank⟩

/-- Unified authoritative-fragment relation between `MtState` and `MtMachineFrag`.
    - For every thread `tid` whose fragment is non-empty (`f.threads tid ≠ {}`), thread `tid`
      must exist in `ms.threads` and satisfy `ThreadCpuRel` (including per-thread signal state).
    - Shared memory and process-wide Linux OS state satisfy `LinuxMemRel arm64VaSlotConfig`
      directly, with per-thread signal fields zeroed in `f.linux`.
    - Shared executable bytes and RX staging fragments satisfy `MtIcacheRel ms f` over
      `ms.shared.icache`. -/
def MtMachineRelPropOom (allowOom : Bool) (ms : GhostMtState) (f : MtMachineFrag) : Prop :=
  (∀ tid, f.threads tid ≠ {} →
    ∃ ts, ms.threads tid = some ts ∧ ThreadCpuRel ts (f.threads tid)) ∧
  SharedLinuxOnly f.linux ∧
  LinuxMemRelOom arm64VaSlotConfig allowOom ms.shared.mem ms.toLinuxOsState f.linux ∧
  MtIcacheRel ms f ∧
  ✓ f.zvaGranule ∧
  ✓ f.cacheLine ∧
  ✓ f.cpuBits

abbrev MtMachineRelProp (ms : GhostMtState) (f : MtMachineFrag) : Prop :=
  MtMachineRelPropOom false ms f

theorem mtMachineRelPropOom_unit (allowOom : Bool) (ms : GhostMtState) :
    MtMachineRelPropOom allowOom ms {} :=
  ⟨fun _ hne => absurd rfl hne,
   ⟨rfl, rfl, rfl⟩,
   linuxMemRelOom_unit arm64VaSlotConfig allowOom ms.shared.mem ms.toLinuxOsState,
   mtIcacheRel_unit ms,
   trivial,
   trivial,
   trivial⟩

theorem mtMachineRelProp_unit (ms : GhostMtState) :
    MtMachineRelProp ms {} :=
  mtMachineRelPropOom_unit false ms

theorem mtMachineRelPropOom_valid {allowOom : Bool} {ms : GhostMtState} {f : MtMachineFrag}
    (h : MtMachineRelPropOom allowOom ms f) : ✓ f := by
  refine ⟨fun tid => ?_, linuxMemRelOom_valid h.2.2.1, mtIcacheRel_valid h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  by_cases hne : f.threads tid = {}
  · rw [hne]; exact UORA.unit_valid
  · obtain ⟨_, _, htr⟩ := h.1 tid hne
    exact threadCpuRel_valid htr

theorem mtMachineRelProp_valid {ms : GhostMtState} {f : MtMachineFrag}
    (h : MtMachineRelProp ms f) : ✓ f :=
  mtMachineRelPropOom_valid h

private theorem option_op_eq_none_left {α : Type} [ORA α] {a b : Option α}
    (h : a • b = none) : a = none := by
  cases a with
  | none => rfl
  | some x => cases b <;> cases h

theorem mtMachineRelPropOom_mono_left {allowOom : Bool} {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelPropOom allowOom ms (a • b)) : MtMachineRelPropOom allowOom ms a := by
  refine ⟨fun tid hne => ?_,
    ⟨option_op_eq_none_left h.2.1.1, option_op_eq_none_left h.2.1.2.1, option_op_eq_none_left h.2.1.2.2⟩,
    linuxMemRelOom_mono_left h.2.2.1,
    mtIcacheRel_mono_left h.2.2.2.1,
    ORA.valid_op_left h.2.2.2.2.1,
    ORA.valid_op_left h.2.2.2.2.2.1,
    ORA.valid_op_left h.2.2.2.2.2.2⟩
  have hne' : (a • b).threads tid ≠ {} := by
    intro hab
    apply hne
    have hr := congrArg ThreadCpuFrag.regs hab
    have ht := congrArg ThreadCpuFrag.tpidr hab
    have hx := congrArg ThreadCpuFrag.exclBound hab
    have hsas := congrArg ThreadCpuFrag.sigAltStack hab
    have hsm := congrArg ThreadCpuFrag.sigMask hab
    have hsp := congrArg ThreadCpuFrag.sigPending hab
    have hdit := congrArg ThreadCpuFrag.dit hab
    have hexclMon := congrArg ThreadCpuFrag.exclMon hab
    have hexclMonAddr := congrArg ThreadCpuFrag.exclMonAddr hab
    have hconcExclMonAddr := congrArg ThreadCpuFrag.concExclMonAddr hab
    have hr0 : (a.threads tid).regs = none := option_op_eq_none_left hr
    have ht0 : (a.threads tid).tpidr = none := option_op_eq_none_left ht
    have hsas0 : (a.threads tid).sigAltStack = none := option_op_eq_none_left hsas
    have hsm0 : (a.threads tid).sigMask = none := option_op_eq_none_left hsm
    have hsp0 : (a.threads tid).sigPending = none := option_op_eq_none_left hsp
    have hdit0 : (a.threads tid).dit = none := option_op_eq_none_left hdit
    have hexclMon0 : (a.threads tid).exclMon = none := option_op_eq_none_left hexclMon
    have hexclMonAddr0 : (a.threads tid).exclMonAddr = none := option_op_eq_none_left hexclMonAddr
    have hconcExclMonAddr0 : (a.threads tid).concExclMonAddr = none := option_op_eq_none_left hconcExclMonAddr
    have hx0 : (a.threads tid).exclBound = ⟨none⟩ := by
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclBound] at hx
      cases ha : (a.threads tid).exclBound with
      | mk o =>
        cases o with
        | none => rfl
        | some k =>
          have hxb : ExclBound.opOpt (some k) (b.threads tid).exclBound.bound = none := by
            rw [ha] at hx
            exact congrArg ExclBound.bound hx
          cases hb : (b.threads tid).exclBound.bound <;> simp [ExclBound.opOpt, hb] at hxb
    exact ThreadCpuFrag.ext hr0 ht0 hx0 hsas0 hsm0 hsp0 hdit0 hexclMon0 hexclMonAddr0 hconcExclMonAddr0
  obtain ⟨ts, hts, htr⟩ := h.1 tid hne'
  exact ⟨ts, hts, threadCpuRel_mono htr⟩

theorem mtMachineRelProp_mono_left {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelProp ms (a • b)) : MtMachineRelProp ms a :=
  mtMachineRelPropOom_mono_left h

/-- Multi-threaded signal/rlimit state invariant: shared `rlimits = {}` and every existing thread's
    `sigPending`/`sigMask` satisfies the signal-delivery invariant. -/
def MtSigStateInv (ms : GhostMtState) : Prop :=
  ms.shared.rlimits = {} ∧
  ∀ t ts, ms.threads t = some ts →
    (ts.sigPending &&& ~~~ts.sigMask) = 0#64 ∧
    (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64

theorem mtSigStateInv_toThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hinv : MtSigStateInv ms) (hts : ms.threads tid = some ts) :
    SigStateInvCore (ms.toThreadSingle ts).os :=
  let ⟨h1, h2⟩ := hinv.2 tid ts hts
  ⟨h1, h2, hinv.1⟩

theorem mtSigStateInv_ofSingle_iff (s : State) :
    MtSigStateInv (GhostMtState.ofSingle s) ↔ SigStateInvCore s.os := by
  constructor
  · intro h
    have h1 := mtSigStateInv_toThreadSingle h (tid := mainTid) (ts := ThreadState.ofSingle s)
      (by simp [GhostMtState.threads_ofSingle])
    exact h1
  · intro ⟨h1, h2, h3⟩
    refine ⟨h3, fun t ts hts => ?_⟩
    simp only [GhostMtState.threads_ofSingle] at hts
    split at hts
    · cases hts; exact ⟨h1, h2⟩
    · cases hts

/-- Predicate asserting that every thread fragment in `m : MtMachineFrag` holds only `none` or
    `.discard` on `tpidr` (enforced by `MtMachineViewRel` in `.conc` mode). -/
def MtTpidrDiscardOnly (m : MtMachineFrag) : Prop :=
  ∀ tid, TpidrDiscardOnly (m.threads tid).tpidr

theorem mtTpidrDiscardOnly_unit : MtTpidrDiscardOnly {} :=
  fun _ => trivial

theorem mtTpidrDiscardOnly_mono_left {a b : MtMachineFrag}
    (h : MtTpidrDiscardOnly (a • b)) : MtTpidrDiscardOnly a :=
  fun tid => tpidrDiscardOnly_mono_left (h tid)

theorem mtTpidrDiscardOnly_mono_right {a b : MtMachineFrag}
    (h : MtTpidrDiscardOnly (a • b)) : MtTpidrDiscardOnly b :=
  fun tid => tpidrDiscardOnly_mono_right (h tid)

theorem mtTpidrDiscardOnly_op {a b : MtMachineFrag}
    (ha : MtTpidrDiscardOnly a) (hb : MtTpidrDiscardOnly b) : MtTpidrDiscardOnly (a • b) :=
  fun tid => tpidrDiscardOnly_op (ha tid) (hb tid)

/-- Per-thread authoritative-fragment agreement on `PSTATE.DIT` (enforced by `MtMachineViewRel`
    in `.conc` mode, alongside `MtTpidrDiscardOnly`). -/
def MtDitRel (ms : GhostMtState) (m : MtMachineFrag) : Prop :=
  ∀ tid, (m.threads tid).dit ≠ none →
    ∃ ts, ms.threads tid = some ts ∧ DfracAgreeOptRel ts.dit (m.threads tid).dit

theorem mtDitRel_unit (ms : GhostMtState) : MtDitRel ms {} :=
  fun _ h => absurd rfl h

theorem mtDitRel_mono_left {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtDitRel ms (a • b)) : MtDitRel ms a := by
  intro tid hne
  have hne' : ((a • b).threads tid).dit ≠ none := fun hab => hne (option_op_eq_none_left hab)
  obtain ⟨ts, hts, hd⟩ := h tid hne'
  exact ⟨ts, hts, dfracAgreeOptRel_mono_left hd⟩

theorem mtDitRel_mono_right {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtDitRel ms (a • b)) : MtDitRel ms b :=
  mtDitRel_mono_left (ORA.comm (x := a) (y := b) ▸ h)

theorem mtDitRel_dit_eq {ms : GhostMtState} {m : MtMachineFrag} {tid : Tid} {ts : ThreadState}
    {dq : Iris.DFrac} {d : Bool}
    (h : MtDitRel ms m) (hts : ms.threads tid = some ts)
    (hdit : (m.threads tid).dit = some (Iris.DFracAgree.mk dq ⟨d⟩)) :
    ts.dit = d := by
  obtain ⟨ts0, hts0, hd⟩ := h tid (by simp [hdit])
  rw [hts] at hts0; cases hts0
  rw [hdit] at hd
  exact (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hd.2)).symm

theorem mtDitRel_of_threads_dit_eq {ms ms' : GhostMtState} {m : MtMachineFrag}
    (h : MtDitRel ms m)
    (hdit : ∀ t ts, ms.threads t = some ts → ∃ ts', ms'.threads t = some ts' ∧ ts'.dit = ts.dit) :
    MtDitRel ms' m := by
  intro t hne
  obtain ⟨ts, hts, hd⟩ := h t hne
  obtain ⟨ts', hts', hdeq⟩ := hdit t ts hts
  exact ⟨ts', hts', hdeq.symm ▸ hd⟩

/-- Predicate asserting that an exclusive-monitor fragment carries no concrete monitor bit
    (`none` or `some (.excl ⟨none⟩)`). Enforced per-thread by `MtMachineViewRel` in `.conc`
    mode so cross-thread monitor invalidation preserves every sibling thread's ownership and
    single-threaded `StateInterp` (`mon = false`) projection is exact. -/
def ExclMonUnknownOnly : Option (Iris.Excl (DiscreteVal (Option Bool))) → Prop
  | none => True
  | some (.excl ⟨none⟩) => True
  | some (.excl ⟨some _⟩) => False
  | some .invalid => False

theorem exclMonUnknownOnly_none : ExclMonUnknownOnly none := trivial

theorem exclMonUnknownOnly_unknown : ExclMonUnknownOnly (some (.excl ⟨none⟩)) := trivial

theorem exclMonUnknownOnly_valid {x : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonUnknownOnly x) : ✓ x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl v => trivial
    | invalid => exact False.elim h

theorem exclMonUnknownOnly_exclMonOptRel (mon : Bool)
    {x : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonUnknownOnly x) : ExclMonOptRel mon x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl v =>
      rcases v with ⟨o⟩
      cases o with
      | none => trivial
      | some _ => exact False.elim h
    | invalid => exact False.elim h

theorem exclMonUnknownOnly_mono_left
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonUnknownOnly (a • b)) : ExclMonUnknownOnly a := by
  cases a with
  | none => trivial
  | some ea =>
    cases b with
    | none => exact h
    | some eb =>
      change ExclMonUnknownOnly (some Iris.Excl.invalid) at h
      exact False.elim h

theorem exclMonUnknownOnly_mono_right
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonUnknownOnly (a • b)) : ExclMonUnknownOnly b :=
  exclMonUnknownOnly_mono_left (ORA.comm (x := a) (y := b) ▸ h)

theorem exclMonUnknownOnly_op_of_valid
    {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (ha : ExclMonUnknownOnly a) (hb : ExclMonUnknownOnly b) (hv : ✓ (a • b)) :
    ExclMonUnknownOnly (a • b) := by
  cases a with
  | none => exact hb
  | some ea =>
    cases b with
    | none => exact ha
    | some eb =>
      change ✓ (some Iris.Excl.invalid) at hv
      exact False.elim hv

/-- Predicate asserting that every thread fragment in `m : MtMachineFrag` holds only `none` or
    `some (.excl ⟨none⟩)` on `exclMon` (enforced by `MtMachineViewRel` in `.conc` mode). -/
def MtExclMonUnknownOnly (m : MtMachineFrag) : Prop :=
  ∀ tid, ExclMonUnknownOnly (m.threads tid).exclMon

theorem mtExclMonUnknownOnly_unit : MtExclMonUnknownOnly {} :=
  fun _ => trivial

theorem mtExclMonUnknownOnly_mono_left {a b : MtMachineFrag}
    (h : MtExclMonUnknownOnly (a • b)) : MtExclMonUnknownOnly a :=
  fun tid => exclMonUnknownOnly_mono_left (h tid)

theorem mtExclMonUnknownOnly_mono_right {a b : MtMachineFrag}
    (h : MtExclMonUnknownOnly (a • b)) : MtExclMonUnknownOnly b :=
  fun tid => exclMonUnknownOnly_mono_right (h tid)

theorem mtExclMonUnknownOnly_op_of_valid {a b : MtMachineFrag}
    (ha : MtExclMonUnknownOnly a) (hb : MtExclMonUnknownOnly b) (hv : ✓ (a • b)) :
    MtExclMonUnknownOnly (a • b) :=
  fun tid => exclMonUnknownOnly_op_of_valid (ha tid) (hb tid) (hv.1 tid).2.2.2.2.2.2.2.1

/-- Per-thread authoritative-fragment agreement on exclusive-monitor activity
    (enforced by `MtMachineViewRel` in `.total` mode so single-thread `MachineViewRel`
    projections and embeddings are exact for both `mon = false` and `mon = true`). -/
def MtExclMonRel (ms : GhostMtState) (m : MtMachineFrag) : Prop :=
  ∀ tid ts, ms.threads tid = some ts → ExclMonOptRel ts.exclMon.isSome (m.threads tid).exclMon

theorem mtExclMonRel_unit (ms : GhostMtState) : MtExclMonRel ms {} :=
  fun _ _ _ => trivial

theorem mtExclMonRel_mono_left {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtExclMonRel ms (a • b)) : MtExclMonRel ms a :=
  fun tid ts hts => exclMonOptRel_mono_left (h tid ts hts)

theorem mtExclMonRel_mono_right {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtExclMonRel ms (a • b)) : MtExclMonRel ms b :=
  mtExclMonRel_mono_left (ORA.comm (x := a) (y := b) ▸ h)

theorem mtExclMonRel_of_unknownOnly (ms : GhostMtState) {m : MtMachineFrag}
    (h : MtExclMonUnknownOnly m) : MtExclMonRel ms m :=
  fun tid ts _ => exclMonUnknownOnly_exclMonOptRel ts.exclMon.isSome (h tid)

/-- Mode-indexed exclusive-monitor relation: `MtExclMonRel` in `.total`, overriding per-thread
    monitor bits via `mons` in `.totalMon mons`. -/
def MtModeExclMonRel (mode : ExecMode) (ms : GhostMtState) (m : MtMachineFrag) : Prop :=
  match mode with
  | .conc => True
  | .total => MtExclMonRel ms m
  | .totalMon mons =>
    ∀ tid,
      match mons.find? (fun p => p.1 == tid) with
      | some (_, b) => ExclMonOptRel b (m.threads tid).exclMon
      | none => ∀ ts, ms.threads tid = some ts → ExclMonOptRel ts.exclMon.isSome (m.threads tid).exclMon

theorem mtModeExclMonRel_mono_left {mode : ExecMode} {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtModeExclMonRel mode ms (a • b)) : MtModeExclMonRel mode ms a := by
  cases mode with
  | conc => trivial
  | total => exact mtExclMonRel_mono_left h
  | totalMon mons =>
    intro tid
    have ht := h tid
    cases hf : mons.find? (fun p => p.1 == tid) with
    | none => rw [hf] at ht; intro ts hts; exact exclMonOptRel_mono_left (ht ts hts)
    | some p => rw [hf] at ht; exact exclMonOptRel_mono_left ht

/-- Predicate asserting that an exact exclusive-monitor address fragment carries no concrete
    `(addr, size)` reservation (`none` or `some (.excl ⟨none⟩)`). -/
def ExclMonAddrUnknownOnly : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) → Prop
  | none => True
  | some (.excl ⟨none⟩) => True
  | some (.excl ⟨some _⟩) => False
  | some .invalid => False

theorem exclMonAddrUnknownOnly_exclMonAddrRel (sMon : Option (BitVec 64 × Nat))
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrUnknownOnly x) : ExclMonAddrRel sMon x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl v =>
      rcases v with ⟨o⟩
      cases o with
      | none => trivial
      | some _ => exact False.elim h
    | invalid => exact False.elim h

theorem exclMonAddrUnknownOnly_mono_left
    {a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrUnknownOnly (a • b)) : ExclMonAddrUnknownOnly a := by
  cases a with
  | none => trivial
  | some ea =>
    cases b with
    | none => exact h
    | some eb =>
      change ExclMonAddrUnknownOnly (some Iris.Excl.invalid) at h
      exact False.elim h

theorem exclMonAddrUnknownOnly_op_of_valid
    {a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (ha : ExclMonAddrUnknownOnly a) (hb : ExclMonAddrUnknownOnly b) (hv : ✓ (a • b)) :
    ExclMonAddrUnknownOnly (a • b) := by
  cases a with
  | none => exact hb
  | some ea =>
    cases b with
    | none => exact ha
    | some eb =>
      change ✓ (some Iris.Excl.invalid) at hv
      exact False.elim hv

/-- Predicate asserting that every thread fragment in `m : MtMachineFrag` holds only `none` or
    `some (.excl ⟨none⟩)` on `exclMonAddr` (enforced by `MtHwMonRel` in `.conc` mode). -/
def MtExclMonAddrUnknownOnly (m : MtMachineFrag) : Prop :=
  ∀ tid, ExclMonAddrUnknownOnly (m.threads tid).exclMonAddr

theorem mtExclMonAddrUnknownOnly_unit : MtExclMonAddrUnknownOnly {} :=
  fun _ => trivial

theorem mtExclMonAddrUnknownOnly_mono_left {a b : MtMachineFrag}
    (h : MtExclMonAddrUnknownOnly (a • b)) : MtExclMonAddrUnknownOnly a :=
  fun tid => exclMonAddrUnknownOnly_mono_left (h tid)

theorem mtExclMonAddrUnknownOnly_mono_right {a b : MtMachineFrag}
    (h : MtExclMonAddrUnknownOnly (a • b)) : MtExclMonAddrUnknownOnly b :=
  mtExclMonAddrUnknownOnly_mono_left (ORA.comm (x := a) (y := b) ▸ h)

theorem mtExclMonAddrUnknownOnly_op_of_valid {a b : MtMachineFrag}
    (ha : MtExclMonAddrUnknownOnly a) (hb : MtExclMonAddrUnknownOnly b) (hv : ✓ (a • b)) :
    MtExclMonAddrUnknownOnly (a • b) :=
  fun tid => exclMonAddrUnknownOnly_op_of_valid (ha tid) (hb tid) (hv.1 tid).2.2.2.2.2.2.2.2.1

/-- Concurrent exact-or-cleared exclusive-monitor address relation for `concExclMonAddr`:
    - `none` or `some (.excl ⟨none⟩)`: no address constraint (valid for any monitor state).
    - `some (.excl ⟨some p⟩)`: the thread's hardware monitor is either cleared (`none`) or holds
      the exact `(p.1, p.2)` reservation (preserved automatically across cross-thread store
      invalidations while forbidding any mismatched `some ⟨ea', sz'⟩`).
    - `some .invalid`: invalid. -/
def ExclMonAddrRelConc (sMon : Option ExclMonitor) :
    Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) → Prop
  | none => True
  | some (.excl ⟨none⟩) => True
  | some (.excl ⟨some p⟩) => sMon = none ∨ sMon = some ⟨p.1, p.2⟩
  | some .invalid => False

theorem exclMonAddrRelConc_valid {sMon : Option ExclMonitor}
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRelConc sMon x) : ✓ x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

theorem exclMonAddrRelConc_none_mon
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (hv : ✓ x) : ExclMonAddrRelConc none x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl v => rcases v with ⟨o⟩; cases o <;> simp [ExclMonAddrRelConc]
    | invalid => exact False.elim hv

theorem exclMonAddrRelConc_of_unknownOnly (sMon : Option ExclMonitor)
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrUnknownOnly x) : ExclMonAddrRelConc sMon x := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl v => rcases v with ⟨o⟩; cases o with | none => trivial | some _ => exact False.elim h
    | invalid => exact False.elim h

theorem exclMonAddrRelConc_of_preservedOrCleared {m1 m2 : Option ExclMonitor}
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (hm : m2 = none ∨ m2 = m1) (hr : ExclMonAddrRelConc m1 x) : ExclMonAddrRelConc m2 x := by
  rcases hm with rfl | rfl
  · exact exclMonAddrRelConc_none_mon (exclMonAddrRelConc_valid hr)
  · exact hr

theorem exclMonAddrRelConc_mono_left {sMon : Option ExclMonitor}
    {a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRelConc sMon (a • b)) : ExclMonAddrRelConc sMon a := by
  cases a with
  | none => trivial
  | some ea =>
    cases b with
    | none => exact h
    | some _ =>
      change ExclMonAddrRelConc sMon (some Iris.Excl.invalid) at h
      exact False.elim h

theorem exclMonAddrRelConc_op_of_valid {sMon : Option ExclMonitor}
    {a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (ha : ExclMonAddrRelConc sMon a) (hb : ExclMonAddrRelConc sMon b) (hv : ✓ (a • b)) :
    ExclMonAddrRelConc sMon (a • b) := by
  cases a with
  | none => exact hb
  | some ea =>
    cases b with
    | none => exact ha
    | some _ =>
      change ✓ (some Iris.Excl.invalid) at hv
      exact False.elim hv

theorem exclMonAddrRelConc_op_some_frame_none {sMon : Option ExclMonitor}
    {v : Option (BitVec 64 × Nat)}
    {bf : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrRelConc sMon (some (Iris.Excl.excl ⟨v⟩) • bf)) :
    bf = none ∧ ExclMonAddrRelConc sMon (some (Iris.Excl.excl ⟨v⟩)) := by
  cases bf with
  | none => exact ⟨rfl, h⟩
  | some _ =>
    change ExclMonAddrRelConc sMon (some Iris.Excl.invalid) at h
    exact False.elim h

/-- Mutual exclusion between `exclMonAddr` (single-thread / wildcard token carried by `atTid`)
    and `concExclMonAddr` (concurrent exact-or-cleared reservation token carried by
    `concExclMonAtFrag`) in `.conc` mode. -/
def MtExclMonAddrConcDisjoint (m : MtMachineFrag) : Prop :=
  ∀ tid, ¬ ((m.threads tid).exclMonAddr.isSome ∧ (m.threads tid).concExclMonAddr.isSome)

theorem mtExclMonAddrConcDisjoint_unit : MtExclMonAddrConcDisjoint {} :=
  fun _ ⟨h, _⟩ => by cases h

private theorem option_isSome_op_left {α : Type} [ORA α] {a b : Option α}
    (ha : a.isSome) : (a • b).isSome := by
  cases a with
  | none => cases ha
  | some x => cases b <;> rfl

theorem mtExclMonAddrConcDisjoint_mono_left {a b : MtMachineFrag}
    (h : MtExclMonAddrConcDisjoint (a • b)) : MtExclMonAddrConcDisjoint a :=
  fun tid ⟨he, hc⟩ =>
    h tid ⟨option_isSome_op_left he, option_isSome_op_left hc⟩

theorem mtExclMonAddrConcDisjoint_mono_right {a b : MtMachineFrag}
    (h : MtExclMonAddrConcDisjoint (a • b)) : MtExclMonAddrConcDisjoint b :=
  mtExclMonAddrConcDisjoint_mono_left (ORA.comm (x := a) (y := b) ▸ h)

theorem mtExclMonAddrConcDisjoint_conc_none_of_excl_some {m : MtMachineFrag} {tid : Tid}
    (h : MtExclMonAddrConcDisjoint m) (he : (m.threads tid).exclMonAddr.isSome) :
    (m.threads tid).concExclMonAddr = none := by
  cases hc : (m.threads tid).concExclMonAddr with
  | none => rfl
  | some _ => exact False.elim (h tid ⟨he, by simp [hc]⟩)

theorem mtExclMonAddrConcDisjoint_excl_none_of_conc_some {m : MtMachineFrag} {tid : Tid}
    (h : MtExclMonAddrConcDisjoint m) (hc : (m.threads tid).concExclMonAddr.isSome) :
    (m.threads tid).exclMonAddr = none := by
  cases he : (m.threads tid).exclMonAddr with
  | none => rfl
  | some _ => exact False.elim (h tid ⟨by simp [he], hc⟩)

/-- A transition `ms → ms'` preserves or clears every thread's exclusive monitor. -/
def ExclMonPreservedOrCleared (ms ms' : GhostMtState) : Prop :=
  ∀ t ts', ms'.threads t = some ts' →
    ts'.exclMon = none ∨ ∃ ts, ms.threads t = some ts ∧ ts'.exclMon = ts.exclMon

theorem exclMonPreservedOrCleared_refl (ms : GhostMtState) : ExclMonPreservedOrCleared ms ms :=
  fun _ ts hts => Or.inr ⟨ts, hts, rfl⟩

theorem exclMonPreservedOrCleared_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts)
    (hmon : newMon = none ∨ newMon = ts.exclMon) :
    ExclMonPreservedOrCleared ms (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  intro t ts' hts'
  by_cases ht : t = tid
  · subst ht
    rw [GhostMtState.threads_applyThreadSingle_self] at hts'
    cases hts'
    rcases hmon with hnone | heq
    · exact Or.inl hnone
    · exact Or.inr ⟨ts, hts, heq⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
    cases invOthers with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hts'
      exact Or.inr ⟨ts', hts', rfl⟩
    | true =>
      simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
      rcases hts' with ⟨ts0, hprev, rfl⟩
      unfold ThreadState.invalidateExclMonIfChanged
      cases hm0 : ts0.exclMon with
      | none => exact Or.inl rfl
      | some mon0 =>
        dsimp only
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨ts0, hprev, hm0.symm⟩

/-- Hardware exclusive-monitor address & immutable cache-granule relation for `MtMachineFrag`.
    In `.conc` mode, `exclMonAddr` stays `MtExclMonAddrUnknownOnly` (preserving single-thread
    `projTidMachine` soundness), `concExclMonAddr` tracks exact-or-cleared per-thread
    reservations via `ExclMonAddrRelConc` (disjoint from `exclMonAddr` at each thread), and
    in `.total`/`.totalMon` mode, `exclMonAddr` tracks `ts.exclMon` directly via `ExclMonAddrRel`.
    Process-wide `zvaGranule` and `cacheLine` tokens agree with `ms.shared.zvaGranule` and
    `ms.shared.cacheLine` in all modes. -/
def MtHwMonRel (mode : ExecMode) (ms : GhostMtState) (m : MtMachineFrag) : Prop :=
  (match mode with
   | .conc =>
     MtExclMonAddrUnknownOnly m ∧
     (∀ tid ts, ms.threads tid = some ts → ExclMonAddrRelConc ts.exclMon (m.threads tid).concExclMonAddr) ∧
     (∀ tid, ✓ (m.threads tid).concExclMonAddr) ∧
     MtExclMonAddrConcDisjoint m
   | .total | .totalMon _ =>
     (∀ tid ts, ms.threads tid = some ts →
       ExclMonAddrRel (ts.exclMon.map fun mon => (mon.addr, mon.size)) (m.threads tid).exclMonAddr) ∧
     (∀ tid, ✓ (m.threads tid).concExclMonAddr)) ∧
  (∀ ag, m.zvaGranule = some ag → ag = Iris.toAgree ⟨ms.shared.zvaGranule⟩) ∧
  (∀ ag, m.cacheLine = some ag → ag = Iris.toAgree ⟨ms.shared.cacheLine⟩) ∧
  (∀ ag, m.cpuBits = some ag → ag = Iris.toAgree ⟨cpuProfileToBits ms.shared.cpu⟩)

theorem mtHwMonRel_unit (mode : ExecMode) (ms : GhostMtState) : MtHwMonRel mode ms {} := by
  refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  cases mode with
  | conc =>
    exact ⟨mtExclMonAddrUnknownOnly_unit, fun _ _ _ => trivial, fun _ => trivial,
      mtExclMonAddrConcDisjoint_unit⟩
  | total => exact ⟨fun _ _ _ => trivial, fun _ => trivial⟩
  | totalMon _ => exact ⟨fun _ _ _ => trivial, fun _ => trivial⟩

theorem mtHwMonRel_mono_left {mode : ExecMode} {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtHwMonRel mode ms (a • b)) : MtHwMonRel mode ms a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases mode with
    | conc =>
      exact ⟨mtExclMonAddrUnknownOnly_mono_left h.1.1,
        fun tid ts hts => exclMonAddrRelConc_mono_left (h.1.2.1 tid ts hts),
        fun tid => ORA.valid_op_left (h.1.2.2.1 tid),
        mtExclMonAddrConcDisjoint_mono_left h.1.2.2.2⟩
    | total =>
      exact ⟨fun tid ts hts => exclMonAddrRel_mono_left (h.1.1 tid ts hts),
        fun tid => ORA.valid_op_left (h.1.2 tid)⟩
    | totalMon _ =>
      exact ⟨fun tid ts hts => exclMonAddrRel_mono_left (h.1.1 tid ts hts),
        fun tid => ORA.valid_op_left (h.1.2 tid)⟩
  · intro ag hag
    cases hb : b.zvaGranule with
    | none =>
      have htot : (a • b).zvaGranule = some ag := by
        change a.zvaGranule • b.zvaGranule = some ag; rw [hag, hb]; rfl
      exact h.2.1 ag htot
    | some ag2 =>
      have htot : (a • b).zvaGranule = some (ag • ag2) := by
        change a.zvaGranule • b.zvaGranule = some (ag • ag2); rw [hag, hb]; rfl
      exact agree_eq_of_op_eq_toAgree (h.2.1 (ag • ag2) htot)
  · intro ag hag
    cases hb : b.cacheLine with
    | none =>
      have htot : (a • b).cacheLine = some ag := by
        change a.cacheLine • b.cacheLine = some ag; rw [hag, hb]; rfl
      exact h.2.2.1 ag htot
    | some ag2 =>
      have htot : (a • b).cacheLine = some (ag • ag2) := by
        change a.cacheLine • b.cacheLine = some (ag • ag2); rw [hag, hb]; rfl
      exact agree_eq_of_op_eq_toAgree (h.2.2.1 (ag • ag2) htot)
  · intro ag hag
    cases hb : b.cpuBits with
    | none =>
      have htot : (a • b).cpuBits = some ag := by
        change a.cpuBits • b.cpuBits = some ag; rw [hag, hb]; rfl
      exact h.2.2.2 ag htot
    | some ag2 =>
      have htot : (a • b).cpuBits = some (ag • ag2) := by
        change a.cpuBits • b.cpuBits = some (ag • ag2); rw [hag, hb]; rfl
      exact agree_eq_of_op_eq_toAgree (h.2.2.2 (ag • ag2) htot)

theorem mtHwMonRel_mono_right {mode : ExecMode} {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtHwMonRel mode ms (a • b)) : MtHwMonRel mode ms b :=
  mtHwMonRel_mono_left (ORA.comm (x := a) (y := b) ▸ h)

theorem mtHwMonRel_conc_op_of_valid {ms : GhostMtState} {a b : MtMachineFrag}
    (ha : MtHwMonRel .conc ms a) (hb : MtHwMonRel .conc ms b) (hv : ✓ (a • b))
    (hdisj : MtExclMonAddrConcDisjoint (a • b)) :
    MtHwMonRel .conc ms (a • b) := by
  refine ⟨⟨mtExclMonAddrUnknownOnly_op_of_valid ha.1.1 hb.1.1 hv,
    fun tid ts hts => exclMonAddrRelConc_op_of_valid (ha.1.2.1 tid ts hts) (hb.1.2.1 tid ts hts)
      (hv.1 tid).2.2.2.2.2.2.2.2.2,
    fun tid => (hv.1 tid).2.2.2.2.2.2.2.2.2, hdisj⟩, ?_, ?_, ?_⟩
  · intro ag hag
    change a.zvaGranule • b.zvaGranule = some ag at hag
    cases h1 : a.zvaGranule <;> cases h2 : b.zvaGranule <;> rw [h1, h2] at hag
    · cases hag
    · injection hag with h; subst h; exact hb.2.1 _ h2
    · injection hag with h; subst h; exact ha.2.1 _ h1
    · injection hag with h; subst h
      rw [ha.2.1 _ h1, hb.2.1 _ h2]; exact Iris.Agree.idemp
  · intro ag hag
    change a.cacheLine • b.cacheLine = some ag at hag
    cases h1 : a.cacheLine <;> cases h2 : b.cacheLine <;> rw [h1, h2] at hag
    · cases hag
    · injection hag with h; subst h; exact hb.2.2.1 _ h2
    · injection hag with h; subst h; exact ha.2.2.1 _ h1
    · injection hag with h; subst h
      rw [ha.2.2.1 _ h1, hb.2.2.1 _ h2]; exact Iris.Agree.idemp
  · intro ag hag
    change a.cpuBits • b.cpuBits = some ag at hag
    cases h1 : a.cpuBits <;> cases h2 : b.cpuBits <;> rw [h1, h2] at hag
    · cases hag
    · injection hag with h; subst h; exact hb.2.2.2 _ h2
    · injection hag with h; subst h; exact ha.2.2.2 _ h1
    · injection hag with h; subst h
      rw [ha.2.2.2 _ h1, hb.2.2.2 _ h2]; exact Iris.Agree.idemp

/-- Multi-threaded SVE `MOVPRFX` state invariant: no existing thread has a pending `MOVPRFX`
    prefix (matching `arm64LinuxCpuView.stateInv`). -/
def MtMovprfxInv (ms : GhostMtState) : Prop :=
  ∀ t ts, ms.threads t = some ts → ts.sve.pendingMovprfx = none

theorem mtMovprfxInv_toThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hmov : MtMovprfxInv ms) (hts : ms.threads tid = some ts) :
    (ms.toThreadSingle ts).sve.pendingMovprfx = none :=
  hmov tid ts hts

theorem mtMovprfxInv_ofSingle_iff (s : State) :
    MtMovprfxInv (GhostMtState.ofSingle s) ↔ s.sve.pendingMovprfx = none := by
  constructor
  · intro h
    exact h mainTid (ThreadState.ofSingle s) (by simp [GhostMtState.threads_ofSingle])
  · intro h t ts hts
    simp only [GhostMtState.threads_ofSingle] at hts
    split at hts
    · cases hts; exact h
    · cases hts

theorem mtMovprfxInv_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hmov : MtMovprfxInv ms)
    (hmov_eq : s'.sve.pendingMovprfx = none) :
    MtMovprfxInv (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  intro t ts_t hts_t
  by_cases ht : t = tid
  · subst ht
    rw [GhostMtState.threads_applyThreadSingle_self] at hts_t
    cases hts_t
    exact hmov_eq
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts_t
    cases invOthers with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hts_t
      exact hmov t ts_t hts_t
    | true =>
      simp only [↓reduceIte, Option.map_eq_some_iff] at hts_t
      rcases hts_t with ⟨ts_old, hprev, rfl⟩
      exact hmov t ts_old hprev

theorem mtMovprfxInv_setThread {ms : GhostMtState} {tid : Tid} {ts' : ThreadState}
    (hmov : MtMovprfxInv ms) (hmov_ts : ts'.sve.pendingMovprfx = none) :
    MtMovprfxInv (ms.setThread tid ts') := by
  intro t ts_t hts_t
  simp only [GhostMtState.threads_setThread] at hts_t
  split at hts_t
  · cases hts_t; exact hmov_ts
  · exact hmov t ts_t hts_t

/-- Canonical initial empty `GhostMtState` used to witness `rel_unit` for `MtMachineViewRel`. -/
def initMtState : GhostMtState := GhostMtState.ofSingle arm64LinuxCpuView.initState

/-- Multi-threaded FPCR state invariant: every existing thread has default `fpcr = 0#32`
    (matching `arm64LinuxCpuView.stateInv`). -/
def MtFpcrInv (ms : GhostMtState) : Prop :=
  ∀ t ts, ms.threads t = some ts → ts.fpcr = 0#32

theorem mtFpcrInv_toThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hfpcr : MtFpcrInv ms) (hts : ms.threads tid = some ts) :
    (ms.toThreadSingle ts).fpcr = 0#32 :=
  hfpcr tid ts hts

theorem mtFpcrInv_ofSingle_iff (s : State) :
    MtFpcrInv (GhostMtState.ofSingle s) ↔ s.fpcr = 0#32 := by
  constructor
  · intro h
    exact h mainTid (ThreadState.ofSingle s) (by simp [GhostMtState.threads_ofSingle])
  · intro h t ts hts
    simp only [GhostMtState.threads_ofSingle] at hts
    split at hts
    · cases hts; exact h
    · cases hts

theorem mtFpcrInv_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hfpcr : MtFpcrInv ms)
    (hfpcr_eq : s'.fpcr = ts.fpcr) :
    MtFpcrInv (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  intro t ts_t hts_t
  by_cases ht : t = tid
  · subst ht
    rw [GhostMtState.threads_applyThreadSingle_self] at hts_t
    cases hts_t
    exact hfpcr_eq.trans (hfpcr t ts hts)
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts_t
    cases invOthers with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hts_t
      exact hfpcr t ts_t hts_t
    | true =>
      simp only [↓reduceIte, Option.map_eq_some_iff] at hts_t
      rcases hts_t with ⟨ts_old, hprev, rfl⟩
      exact hfpcr t ts_old hprev

theorem mtFpcrInv_setThread {ms : GhostMtState} {tid : Tid} {ts' : ThreadState}
    (hfpcr : MtFpcrInv ms) (hfpcr_ts : ts'.fpcr = 0#32) :
    MtFpcrInv (ms.setThread tid ts') := by
  intro t ts_t hts_t
  simp only [GhostMtState.threads_setThread] at hts_t
  split at hts_t
  · cases hts_t; exact hfpcr_ts
  · exact hfpcr t ts_t hts_t

/-- Authoritative-fragment `Iris.ViewRel` for the unified multi-threaded AArch64 machine.
    Tagged with `ExecMode`: `.total`/`.totalMon` allows `.own` on `tpidr` (for `step_msr_tpidr` and
    legacy single-thread adequacy), enforces `MtModeExclMonRel` and exact `ExclMonAddrRel`, and
    leaves `PSTATE.DIT` tracking to `StopTraceUR`, while `.conc` enforces `MtTpidrDiscardOnly`,
    `MtDitRel`, `MtExclMonUnknownOnly`, and `MtExclMonAddrUnknownOnly` for concurrent execution. -/
def MtMachineViewRel : Iris.ViewRel (DiscreteVal (ExecMode × Bool × GhostMtState)) MtMachineFrag :=
  fun _ st f =>
    UserVaMapped st.val.2.2.shared.mem ∧
    MtSigStateInv st.val.2.2 ∧
    MtMachineRelPropOom st.val.2.1 st.val.2.2 f ∧
    (st.val.1 = .conc → MtTpidrDiscardOnly f ∧ MtDitRel st.val.2.2 f ∧ MtExclMonUnknownOnly f) ∧
    ((match st.val.1 with | .conc => False | _ => True) → MtModeExclMonRel st.val.1 st.val.2.2 f) ∧
    MtFpcrInv st.val.2.2 ∧
    MtMovprfxInv st.val.2.2 ∧
    MtHwMonRel st.val.1 st.val.2.2 f

instance instIsViewRelMtMachine : Iris.IsViewRel MtMachineViewRel :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      exact ⟨hrel.1, hrel.2.1, mtMachineRelPropOom_mono_left hrel.2.2.1,
        fun hc => ⟨mtTpidrDiscardOnly_mono_left (hrel.2.2.2.1 hc).1,
                   mtDitRel_mono_left (hrel.2.2.2.1 hc).2.1,
                   mtExclMonUnknownOnly_mono_left (hrel.2.2.2.1 hc).2.2⟩,
        fun ht => mtModeExclMonRel_mono_left (hrel.2.2.2.2.1 ht),
        hrel.2.2.2.2.2.1,
        hrel.2.2.2.2.2.2.1,
        mtHwMonRel_mono_left hrel.2.2.2.2.2.2.2⟩)
    (rel_validN := fun _ _ _ hrel => (mtMachineRelPropOom_valid hrel.2.2.1).validN)
    (rel_unit := fun _ =>
      ⟨⟨(.conc, false, initMtState)⟩, arm64LinuxCpuView.initState_va,
       (mtSigStateInv_ofSingle_iff _).mpr ⟨rfl, rfl, rfl⟩,
       mtMachineRelProp_unit initMtState,
       fun _ => ⟨mtTpidrDiscardOnly_unit, mtDitRel_unit initMtState, mtExclMonUnknownOnly_unit⟩,
       (fun ht => nomatch ht),
       (mtFpcrInv_ofSingle_iff arm64LinuxCpuView.initState).mpr rfl,
       (mtMovprfxInv_ofSingle_iff arm64LinuxCpuView.initState).mpr rfl,
       mtHwMonRel_unit .conc initMtState⟩)

instance instIsViewRelDiscreteMtMachine : Iris.IsViewRelDiscrete MtMachineViewRel where
  discrete _ _ _ h := h

/-- Unified authoritative-fragment multi-threaded AArch64 machine camera. -/
abbrev MtMachineUR := Iris.View MtMachineViewRel

/-! ## 4. Exact Adjunction Between Single-Thread `MachineFrag` and `MtMachineFrag` -/

/-- Extract the per-thread CPU and per-thread signal fields of a single-threaded `MachineFrag`. -/
def toThreadCpu (f : MachineFrag) : ThreadCpuFrag where
  regs := f.regs
  tpidr := f.tpidr
  exclBound := f.exclBound
  sigAltStack := f.os.sigAltStack
  sigMask := f.os.sigMask
  sigPending := f.os.sigPending
  exclMon := f.exclMon
  exclMonAddr := f.hwMon.exclMonAddr

/-- Extract only the process-wide shared memory and Linux OS fields of `f`, clearing per-thread
    signal fields (`sigAltStack`, `sigMask`, `sigPending`). -/
def toLinuxShared (f : MachineFrag) : LinuxMemFrag :=
  let l := toLinux f
  { l with os := { l.os with sigAltStack := none, sigMask := none, sigPending := none } }

@[simp] theorem toLinuxShared_sharedOnly (f : MachineFrag) : SharedLinuxOnly (toLinuxShared f) :=
  ⟨rfl, rfl, rfl⟩

/-- Embed a single-threaded `MachineFrag` into `MtMachineFrag` at thread `tid`
    (placing CPU and per-thread signal fields at `tid`, process-wide fields in `linux`,
    and RX I-cache staging + cache-granule tokens in shared fields). -/
def atTid (tid : Tid) (f : MachineFrag) : MtMachineFrag where
  threads := fun t => if t == tid then toThreadCpu f else {}
  linux := toLinuxShared f
  rxStage := f.rxStage
  zvaGranule := f.hwMon.zvaGranule
  cacheLine := f.hwMon.cacheLine
  cpuBits := f.hwMon.cpuBits

/-- Project an `MtMachineFrag` onto thread `tid`, producing a single-threaded `MachineFrag`. -/
def projectTid (tid : Tid) (m : MtMachineFrag) : MachineFrag :=
  let tf := m.threads tid
  let base := ofLinux m.linux
  { base with
    regs := tf.regs
    tpidr := tf.tpidr
    exclBound := tf.exclBound
    os := { base.os with
      sigAltStack := tf.sigAltStack
      sigMask := tf.sigMask
      sigPending := tf.sigPending }
    exclMon := tf.exclMon
    rxStage := m.rxStage
    hwMon := {
      exclMonAddr := tf.exclMonAddr
      zvaGranule := m.zvaGranule
      cacheLine := m.cacheLine
      cpuBits := m.cpuBits } }

/-- Strip thread `tid`'s `MachineFrag`-projected CPU fields and all shared Linux/RX-stage resources,
    preserving sibling threads `t ≠ tid` and thread `tid`'s `.conc`-only `dit` and
    `concExclMonAddr` fragments (not present in single-threaded `MachineFrag`). -/
def otherThreadsFrag (tid : Tid) (m : MtMachineFrag) : MtMachineFrag where
  threads := fun t => if t == tid then
    { dit := (m.threads t).dit, concExclMonAddr := (m.threads t).concExclMonAddr }
    else m.threads t
  linux := {}
  rxStage := fun _ => none
  zvaGranule := none
  cacheLine := none
  cpuBits := none

/-- Concurrent exact-or-cleared exclusive-monitor reservation token for thread `tid` at `(ea, sz)`:
    holds exclusive wildcard `exclMon`, empty `exclMonAddr` (so `projectTid` never exposes a
    concrete address into `MachineUR`), and `concExclMonAddr = some (.excl ⟨some (ea, sz)⟩)`.
    Combined with `atTid tid (fragRegsRaw rb)`, this is the `.conc`-mode analogue of
    `atTid tid (fragRegsExclAt rb ea sz)`. -/
def concExclMonAtFrag (tid : Tid) (ea : BitVec 64) (sz : Nat) : MtMachineFrag where
  threads := fun t => if t == tid then
    { exclMon := some (.excl ⟨none⟩)
      exclMonAddr := none
      concExclMonAddr := some (.excl ⟨some (ea, sz)⟩) }
    else {}
  linux := {}

theorem concExclMonAtFrag_dit_none (tid : Tid) (ea : BitVec 64) (sz : Nat) (t : Tid) :
    ((concExclMonAtFrag tid ea sz).threads t).dit = none := by
  dsimp only [concExclMonAtFrag]; split <;> rfl

theorem mtTpidrDiscardOnly_concExclMonAtFrag (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    MtTpidrDiscardOnly (concExclMonAtFrag tid ea sz) := by
  intro t; dsimp only [concExclMonAtFrag]; split <;> trivial

theorem mtExclMonUnknownOnly_concExclMonAtFrag (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    MtExclMonUnknownOnly (concExclMonAtFrag tid ea sz) := by
  intro t; dsimp only [concExclMonAtFrag]; split <;> trivial

theorem mtExclMonAddrUnknownOnly_concExclMonAtFrag (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    MtExclMonAddrUnknownOnly (concExclMonAtFrag tid ea sz) := by
  intro t; dsimp only [concExclMonAtFrag]; split <;> trivial

theorem mtDitRel_concExclMonAtFrag (ms : GhostMtState) (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    MtDitRel ms (concExclMonAtFrag tid ea sz) := by
  intro t hne; exact absurd (concExclMonAtFrag_dit_none tid ea sz t) hne

@[simp] theorem projectTid_concExclMonAtFrag (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    projectTid tid (concExclMonAtFrag tid ea sz) = { ({} : MachineFrag) with exclMon := some (.excl ⟨none⟩) } := by
  apply MachineFragCore.ext <;> simp [projectTid, concExclMonAtFrag, ofLinux, ofLinuxCore] <;> rfl

/-- Embed a per-thread `PSTATE.DIT` fragment at thread `tid`. -/
def ditFragAt (tid : Tid) (dq : Iris.DFrac) (d : Bool) : MtMachineFrag where
  threads := fun t => if t == tid then ThreadCpuFrag.ditFrag dq d else {}
  linux := {}

theorem ditFragAt_op (tid : Tid) (dq1 dq2 : Iris.DFrac) (d : Bool) :
    ditFragAt tid (dq1 • dq2) d = ditFragAt tid dq1 d • ditFragAt tid dq2 d := by
  apply MtMachineFrag.ext
  · funext t
    simp only [ditFragAt, MtMachineFrag.op_threads]
    split
    · exact ThreadCpuFrag.ditFrag_op dq1 dq2 d
    · exact (UORA.unit_left_id (α := ThreadCpuFrag)).symm
  · exact (UORA.unit_left_id (α := LinuxMemFrag)).symm
  · rfl
  · rfl
  · rfl
  · rfl

instance ditFragAt_coreId (tid : Tid) (d : Bool) : CoreId (ditFragAt tid .discard d) := by
  refine ⟨congrArg some (MtMachineFrag.ext ?_ rfl)⟩
  funext t
  change ORA.core (if t == tid then ThreadCpuFrag.ditFrag .discard d else {}) =
    if t == tid then ThreadCpuFrag.ditFrag .discard d else {}
  split
  · exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
  · exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl

theorem mtTpidrDiscardOnly_ditFragAt (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    MtTpidrDiscardOnly (ditFragAt tid dq d) := by
  intro t
  dsimp only [ditFragAt]
  split <;> trivial

theorem mtTpidrDiscardOnly_atTid_iff (tid : Tid) (f : MachineFrag) :
    MtTpidrDiscardOnly (atTid tid f) ↔ TpidrDiscardOnly f.tpidr := by
  constructor
  · intro h
    simpa [atTid, toThreadCpu] using h tid
  · intro h t
    by_cases ht : t = tid
    · subst ht; simpa [atTid, toThreadCpu] using h
    · simp [atTid, ht, TpidrDiscardOnly]

theorem mtExclMonUnknownOnly_ditFragAt (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    MtExclMonUnknownOnly (ditFragAt tid dq d) := by
  intro t
  dsimp only [ditFragAt]
  split <;> trivial

theorem mtExclMonUnknownOnly_atTid_iff (tid : Tid) (f : MachineFrag) :
    MtExclMonUnknownOnly (atTid tid f) ↔ ExclMonUnknownOnly f.exclMon := by
  constructor
  · intro h
    simpa [atTid, toThreadCpu] using h tid
  · intro h t
    by_cases ht : t = tid
    · subst ht; simpa [atTid, toThreadCpu] using h
    · simp [atTid, ht, ExclMonUnknownOnly]

theorem mtExclMonAddrUnknownOnly_ditFragAt (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    MtExclMonAddrUnknownOnly (ditFragAt tid dq d) := by
  intro t
  dsimp only [ditFragAt]
  split <;> trivial

theorem mtExclMonAddrUnknownOnly_atTid_iff (tid : Tid) (f : MachineFrag) :
    MtExclMonAddrUnknownOnly (atTid tid f) ↔ ExclMonAddrUnknownOnly f.hwMon.exclMonAddr := by
  constructor
  · intro h
    simpa [atTid, toThreadCpu] using h tid
  · intro h t
    by_cases ht : t = tid
    · subst ht; simpa [atTid, toThreadCpu] using h
    · simp [atTid, ht, ExclMonAddrUnknownOnly]

theorem mtHwMonRel_conc_atTid_of_empty (ms : GhostMtState) (tid : Tid) {f : MachineFrag}
    (hhw : f.hwMon = {} := by rfl) :
    MtHwMonRel .conc ms (atTid tid f) := by
  refine ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff tid f).mpr (by simp [hhw, ExclMonAddrUnknownOnly]),
    fun t _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun t => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
    fun t ⟨_, hc⟩ => by dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩, ?_, ?_, ?_⟩
  · intro ag hag; simp [atTid, hhw] at hag
  · intro ag hag; simp [atTid, hhw] at hag
  · intro ag hag; simp [atTid, hhw] at hag

theorem mtHwMonRel_conc_of_shared_eq {ms ms' : GhostMtState} {m : MtMachineFrag}
    (hz : ms'.shared.zvaGranule = ms.shared.zvaGranule)
    (hc : ms'.shared.cacheLine = ms.shared.cacheLine)
    (hmon : ExclMonPreservedOrCleared ms ms')
    (h : MtHwMonRel .conc ms m)
    (hcpu : ms'.shared.cpu = ms.shared.cpu := by rfl) :
    MtHwMonRel .conc ms' m := by
  refine ⟨⟨h.1.1, fun t ts' hts' => ?_, h.1.2.2.1, h.1.2.2.2⟩,
    fun ag hag => by rw [hz]; exact h.2.1 ag hag,
    fun ag hag => by rw [hc]; exact h.2.2.1 ag hag,
    fun ag hag => by rw [hcpu]; exact h.2.2.2 ag hag⟩
  rcases hmon t ts' hts' with hnone | ⟨ts, hts, heq⟩
  · rw [hnone]; exact exclMonAddrRelConc_none_mon (h.1.2.2.1 t)
  · rw [heq]; exact h.1.2.1 t ts hts

/-- Preserve `MtHwMonRel .conc` across a fragment swap `f ⇝ f'` that preserves every thread's
    `exclMonAddr` and `concExclMonAddr` as well as `zvaGranule`/`cacheLine`/`cpuBits`, whenever every
    thread's `exclMon` is preserved or cleared (`ExclMonPreservedOrCleared ms ms'`). -/
theorem mtHwMonRel_conc_preserved_swap {ms ms' : GhostMtState} {f f' bf : MtMachineFrag}
    (haddr : ∀ t, (f'.threads t).exclMonAddr = (f.threads t).exclMonAddr)
    (hconc : ∀ t, (f'.threads t).concExclMonAddr = (f.threads t).concExclMonAddr)
    (hzf : f'.zvaGranule = f.zvaGranule) (hcf : f'.cacheLine = f.cacheLine)
    (hz : ms'.shared.zvaGranule = ms.shared.zvaGranule)
    (hc : ms'.shared.cacheLine = ms.shared.cacheLine)
    (hmon : ExclMonPreservedOrCleared ms ms')
    (h : MtHwMonRel .conc ms (f • bf))
    (hcpuf : f'.cpuBits = f.cpuBits := by rfl)
    (hcpu : ms'.shared.cpu = ms.shared.cpu := by rfl) :
    MtHwMonRel .conc ms' (f' • bf) := by
  have heq_addr : ∀ t, ((f' • bf).threads t).exclMonAddr = ((f • bf).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, haddr t]
  have heq_conc : ∀ t, ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hconc t]
  refine ⟨⟨fun t => by rw [heq_addr t]; exact h.1.1 t,
    fun t ts' hts' => by
      rw [heq_conc t]
      rcases hmon t ts' hts' with hnone | ⟨ts, hts, heq⟩
      · rw [hnone]; exact exclMonAddrRelConc_none_mon (h.1.2.2.1 t)
      · rw [heq]; exact h.1.2.1 t ts hts,
    fun t => by rw [heq_conc t]; exact h.1.2.2.1 t,
    fun t => by rw [heq_addr t, heq_conc t]; exact h.1.2.2.2 t⟩,
    fun ag hag => by
      have hag' : (f • bf).zvaGranule = some ag := by
        simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
      rw [hz]; exact h.2.1 ag hag',
    fun ag hag => by
      have hag' : (f • bf).cacheLine = some ag := by
        simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
      rw [hc]; exact h.2.2.1 ag hag',
    fun ag hag => by
      have hag' : (f • bf).cpuBits = some ag := by
        simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
      rw [hcpu]; exact h.2.2.2 ag hag'⟩

/-- Preserve `MtHwMonRel .conc` when setting thread `tid`'s exclusive monitor to `some ⟨ea, sz⟩`
    (e.g. `LDXR*`) and upgrading `(f.threads tid).exclMonAddr = some (.excl ⟨none⟩)` to
    `concExclMonAtFrag tid ea sz` (`exclMonAddr = none`, `concExclMonAddr = some (.excl ⟨some (ea, sz)⟩)`). -/
theorem mtHwMonRel_conc_set_concExclMonAt {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {ea : BitVec 64} {sz : Nat} {invOthers : Bool}
    {f f' bf : MtMachineFrag}
    (hf_tid_excl : (f.threads tid).exclMonAddr = some (.excl ⟨none⟩))
    (hf'_tid_excl : (f'.threads tid).exclMonAddr = none)
    (hf'_tid_conc : (f'.threads tid).concExclMonAddr = some (.excl ⟨some (ea, sz)⟩))
    (hother_excl : ∀ t, t ≠ tid → (f'.threads t).exclMonAddr = (f.threads t).exclMonAddr)
    (hother_conc : ∀ t, t ≠ tid → (f'.threads t).concExclMonAddr = (f.threads t).concExclMonAddr)
    (hzf : f'.zvaGranule = f.zvaGranule) (hcf : f'.cacheLine = f.cacheLine)
    (hz : s'.zvaGranule = ms.shared.zvaGranule) (hc : s'.cacheLine = ms.shared.cacheLine)
    (h : MtHwMonRel .conc ms (f • bf))
    (hcpuf : f'.cpuBits = f.cpuBits := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' (some ⟨ea, sz⟩) invOthers) (f' • bf) := by
  have hbf_excl : (bf.threads tid).exclMonAddr = none := by
    have hu := h.1.1 tid
    simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hf_tid_excl] at hu
    cases hbe : (bf.threads tid).exclMonAddr with
    | none => rfl
    | some _ => rw [hbe] at hu; exact False.elim hu
  have hbf_conc : (bf.threads tid).concExclMonAddr = none := by
    have hdisj := mtExclMonAddrConcDisjoint_conc_none_of_excl_some h.1.2.2.2 (tid := tid) (by
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hf_tid_excl, hbf_excl]; rfl)
    simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr] at hdisj
    exact option_op_eq_none_left (ORA.comm.trans hdisj)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hf'_tid_excl, hbf_excl]
      trivial
    · have heq : ((f' • bf).threads t).exclMonAddr = ((f • bf).threads t).exclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hother_excl t ht]
      rw [heq]; exact h.1.1 t
  · intro t ts' hts'
    by_cases ht : t = tid
    · subst ht
      have hts_mon : ts'.exclMon = some ⟨ea, sz⟩ := by
        rw [GhostMtState.threads_applyThreadSingle_self] at hts'
        cases hts'; rfl
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf'_tid_conc, hbf_conc]
      exact Or.inr hts_mon
    · have heq : ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hother_conc t ht]
      rw [heq]
      rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact h.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, rfl⟩
        unfold ThreadState.invalidateExclMonIfChanged
        cases hm0 : ts0.exclMon with
        | none =>
          have hr := h.1.2.1 t ts0 hprev
          rw [hm0] at hr; exact hr
        | some mon0 =>
          dsimp only
          split
          · exact exclMonAddrRelConc_none_mon (h.1.2.2.1 t)
          · have hr := h.1.2.1 t ts0 hprev
            rw [hm0] at hr; exact hr
  · intro t
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf'_tid_conc, hbf_conc]
      trivial
    · have heq : ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hother_conc t ht]
      rw [heq]; exact h.1.2.2.1 t
  · intro t
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hf'_tid_excl, hbf_excl]
      intro ⟨h1, _⟩; cases h1
    · have heq1 : ((f' • bf).threads t).exclMonAddr = ((f • bf).threads t).exclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hother_excl t ht]
      have heq2 : ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hother_conc t ht]
      rw [heq1, heq2]; exact h.1.2.2.2 t
  · intro ag hag
    have hag' : (f • bf).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    change ag = Iris.toAgree ⟨s'.zvaGranule⟩
    rw [hz]; exact h.2.1 ag hag'
  · intro ag hag
    have hag' : (f • bf).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    change ag = Iris.toAgree ⟨s'.cacheLine⟩
    rw [hc]; exact h.2.2.1 ag hag'
  · intro ag hag
    have hag' : (f • bf).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    change ag = Iris.toAgree ⟨cpuProfileToBits s'.cpu⟩
    rw [hcpu]; exact h.2.2.2 ag hag'

/-- Preserve `MtHwMonRel .conc` when clearing thread `tid`'s exclusive monitor (`newMon = none`,
    e.g. `STXR*`) and downgrading `concExclMonAtFrag tid ea sz` back to wildcard `exclMonAddr =
    some (.excl ⟨none⟩)` (`concExclMonAddr = none`). -/
theorem mtHwMonRel_conc_clear_concExclMonAt {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {ea : BitVec 64} {sz : Nat} {invOthers : Bool}
    {f f' bf : MtMachineFrag}
    (hf_tid_conc : (f.threads tid).concExclMonAddr = some (.excl ⟨some (ea, sz)⟩))
    (hf'_tid_excl : (f'.threads tid).exclMonAddr = some (.excl ⟨none⟩))
    (hf'_tid_conc : (f'.threads tid).concExclMonAddr = none)
    (hother_excl : ∀ t, t ≠ tid → (f'.threads t).exclMonAddr = (f.threads t).exclMonAddr)
    (hother_conc : ∀ t, t ≠ tid → (f'.threads t).concExclMonAddr = (f.threads t).concExclMonAddr)
    (hzf : f'.zvaGranule = f.zvaGranule) (hcf : f'.cacheLine = f.cacheLine)
    (hz : s'.zvaGranule = ms.shared.zvaGranule) (hc : s'.cacheLine = ms.shared.cacheLine)
    (h : MtHwMonRel .conc ms (f • bf))
    (hcpuf : f'.cpuBits = f.cpuBits := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' none invOthers) (f' • bf) := by
  have hbf_conc : (bf.threads tid).concExclMonAddr = none := by
    have hv := h.1.2.2.1 tid
    simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf_tid_conc] at hv
    cases hbc : (bf.threads tid).concExclMonAddr with
    | none => rfl
    | some _ => rw [hbc] at hv; exact False.elim hv
  have hbf_excl : (bf.threads tid).exclMonAddr = none := by
    have hdisj := mtExclMonAddrConcDisjoint_excl_none_of_conc_some h.1.2.2.2 (tid := tid) (by
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf_tid_conc, hbf_conc]; rfl)
    simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr] at hdisj
    exact option_op_eq_none_left (ORA.comm.trans hdisj)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hf'_tid_excl, hbf_excl]
      trivial
    · have heq : ((f' • bf).threads t).exclMonAddr = ((f • bf).threads t).exclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hother_excl t ht]
      rw [heq]; exact h.1.1 t
  · intro t ts' hts'
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf'_tid_conc, hbf_conc]
      trivial
    · have heq : ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hother_conc t ht]
      rw [heq]
      rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact h.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        rcases hts' with ⟨ts0, hprev, rfl⟩
        unfold ThreadState.invalidateExclMonIfChanged
        cases hm0 : ts0.exclMon with
        | none =>
          have hr := h.1.2.1 t ts0 hprev
          rw [hm0] at hr; exact hr
        | some mon0 =>
          dsimp only
          split
          · exact exclMonAddrRelConc_none_mon (h.1.2.2.1 t)
          · have hr := h.1.2.1 t ts0 hprev
            rw [hm0] at hr; exact hr
  · intro t
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf'_tid_conc, hbf_conc]
      trivial
    · have heq : ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hother_conc t ht]
      rw [heq]; exact h.1.2.2.1 t
  · intro t
    by_cases ht : t = tid
    · subst ht
      simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hf'_tid_conc, hbf_conc]
      intro ⟨_, h2⟩; cases h2
    · have heq1 : ((f' • bf).threads t).exclMonAddr = ((f • bf).threads t).exclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr, hother_excl t ht]
      have heq2 : ((f' • bf).threads t).concExclMonAddr = ((f • bf).threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_concExclMonAddr, hother_conc t ht]
      rw [heq1, heq2]; exact h.1.2.2.2 t
  · intro ag hag
    have hag' : (f • bf).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    change ag = Iris.toAgree ⟨s'.zvaGranule⟩
    rw [hz]; exact h.2.1 ag hag'
  · intro ag hag
    have hag' : (f • bf).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    change ag = Iris.toAgree ⟨s'.cacheLine⟩
    rw [hc]; exact h.2.2.1 ag hag'
  · intro ag hag
    have hag' : (f • bf).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    change ag = Iris.toAgree ⟨cpuProfileToBits s'.cpu⟩
    rw [hcpu]; exact h.2.2.2 ag hag'

@[simp] theorem atTid_unit (tid : Tid) : atTid tid ({} : MachineFrag) = {} := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    have hcpu : toThreadCpu ({} : MachineFrag) = {} := rfl
    simp [hcpu]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

@[simp] theorem atTid_op (tid : Tid) (a b : MachineFrag) :
    atTid tid (a • b) = atTid tid a • atTid tid b := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid, MtMachineFrag.op_threads]
    split
    · rfl
    · exact (UORA.unit_left_id (α := ThreadCpuFrag)).symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

@[simp] theorem atTid_core (tid : Tid) (f : MachineFrag) :
    atTid tid (ORA.core f) = ORA.core (atTid tid f) := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    change (if t == tid then toThreadCpu (ORA.core f) else {}) =
      ORA.core (if t == tid then toThreadCpu f else {})
    split
    · rfl
    · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

@[simp] theorem atTid_ofLinux_shared (tid1 tid2 : Tid) (l : LinuxMemFrag) (h : SharedLinuxOnly l) :
    atTid tid1 (ofLinux l) = atTid tid2 (ofLinux l) := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    have hcpu : toThreadCpu (ofLinux l) = {} := ThreadCpuFrag.ext rfl rfl rfl h.1 h.2.1 h.2.2 rfl rfl
    simp [hcpu]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

@[simp] theorem projectTid_unit (tid : Tid) : projectTid tid ({} : MtMachineFrag) = {} :=
  rfl

@[simp] theorem projectTid_op (tid : Tid) (a b : MtMachineFrag) :
    projectTid tid (a • b) = projectTid tid a • projectTid tid b :=
  rfl

@[simp] theorem projectTid_core (tid : Tid) (m : MtMachineFrag) :
    projectTid tid (ORA.core m) = ORA.core (projectTid tid m) :=
  rfl

@[simp] theorem projectTid_atTid (tid : Tid) (f : MachineFrag) :
    projectTid tid (atTid tid f) = f := by
  rcases f with ⟨regs, tpidr, dataMem, codeMem, exclBound, os, exclMon, rxStage, hwMon⟩
  rcases os with ⟨anonMem, brk, physBudget, fds, fdCredit, stdin, stdout, stderr, fsEntries,
    vaSlots, sigActions, sigAltStack, sigMask, sigPending, oomMode⟩
  rcases hwMon with ⟨exclMonAddr, zvaGranule, cacheLine, cpuBits⟩
  simp [projectTid, atTid, toThreadCpu, toLinuxShared, toLinux, toLinuxCore, ofLinux, ofLinuxCore]

theorem mtMachineFrag_split_tid (tid : Tid) (m : MtMachineFrag) (h : SharedLinuxOnly m.linux) :
    m = atTid tid (projectTid tid m) • otherThreadsFrag tid m := by
  apply MtMachineFrag.ext
  · funext t
    simp only [MtMachineFrag.op_threads, atTid, otherThreadsFrag]
    by_cases ht : (t == tid) = true
    · simp only [ht, ↓reduceIte]
      have heq : t = tid := beq_iff_eq.mp ht
      subst heq
      exact ThreadCpuFrag.ext
        (ORA.comm.trans UORA.unit_left_id).symm
        (ORA.comm.trans UORA.unit_left_id).symm
        (ORA.comm.trans UORA.unit_left_id).symm
        (ORA.comm.trans UORA.unit_left_id).symm
        (ORA.comm.trans UORA.unit_left_id).symm
        (ORA.comm.trans UORA.unit_left_id).symm
        UORA.unit_left_id.symm
        (ORA.comm.trans UORA.unit_left_id).symm
        (ORA.comm.trans UORA.unit_left_id).symm
        UORA.unit_left_id.symm
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact (UORA.unit_left_id (α := ThreadCpuFrag)).symm
  · have hl : toLinuxShared (projectTid tid m) = m.linux := by
      rcases m with ⟨ths, ⟨dm, cm, os⟩, rxs, zg, cl, cb⟩
      cases os
      rcases h with ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      subst h1; subst h2; subst h3
      rfl
    change m.linux = toLinuxShared (projectTid tid m) • ({} : LinuxMemFrag)
    rw [hl]
    exact (ORA.comm.trans UORA.unit_left_id).symm
  · funext a
    change m.rxStage a = m.rxStage a • none
    exact (ORA.comm.trans UORA.unit_left_id).symm
  · change m.zvaGranule = m.zvaGranule • none
    exact (ORA.comm.trans UORA.unit_left_id).symm
  · change m.cacheLine = m.cacheLine • none
    exact (ORA.comm.trans UORA.unit_left_id).symm
  · change m.cpuBits = m.cpuBits • none
    exact (ORA.comm.trans UORA.unit_left_id).symm

theorem linuxMemRelOom_eq_of_sharedOnly {allowOom : Bool} {m : Memory} {os1 os2 : LinuxOsState} {l : LinuxMemFrag}
    (hbrkS : os1.brkStart = os2.brkStart) (hbrk : os1.brk = os2.brk)
    (hfs : os1.fs = os2.fs) (htr : os1.trace = os2.trace)
    (hsa : os1.sigActions = os2.sigActions) (hpm : os1.physMemAvail = os2.physMemAvail)
    (hshared : SharedLinuxOnly l)
    (hstk : os1.isStackByte = os2.isStackByte := by rfl) :
    LinuxMemRelOom arm64VaSlotConfig allowOom m os1 l ↔ LinuxMemRelOom arm64VaSlotConfig allowOom m os2 l := by
  have hfsView : FsViewRel os1 = FsViewRel os2 := by
    funext fv; cases fv <;> simp only [FsViewRel, hfs]
  unfold LinuxMemRelOom StdinViewRel StdoutViewRel StderrViewRel
  simp only [hbrkS, hbrk, hfs, hfsView, htr, hsa, hpm, hstk,
    hshared.1, hshared.2.1, hshared.2.2, ExclOptRel]

theorem linuxMemRel_eq_of_sharedOnly {m : Memory} {os1 os2 : LinuxOsState} {l : LinuxMemFrag}
    (hbrkS : os1.brkStart = os2.brkStart) (hbrk : os1.brk = os2.brk)
    (hfs : os1.fs = os2.fs) (htr : os1.trace = os2.trace)
    (hsa : os1.sigActions = os2.sigActions) (hpm : os1.physMemAvail = os2.physMemAvail)
    (hshared : SharedLinuxOnly l)
    (hstk : os1.isStackByte = os2.isStackByte := by rfl) :
    LinuxMemRel arm64VaSlotConfig m os1 l ↔ LinuxMemRel arm64VaSlotConfig m os2 l :=
  linuxMemRelOom_eq_of_sharedOnly hbrkS hbrk hfs htr hsa hpm hshared hstk

/-- Exact characterization of `MtMachineRelPropOom allowOom ms m` in terms of
    `MachineRelPropOom allowOom (ms.toThreadSingle ts)` at any live/existing thread `tid`
    (`ms.threads tid = some ts`) plus sibling threads `t ≠ tid`. -/
theorem mtMachineRelPropOom_threadSingle_iff {allowOom : Bool} {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hts : ms.threads tid = some ts) (m : MtMachineFrag) :
    MtMachineRelPropOom allowOom ms m ↔
      SharedLinuxOnly m.linux ∧
      MachineRelPropOom allowOom (ms.toThreadSingle ts) (projectTid tid m) ∧
      (∀ t, t ≠ tid → m.threads t ≠ {} →
        ∃ ts', ms.threads t = some ts' ∧ ThreadCpuRel ts' (m.threads t)) ∧
      ✓ (m.threads tid).dit ∧
      ✓ (m.threads tid).exclMon ∧
      ✓ (projectTid tid m).hwMon ∧
      ✓ (m.threads tid).concExclMonAddr := by
  rw [show MachineRelPropOom allowOom (ms.toThreadSingle ts) (projectTid tid m) ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom (ms.toThreadSingle ts) (projectTid tid m) from Iff.rfl,
      machineRelPropOomCore_iff_linux]
  constructor
  · rintro ⟨hT, hSh, hL, hIc, hzv, hcl, hcb⟩
    have hcpu : ThreadCpuRel ts (m.threads tid) := by
      by_cases hne : m.threads tid = {}
      · rw [hne]; exact threadCpuRel_unit ts
      · obtain ⟨ts', hts', htr⟩ := hT tid hne
        rw [hts] at hts'; cases hts'; exact htr
    have hL' : LinuxMemRelOom arm64VaSlotConfig allowOom ms.shared.mem (ms.toThreadSingle ts).os m.linux :=
      (linuxMemRelOom_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := (ms.toThreadSingle ts).os)
        rfl rfl rfl rfl rfl rfl hSh).mp hL
    rcases hL' with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, _, _, _, c17⟩
    have hLproj : LinuxMemRelOom arm64VaSlotConfig allowOom ms.shared.mem (ms.toThreadSingle ts).os (toLinux (projectTid tid m)) :=
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
       hcpu.2.2.2.1, hcpu.2.2.2.2.1, hcpu.2.2.2.2.2.1, c17⟩
    refine ⟨hSh, ⟨hcpu.1, hcpu.2.1, hcpu.2.2.1, hIc, hLproj⟩,
      (fun t _ hne_f => hT t hne_f), hcpu.2.2.2.2.2.2.1, hcpu.2.2.2.2.2.2.2.1,
      ⟨hcpu.2.2.2.2.2.2.2.2.1, hzv, hcl, hcb⟩, hcpu.2.2.2.2.2.2.2.2.2⟩
  · rintro ⟨hSh, ⟨hr, ht, hx, hIc, hLproj⟩, hOthers, hdit, hmon, ⟨haddr, hzv, hcl, hcb⟩, hconcAddr⟩
    rcases hLproj with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩
    have hL' : LinuxMemRelOom arm64VaSlotConfig allowOom ms.shared.mem (ms.toThreadSingle ts).os m.linux :=
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
       by simp [hSh.1, ExclOptRel], by simp [hSh.2.1, ExclOptRel], by simp [hSh.2.2, ExclOptRel],
       c17⟩
    have hL : LinuxMemRelOom arm64VaSlotConfig allowOom ms.shared.mem ms.toLinuxOsState m.linux :=
      (linuxMemRelOom_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := (ms.toThreadSingle ts).os)
        rfl rfl rfl rfl rfl rfl hSh).mpr hL'
    refine ⟨fun t hne_f => ?_, hSh, hL, hIc, hzv, hcl, hcb⟩
    by_cases hEq : t = tid
    · subst hEq
      exact ⟨ts, hts, ⟨hr, ht, hx, c14, c15, c16, hdit, hmon, haddr, hconcAddr⟩⟩
    · exact hOthers t hEq hne_f

theorem mtMachineRelProp_threadSingle_iff {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hts : ms.threads tid = some ts) (m : MtMachineFrag) :
    MtMachineRelProp ms m ↔
      SharedLinuxOnly m.linux ∧
      MachineRelProp (ms.toThreadSingle ts) (projectTid tid m) ∧
      (∀ t, t ≠ tid → m.threads t ≠ {} →
        ∃ ts', ms.threads t = some ts' ∧ ThreadCpuRel ts' (m.threads t)) ∧
      ✓ (m.threads tid).dit ∧
      ✓ (m.threads tid).exclMon ∧
      ✓ (projectTid tid m).hwMon ∧
      ✓ (m.threads tid).concExclMonAddr :=
  mtMachineRelPropOom_threadSingle_iff hts m

/-- Exact equivalence of `MtMachineRelPropOom` on `GhostMtState.ofSingle s` and single-thread `MachineRelPropOom`. -/
theorem mtMachineRelPropOom_ofSingle_iff (allowOom : Bool) (s : State) (f : MachineFrag) :
    MtMachineRelPropOom allowOom (GhostMtState.ofSingle s) (atTid mainTid f) ↔
      MachineRelPropOom allowOom s f ∧ ✓ f.exclMon ∧ ✓ f.hwMon := by
  have hts : (GhostMtState.ofSingle s).threads mainTid = some (ThreadState.ofSingle s) := by
    simp [GhostMtState.threads_ofSingle]
  have hs_eq : (GhostMtState.ofSingle s).toThreadSingle (ThreadState.ofSingle s) = s := by
    cases s with
    | mk regs vregs sp pc pstate mem tpidr fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
      cases os; rfl
  rw [mtMachineRelPropOom_threadSingle_iff hts, projectTid_atTid, hs_eq]
  constructor
  · intro ⟨_, hrel, _, _, hmon, hhw, _⟩
    exact ⟨hrel, by simpa only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu] using hmon, hhw⟩
  · intro ⟨hrel, hmon, hhw⟩
    refine ⟨toLinuxShared_sharedOnly f, hrel, (fun t hne_t hne_f => ?_), ?_, ?_, hhw, ?_⟩
    · exfalso; apply hne_f
      simp [atTid, hne_t]
    · simp only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu]; trivial
    · simpa only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu] using hmon
    · simp only [atTid, BEq.rfl, ↓reduceIte, toThreadCpu]; trivial

/-- Exact equivalence of `MtMachineRelProp` on `GhostMtState.ofSingle s` and single-thread `MachineRelProp s`. -/
theorem mtMachineRelProp_ofSingle_iff (s : State) (f : MachineFrag) :
    MtMachineRelProp (GhostMtState.ofSingle s) (atTid mainTid f) ↔ MachineRelProp s f ∧ ✓ f.exclMon ∧ ✓ f.hwMon :=
  mtMachineRelPropOom_ofSingle_iff false s f

/-- Updating `ms` via `applyThreadSingle` after a single-threaded step `s'` preserves
    `MtMachineRelProp` for any `f'` matching `MachineRelProp s' (f' • projectTid tid m_frame)`
    while framing all sibling threads `t ≠ tid` (even when `invalidateOthers = true`). -/
theorem mtMachineRelProp_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f' : MachineFrag} {m_frame : MtMachineFrag}
    (hts : ms.threads tid = some ts)
    (hprev : MtMachineRelProp ms m_frame)
    (hnext : MachineRelProp s' (f' • projectTid tid m_frame))
    (hmon : ✓ (f' • projectTid tid m_frame).exclMon := by
      first | assumption | trivial)
    (hhw : ✓ (f' • projectTid tid m_frame).hwMon := by
      first | assumption | exact ⟨trivial, trivial, trivial, trivial⟩) :
    MtMachineRelProp (ms.applyThreadSingle tid ts s' newMon invOthers)
      (atTid tid f' • m_frame) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  let ts' : ThreadState := {
    regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
    tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit, exclFails := s'.exclFails,
    sve := s'.sve, exclMon := newMon, status := s'.status,
    sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
    clearChildTid := ts.clearChildTid, futexWait := none,
    sigTrampolineDepth := ts.sigTrampolineDepth
  }
  have hts' : ms'.threads tid = some ts' :=
    GhostMtState.threads_applyThreadSingle_self ms tid ts s' newMon invOthers
  have hs'_eq : ms'.toThreadSingle ts' = { s' with exclMon := newMon } := by
    cases s' with
    | mk regs vregs sp pc pstate mem tpidr fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
      cases os; rfl
  rw [mtMachineRelProp_threadSingle_iff hts', hs'_eq, projectTid_op, projectTid_atTid]
  have hprev_split := (mtMachineRelProp_threadSingle_iff hts m_frame).mp hprev
  refine ⟨⟨?_, ?_, ?_⟩, hnext, (fun t hne_t hne_f => ?_), ?_, ?_, hhw, ?_⟩
  · change (none : Option (Iris.Excl (DiscreteVal SigAltStack))) • m_frame.linux.os.sigAltStack = none
    rw [hprev_split.1.1]; rfl
  · change (none : Option (Iris.Excl (DiscreteVal (BitVec 64)))) • m_frame.linux.os.sigMask = none
    rw [hprev_split.1.2.1]; rfl
  · change (none : Option (Iris.Excl (DiscreteVal (BitVec 64)))) • m_frame.linux.os.sigPending = none
    rw [hprev_split.1.2.2]; rfl
  · have htf_eq : (atTid tid f' • m_frame).threads t = m_frame.threads t := by
      simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne_t]
      exact UORA.unit_left_id
    rw [htf_eq] at hne_f ⊢
    obtain ⟨ts_o, hts_o, htr_o⟩ := hprev_split.2.2.1 t hne_t hne_f
    rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne_t]
    cases invOthers with
    | false =>
      exact ⟨ts_o, by simp [hts_o], htr_o⟩
    | true =>
      exact ⟨ts_o.invalidateExclMonIfChanged ms.shared.mem s'.mem, by simp [hts_o],
        threadCpuRel_invalidateExclMonIfChanged htr_o⟩
  · simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, ThreadCpuFrag.op_dit]
    exact hprev_split.2.2.2.1
  · simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
      ThreadCpuFrag.op_exclMon]
    exact hmon
  · simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
      ThreadCpuFrag.op_concExclMonAddr]
    exact hprev_split.2.2.2.2.2.2

/-- Updating `ms` via `applyThreadSingle` preserves `MtDitRel` whenever thread `tid`'s `dit`
    flag is unchanged (`s'.dit = ts.dit`). -/
theorem mtDitRel_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f' : MachineFrag} {m_frame : MtMachineFrag}
    (hts : ms.threads tid = some ts)
    (hdit_eq : s'.dit = ts.dit)
    (hprev : MtDitRel ms m_frame) :
    MtDitRel (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • m_frame) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  let ts' : ThreadState := {
    regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
    tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit, exclFails := s'.exclFails,
    sve := s'.sve, exclMon := newMon, status := s'.status,
    sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
    clearChildTid := ts.clearChildTid, futexWait := none,
    sigTrampolineDepth := ts.sigTrampolineDepth
  }
  have hts' : ms'.threads tid = some ts' :=
    GhostMtState.threads_applyThreadSingle_self ms tid ts s' newMon invOthers
  intro t hne
  have hdit_t : ((atTid tid f' • m_frame).threads t).dit = (m_frame.threads t).dit := by
    simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_dit]
    split <;> rfl
  rw [hdit_t] at hne ⊢
  obtain ⟨ts0, hts0, hd0⟩ := hprev t hne
  by_cases ht : t = tid
  · subst ht
    rw [hts] at hts0; cases hts0
    refine ⟨ts', hts', ?_⟩
    change DfracAgreeOptRel s'.dit (m_frame.threads t).dit
    rw [hdit_eq]
    exact hd0
  · rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht]
    cases invOthers with
    | false => exact ⟨ts0, by simp [hts0], hd0⟩
    | true => exact ⟨ts0.invalidateExclMonIfChanged ms.shared.mem s'.mem, by simp [hts0], hd0⟩

/-- Frame-preserving discard of thread `tid`'s `PSTATE.DIT` fragment in `MtMachineUR`. -/
theorem mtMachine_discard_dit (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    (◯V (ditFragAt tid dq d) : MtMachineUR) ~~> (◯V (ditFragAt tid .discard d) : MtMachineUR) := by
  refine Iris.View.frag_update (R := MtMachineViewRel) fun a _ bf hvr => ?_
  rcases a with ⟨⟨mode, allowOom, ms⟩⟩
  rcases hvr with ⟨hva, hsig, hrel, hconc_rel, htot_rel, hfpcr, hmov, hhw⟩
  refine ⟨hva, hsig, ?_, ?_, ?_, hfpcr, hmov, ?_⟩
  · refine ⟨fun t hne => ?_, hrel.2.1, hrel.2.2⟩
    by_cases ht : t = tid
    · subst ht
      have hne_prev : (ditFragAt t dq d • bf).threads t ≠ {} := by
        intro hab
        have hdit := congrArg ThreadCpuFrag.dit hab
        simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
          ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag] at hdit
        cases hbd : (bf.threads t).dit <;> simp [hbd, ORA.op, optionOp] at hdit
      obtain ⟨ts, hts, hcpu⟩ := hrel.1 t hne_prev
      refine ⟨ts, hts, ?_⟩
      refine ⟨by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.2.2.2.1,
              ?_,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.2.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.2.2.2.2.2.2.1,
              by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu.2.2.2.2.2.2.2.2.2⟩
      have hdit := hcpu.2.2.2.2.2.2.1
      simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
        ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag] at hdit ⊢
      cases hbd : (bf.threads t).dit with
      | none =>
        exact ⟨Iris.DFrac.valid_discard, Iris.Agree.toAgree_valid⟩
      | some p =>
        rw [hbd] at hdit
        exact Iris.ORA.Discrete.discrete_valid (Iris.DFracAgree.persist (d := dq) (a := DiscreteVal.mk d) 0 (some p)
          hdit.validN)
    · have heq1 : (ditFragAt tid .discard d • bf).threads t = bf.threads t := by
        simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
        exact UORA.unit_left_id
      have heq2 : (ditFragAt tid dq d • bf).threads t = bf.threads t := by
        simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
        exact UORA.unit_left_id
      rw [heq1] at hne ⊢
      rw [← heq2] at hne
      obtain ⟨ts, hts, hcpu⟩ := hrel.1 t hne
      rw [heq2] at hcpu
      exact ⟨ts, hts, hcpu⟩
  · intro hconc
    obtain ⟨hdisc, hdit_rel, hmon_unk⟩ := hconc_rel hconc
    refine ⟨mtTpidrDiscardOnly_op (mtTpidrDiscardOnly_ditFragAt tid .discard d)
      (mtTpidrDiscardOnly_mono_right hdisc), ?_, ?_⟩
    · intro t hne
      by_cases ht : t = tid
      · subst ht
        have hne_prev : ((ditFragAt t dq d • bf).threads t).dit ≠ none := by
          simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
            ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag]
          cases hbd : (bf.threads t).dit <;> simp [ORA.op, optionOp]
        obtain ⟨ts, hts, hdit⟩ := hdit_rel t hne_prev
        refine ⟨ts, hts, ?_⟩
        simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
          ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag] at hdit ⊢
        cases hbd : (bf.threads t).dit with
        | none =>
          rw [hbd] at hdit
          exact ⟨Iris.DFrac.valid_discard, hdit.2⟩
        | some p =>
          rcases p with ⟨dqf, agf⟩
          rw [hbd] at hdit
          have hvd : ✓ (Iris.DFrac.discard • dqf) :=
            Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dqf) hdit.1.validN)
          exact ⟨hvd, hdit.2⟩
      · have heq1 : ((ditFragAt tid .discard d • bf).threads t).dit = (bf.threads t).dit := by
          simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_dit]
          rfl
        have heq2 : ((ditFragAt tid dq d • bf).threads t).dit = (bf.threads t).dit := by
          simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_dit]
          rfl
        rw [heq1] at hne ⊢
        rw [← heq2] at hne
        obtain ⟨ts, hts, hd⟩ := hdit_rel t hne
        rw [heq2] at hd
        exact ⟨ts, hts, hd⟩
    · intro t
      have h1 : ((ditFragAt tid .discard d • bf).threads t).exclMon = ((ditFragAt tid dq d • bf).threads t).exclMon := by
        simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_exclMon]
        split <;> rfl
      rw [h1]; exact hmon_unk t
  · intro htot
    have hexcl_eq : ∀ t, ((ditFragAt tid .discard d • bf).threads t).exclMon =
        ((ditFragAt tid dq d • bf).threads t).exclMon := fun t => by
      simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_exclMon]
      split <;> rfl
    have h0 := htot_rel htot
    cases mode with
    | conc => trivial
    | total => intro t ts hts; rw [hexcl_eq t]; exact h0 t ts hts
    | totalMon mons =>
      intro t
      have ht := h0 t
      cases hf : mons.find? (fun p => p.1 == t) with
      | none => rw [hf] at ht; intro ts hts; rw [hexcl_eq t]; exact ht ts hts
      | some p => rw [hf] at ht; rw [hexcl_eq t]; exact ht
  · have haddr_eq : ∀ t, ((ditFragAt tid .discard d • bf).threads t).exclMonAddr =
        ((ditFragAt tid dq d • bf).threads t).exclMonAddr := fun t => by
      simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_exclMonAddr]
      split <;> rfl
    have hconc_eq : ∀ t, ((ditFragAt tid .discard d • bf).threads t).concExclMonAddr =
        ((ditFragAt tid dq d • bf).threads t).concExclMonAddr := fun t => by
      simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_concExclMonAddr]
      split <;> rfl
    refine ⟨?_, hhw.2.1, hhw.2.2⟩
    cases mode with
    | conc =>
      refine ⟨fun t => by rw [haddr_eq t]; exact hhw.1.1 t,
        fun t ts hts => by rw [hconc_eq t]; exact hhw.1.2.1 t ts hts,
        fun t => by rw [hconc_eq t]; exact hhw.1.2.2.1 t,
        fun t => by rw [haddr_eq t, hconc_eq t]; exact hhw.1.2.2.2 t⟩
    | total =>
      exact ⟨fun t ts hts => by rw [haddr_eq t]; exact hhw.1.1 t ts hts,
        fun t => by rw [hconc_eq t]; exact hhw.1.2 t⟩
    | totalMon _ =>
      exact ⟨fun t ts hts => by rw [haddr_eq t]; exact hhw.1.1 t ts hts,
        fun t => by rw [hconc_eq t]; exact hhw.1.2 t⟩

/-- Frame-preserving update of thread `tid`'s exclusive `PSTATE.DIT` flag in `MtMachineUR`. -/
theorem mtMachine_update_dit {mode : ExecMode} {allowOom : Bool} {ms : GhostMtState}
    {tid : Tid} {ts : ThreadState} {d d' : Bool}
    (hts : ms.threads tid = some ts) :
    let ms' : GhostMtState := ms.setThread tid { ts with dit := d' }
    ((●V (DiscreteVal.mk (mode, allowOom, ms)) : MtMachineUR) • ◯V (ditFragAt tid (.own 1) d)) ~~>
      ((●V (DiscreteVal.mk (mode, allowOom, ms')) : MtMachineUR) • ◯V (ditFragAt tid (.own 1) d')) := by
  intro ms'
  refine Iris.View.auth_one_op_frag_update (R := MtMachineViewRel) fun _ bf hvr => ?_
  rcases hvr with ⟨hva, hsig, hrel, hconc_rel, htot_rel, hfpcr, hmov, hhw⟩
  have hsig' : MtSigStateInv ms' := by
    refine ⟨hsig.1, fun t ts_t hts_t => ?_⟩
    simp only [ms', GhostMtState.threads_setThread] at hts_t
    by_cases ht : t = tid
    · subst ht
      simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts_t
      subst hts_t
      exact hsig.2 t ts hts
    · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts_t
      exact hsig.2 t ts_t hts_t
  have hne_prev : (ditFragAt tid (.own 1) d • bf).threads tid ≠ {} := by
    intro hab
    have hdit := congrArg ThreadCpuFrag.dit hab
    simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag] at hdit
    cases hbd : (bf.threads tid).dit <;> simp [hbd, ORA.op, optionOp] at hdit
  obtain ⟨ts0_tid, hts0_tid, hcpu_tid⟩ := hrel.1 tid hne_prev
  rw [hts] at hts0_tid; cases hts0_tid
  have hbf_dit : (bf.threads tid).dit = none := by
    have hd := hcpu_tid.2.2.2.2.2.2.1
    simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag] at hd
    cases hbd : (bf.threads tid).dit with
    | none => rfl
    | some p =>
      rcases p with ⟨dqf, agf⟩
      rw [hbd] at hd
      exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dqf hd.1.validN)
  have hfpcr' : MtFpcrInv ms' := mtFpcrInv_setThread hfpcr (hfpcr tid ts hts)
  have hmov' : MtMovprfxInv ms' := mtMovprfxInv_setThread hmov (hmov tid ts hts)
  refine ⟨hva, hsig', ?_, ?_, ?_, hfpcr', hmov', ?_⟩
  · refine ⟨fun t hne => ?_, hrel.2.1, ?_⟩
    · by_cases ht : t = tid
      · subst ht
        refine ⟨{ ts with dit := d' }, by simp [ms', GhostMtState.threads_setThread], ?_⟩
        have hmreg : machineRegsOfThread { ts with dit := d' } = machineRegsOfThread ts := rfl
        refine ⟨by rw [hmreg]; simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.2.2.2.1,
                ?_,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.2.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.ditFrag] using hcpu_tid.2.2.2.2.2.2.2.2.2⟩
        simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
          ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag, hbf_dit]
        exact ⟨Iris.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩
      · have heq1 : (ditFragAt tid (.own 1) d' • bf).threads t = bf.threads t := by
          simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
          exact UORA.unit_left_id
        have heq2 : (ditFragAt tid (.own 1) d • bf).threads t = bf.threads t := by
          simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]
          exact UORA.unit_left_id
        rw [heq1] at hne ⊢
        rw [← heq2] at hne
        obtain ⟨ts0, hts0, hcpu⟩ := hrel.1 t hne
        rw [heq2] at hcpu
        exact ⟨ts0, by simp only [ms', GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact hts0, hcpu⟩
    · exact ⟨(linuxMemRelOom_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := ms'.toLinuxOsState)
        rfl rfl rfl rfl rfl rfl hrel.2.1).mp hrel.2.2.1, hrel.2.2.2⟩
  · intro hconc
    obtain ⟨hdisc, hdit_rel, hmon_unk⟩ := hconc_rel hconc
    refine ⟨mtTpidrDiscardOnly_op (mtTpidrDiscardOnly_ditFragAt tid (.own 1) d')
      (mtTpidrDiscardOnly_mono_right hdisc), ?_, ?_⟩
    · intro t hne
      by_cases ht : t = tid
      · subst ht
        refine ⟨{ ts with dit := d' }, by simp [ms', GhostMtState.threads_setThread], ?_⟩
        simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
          ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag, hbf_dit]
        exact ⟨Iris.DFrac.valid_own_one, rfl⟩
      · have heq1 : ((ditFragAt tid (.own 1) d' • bf).threads t).dit = (bf.threads t).dit := by
          simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_dit]
          rfl
        have heq2 : ((ditFragAt tid (.own 1) d • bf).threads t).dit = (bf.threads t).dit := by
          simp only [MtMachineFrag.op_threads, ditFragAt, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_dit]
          rfl
        rw [heq1] at hne ⊢
        rw [← heq2] at hne
        obtain ⟨ts0, hts0, hd⟩ := hdit_rel t hne
        rw [heq2] at hd
        exact ⟨ts0, by simp only [ms', GhostMtState.threads_setThread, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact hts0, hd⟩
    · intro t
      have h1 : ((ditFragAt tid (.own 1) d' • bf).threads t).exclMon = ((ditFragAt tid (.own 1) d • bf).threads t).exclMon := by
        simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_exclMon]
        split <;> rfl
      rw [h1]; exact hmon_unk t
  · intro htot
    have h1 : ∀ t, ((ditFragAt tid (.own 1) d' • bf).threads t).exclMon =
        ((ditFragAt tid (.own 1) d • bf).threads t).exclMon := fun t => by
      simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_exclMon]
      split <;> rfl
    have h0 := htot_rel htot
    cases mode with
    | conc => trivial
    | total =>
      intro t ts0 hts0
      rw [h1 t]
      simp only [ms', GhostMtState.threads_setThread] at hts0
      by_cases ht : t = tid
      · subst ht
        simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts0
        subst hts0
        exact h0 t ts hts
      · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts0
        exact h0 t ts0 hts0
    | totalMon mons =>
      intro t
      have ht0 := h0 t
      cases hf : mons.find? (fun p => p.1 == t) with
      | some p => rw [hf] at ht0; rw [h1 t]; exact ht0
      | none =>
        rw [hf] at ht0
        intro ts0 hts0
        rw [h1 t]
        simp only [ms', GhostMtState.threads_setThread] at hts0
        by_cases ht : t = tid
        · subst ht
          simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts0
          subst hts0
          exact ht0 ts hts
        · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts0
          exact ht0 ts0 hts0
  · have haddr_eq : ∀ t, ((ditFragAt tid (.own 1) d' • bf).threads t).exclMonAddr =
        ((ditFragAt tid (.own 1) d • bf).threads t).exclMonAddr := fun t => by
      simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_exclMonAddr]
      split <;> rfl
    have hconc_eq : ∀ t, ((ditFragAt tid (.own 1) d' • bf).threads t).concExclMonAddr =
        ((ditFragAt tid (.own 1) d • bf).threads t).concExclMonAddr := fun t => by
      simp only [MtMachineFrag.op_threads, ditFragAt, ThreadCpuFrag.op_concExclMonAddr]
      split <;> rfl
    refine ⟨?_, hhw.2.1, hhw.2.2⟩
    cases mode with
    | conc =>
      refine ⟨fun t => by rw [haddr_eq t]; exact hhw.1.1 t, ?_,
        fun t => by rw [hconc_eq t]; exact hhw.1.2.2.1 t,
        fun t => by rw [haddr_eq t, hconc_eq t]; exact hhw.1.2.2.2 t⟩
      intro t ts0 hts0
      rw [hconc_eq t]
      simp only [ms', GhostMtState.threads_setThread] at hts0
      by_cases ht : t = tid
      · subst ht
        simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts0
        subst hts0
        exact hhw.1.2.1 t ts hts
      · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts0
        exact hhw.1.2.1 t ts0 hts0
    | total =>
      refine ⟨?_, fun t => by rw [hconc_eq t]; exact hhw.1.2 t⟩
      intro t ts0 hts0
      rw [haddr_eq t]
      simp only [ms', GhostMtState.threads_setThread] at hts0
      by_cases ht : t = tid
      · subst ht
        simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts0
        subst hts0
        exact hhw.1.1 t ts hts
      · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts0
        exact hhw.1.1 t ts0 hts0
    | totalMon _ =>
      refine ⟨?_, fun t => by rw [hconc_eq t]; exact hhw.1.2 t⟩
      intro t ts0 hts0
      rw [haddr_eq t]
      simp only [ms', GhostMtState.threads_setThread] at hts0
      by_cases ht : t = tid
      · subst ht
        simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts0
        subst hts0
        exact hhw.1.1 t ts hts
      · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts0
        exact hhw.1.1 t ts0 hts0

/-- State-preserving frame-preserving update in `.conc` mode forgetting a concrete concurrent
    exclusive-monitor address reservation `concExclMonAtFrag tid ea sz` back to wildcard
    `atTid tid (fragExclMon none)`. -/
theorem mtMachine_forget_concExclMonAt {allowOom : Bool} {ms : GhostMtState}
    (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    ((●V (DiscreteVal.mk (.conc, allowOom, ms)) : MtMachineUR) • ◯V (concExclMonAtFrag tid ea sz)) ~~>
      ((●V (DiscreteVal.mk (.conc, allowOom, ms)) : MtMachineUR) • ◯V (atTid tid (fragExclMon none))) := by
  refine Iris.View.auth_one_op_frag_update (R := MtMachineViewRel) fun _ bf hvr => ?_
  rcases hvr with ⟨hva, hsig, hrel, hconc_rel, _, hfpcr, hmov, hhw⟩
  have hbf_conc : (bf.threads tid).concExclMonAddr = none := by
    have hv := hhw.1.2.2.1 tid
    simp only [MtMachineFrag.op_threads, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_concExclMonAddr] at hv
    cases hbc : (bf.threads tid).concExclMonAddr with
    | none => rfl
    | some _ => rw [hbc] at hv; exact False.elim hv
  have hbf_exclAddr : (bf.threads tid).exclMonAddr = none := by
    have hdisj := mtExclMonAddrConcDisjoint_excl_none_of_conc_some hhw.1.2.2.2 (tid := tid) (by
      simp only [MtMachineFrag.op_threads, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
        ThreadCpuFrag.op_concExclMonAddr, hbf_conc]; rfl)
    simp only [MtMachineFrag.op_threads, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_exclMonAddr] at hdisj
    exact option_op_eq_none_left (ORA.comm.trans hdisj)
  have hne_prev : (concExclMonAtFrag tid ea sz • bf).threads tid ≠ {} := by
    intro hab
    have hc := congrArg ThreadCpuFrag.concExclMonAddr hab
    simp only [MtMachineFrag.op_threads, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_concExclMonAddr, hbf_conc] at hc
    cases hc
  obtain ⟨ts_tid, hts_tid, hcpu_tid⟩ := hrel.1 tid hne_prev
  have hbf_excl : (bf.threads tid).exclMon = none := by
    have hv := hcpu_tid.2.2.2.2.2.2.2.1
    simp only [MtMachineFrag.op_threads, concExclMonAtFrag, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_exclMon] at hv
    cases hbe : (bf.threads tid).exclMon with
    | none => rfl
    | some _ => rw [hbe] at hv; exact False.elim hv
  have hother_tf : ∀ t, t ≠ tid →
      (atTid tid (fragExclMon none) • bf).threads t = (concExclMonAtFrag tid ea sz • bf).threads t := fun t ht => by
    simp only [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, beq_eq_false_iff_ne.mpr ht,
      Bool.false_eq_true, ↓reduceIte]
  have hlin_eq : (atTid tid (fragExclMon none) • bf).linux = (concExclMonAtFrag tid ea sz • bf).linux := by
    change toLinuxShared (fragExclMon none) • bf.linux = ({} : LinuxMemFrag) • bf.linux
    have h0 : toLinuxShared (fragExclMon none) = {} := rfl
    rw [h0]
  have hrxs_eq : (atTid tid (fragExclMon none) • bf).rxStage = (concExclMonAtFrag tid ea sz • bf).rxStage := rfl
  have hzva_eq : (atTid tid (fragExclMon none) • bf).zvaGranule = (concExclMonAtFrag tid ea sz • bf).zvaGranule := rfl
  have hcl_eq : (atTid tid (fragExclMon none) • bf).cacheLine = (concExclMonAtFrag tid ea sz • bf).cacheLine := rfl
  have hcb_eq : (atTid tid (fragExclMon none) • bf).cpuBits = (concExclMonAtFrag tid ea sz • bf).cpuBits := rfl
  refine ⟨hva, hsig, ?_, ?_, (fun ht => nomatch ht), hfpcr, hmov, ?_⟩
  · refine ⟨fun t hne => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases ht : t = tid
      · subst ht
        refine ⟨ts_tid, hts_tid, ?_⟩
        refine ⟨by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.1,
                by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.2.2.2.2.2.1,
                by simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hcpu_tid.2.2.2.2.2.2.1,
                by simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_exclMon, hbf_excl]; trivial,
                by simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_exclMonAddr, hbf_exclAddr]; trivial,
                by simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]; trivial⟩
      · rw [hother_tf t ht] at hne ⊢
        exact hrel.1 t hne
    · rw [hlin_eq]; exact hrel.2.1
    · rw [hlin_eq]; exact hrel.2.2.1
    · exact ⟨by intro a ag h; rw [hlin_eq] at h; exact hrel.2.2.2.1.1 a ag h,
             by intro a r h; rw [hrxs_eq] at h; exact hrel.2.2.2.1.2 a r h⟩
    · rw [hzva_eq]; exact hrel.2.2.2.2.1
    · rw [hcl_eq]; exact hrel.2.2.2.2.2.1
    · rw [hcb_eq]; exact hrel.2.2.2.2.2.2
  · intro _
    obtain ⟨hdisc, hdit, hmon⟩ := hconc_rel rfl
    refine ⟨fun t => ?_, fun t hne => ?_, fun t => ?_⟩
    · by_cases ht : t = tid
      · subst ht
        simpa [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore] using hdisc t
      · rw [hother_tf t ht]; exact hdisc t
    · by_cases ht : t = tid
      · subst ht
        have heq : ((atTid t (fragExclMon none) • bf).threads t).dit = ((concExclMonAtFrag t ea sz • bf).threads t).dit := by
          simp [MtMachineFrag.op_threads, atTid, concExclMonAtFrag, toThreadCpu, fragExclMon, fragExclMonCore]
        rw [heq] at hne ⊢; exact hdit t hne
      · rw [hother_tf t ht] at hne ⊢; exact hdit t hne
    · by_cases ht : t = tid
      · subst ht
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_exclMon, hbf_excl]
        trivial
      · rw [hother_tf t ht]; exact hmon t
  · refine ⟨⟨fun t => ?_, fun t ts hts => ?_, fun t => ?_, fun t => ?_⟩,
      fun ag hag => by rw [hzva_eq] at hag; exact hhw.2.1 ag hag,
      fun ag hag => by rw [hcl_eq] at hag; exact hhw.2.2.1 ag hag,
      fun ag hag => by rw [hcb_eq] at hag; exact hhw.2.2.2 ag hag⟩
    · by_cases ht : t = tid
      · subst ht
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_exclMonAddr, hbf_exclAddr]
        trivial
      · rw [hother_tf t ht]; exact hhw.1.1 t
    · by_cases ht : t = tid
      · subst ht
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]
        trivial
      · rw [hother_tf t ht]; exact hhw.1.2.1 t ts hts
    · by_cases ht : t = tid
      · subst ht
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]
        trivial
      · rw [hother_tf t ht]; exact hhw.1.2.2.1 t
    · by_cases ht : t = tid
      · subst ht
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, fragExclMon, fragExclMonCore, ThreadCpuFrag.op_concExclMonAddr, hbf_conc]
        intro ⟨_, h2⟩; cases h2
      · rw [hother_tf t ht]; exact hhw.1.2.2.2 t

/-! ## 4b. Monotone-Invalidation LL/SC Exclusive-Monitor Camera (`ExclMonUR`) -/

/-- Tracked per-thread LL/SC reservation: `none` (untracked) or `some (addr, bs)` (whenever the
    hardware exclusive monitor is active, it covers `[addr, addr + bs.length)` and those bytes
    still equal `bs`). -/
abbrev ExclRes : Type := Option (BitVec 64 × List (BitVec 8))

/-- Pointwise exclusive map from thread IDs to tracked LL/SC reservations. -/
@[ext]
structure ExclMonFrag where
  atTid : Tid → Option (Iris.Excl (DiscreteVal ExclRes)) := fun _ => none

namespace ExclMonFrag

instance : Inhabited ExclMonFrag := ⟨{}⟩
instance : COFE ExclMonFrag := COFE.ofDiscrete ExclMonFrag
instance : Discrete ExclMonFrag := ⟨fun h => h⟩
instance (x : ExclMonFrag) : DiscreteE x := ⟨fun h => h⟩

def ValidProp (f : ExclMonFrag) : Prop :=
  ∀ t : Tid, ✓ f.atTid t

def coreVal (f : ExclMonFrag) : ExclMonFrag where
  atTid := fun t => ORA.core (f.atTid t)

def opVal (a b : ExclMonFrag) : ExclMonFrag where
  atTid := fun t => a.atTid t • b.atTid t

instance : CMRA ExclMonFrag :=
  CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (fun _ _ _ => ExclMonFrag.ext (funext fun _ => ORA.assoc))
    (fun _ _ => ExclMonFrag.ext (funext fun _ => ORA.comm))
    (fun _ => ExclMonFrag.ext (funext fun _ => ORA.core_op _))
    (fun a => ExclMonFrag.ext (funext fun t => ORA.core_idem (a.atTid t)))
    (fun _ _ hv t => ORA.valid_op_left (hv t))
    (fun a b => by
      have ht : ∀ t, ∃ ct, ORA.core ((opVal a b).atTid t) = ORA.core (a.atTid t) • ct := fun t =>
        MtMachineFrag.core_mono_total ⟨b.atTid t, rfl⟩
      exact ⟨⟨fun t => Classical.choose (ht t)⟩,
        ExclMonFrag.ext (funext fun t => Classical.choose_spec (ht t))⟩)

instance : Iris.ORA.Discrete ExclMonFrag where
  discrete_valid h := h

instance : UCMRA ExclMonFrag := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid := fun _ => UORA.unit_valid
  unit_left_id {_} := ExclMonFrag.ext (funext fun _ => UORA.unit_left_id)
  pcore_unit := congrArg some (ExclMonFrag.ext (funext fun _ => rfl))
}

@[simp] theorem op_atTid (a b : ExclMonFrag) (t : Tid) :
    (a • b).atTid t = a.atTid t • b.atTid t := rfl
@[simp] theorem unit_eq : (UORA.unit : ExclMonFrag) = {} := rfl

end ExclMonFrag

/-- Soundness predicate for an active LL/SC reservation `(addr, bs)` on thread state `ts` in `ms`. -/
def ExclMonMatches (ms : GhostMtState) (ts : ThreadState)
    (addr : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ts.exclMon = none ∨
  (ts.exclMon = some ⟨addr, bs.length⟩ ∧
   ∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi)

/-- View relation coupling `GhostMtState` with per-thread `ExclMonFrag` reservation tokens. -/
def ExclMonViewRel : Iris.ViewRel (DiscreteVal GhostMtState) ExclMonFrag :=
  fun _ ms f => ∀ t : Tid,
    match f.atTid t with
    | none => True
    | some .invalid => False
    | some (.excl r) =>
      t < ms.val.nextTid ∧
      match r.val with
      | none => True
      | some (addr, bs) => ∀ ts, ms.val.threads t = some ts → ExclMonMatches ms.val ts addr bs

private theorem optExclRes_none_op (x : Option (Iris.Excl (DiscreteVal ExclRes))) :
    (none : Option (Iris.Excl (DiscreteVal ExclRes))) • x = x := by
  cases x <;> rfl

private theorem optExclRes_op_none (x : Option (Iris.Excl (DiscreteVal ExclRes))) :
    x • (none : Option (Iris.Excl (DiscreteVal ExclRes))) = x := by
  cases x <;> rfl

private theorem optExclRes_some_op_some (a b : Iris.Excl (DiscreteVal ExclRes)) :
    (some a : Option (Iris.Excl (DiscreteVal ExclRes))) • some b = some .invalid := rfl

instance instIsViewRelExclMon : Iris.IsViewRel ExclMonViewRel :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      intro t
      have ht := hrel t
      simp only [ExclMonFrag.op_atTid] at ht
      cases hb2 : b2.atTid t with
      | none => trivial
      | some e2 =>
        cases hbf' : bf.atTid t with
        | none => rw [hb2, hbf', optExclRes_op_none] at ht; exact ht
        | some ef => rw [hb2, hbf', optExclRes_some_op_some] at ht; exact False.elim ht)
    (rel_validN := fun _ _ f hrel t => by
      have ht := hrel t
      cases hf : f.atTid t with
      | none => trivial
      | some e =>
        cases e with
        | excl _ => trivial
        | invalid => rw [hf] at ht; exact False.elim ht)
    (rel_unit := fun _ => ⟨⟨initMtState⟩, fun _ => trivial⟩)

instance instIsViewRelDiscreteExclMon : Iris.IsViewRelDiscrete ExclMonViewRel :=
  ⟨fun _ _ _ h => h⟩

/-- Monotone-invalidation LL/SC exclusive-monitor camera (`Iris.View ExclMonViewRel`). -/
abbrev ExclMonUR : Type := Iris.View ExclMonViewRel

/-- Singleton `ExclMonFrag` owning thread `tid`'s reservation state `r`. -/
def exclMonSingleton (tid : Tid) (r : ExclRes) : ExclMonFrag where
  atTid := fun t => if t = tid then some (.excl ⟨r⟩) else none

/-- If `ThreadState.memChangedOnRange` returns `false`, every byte in `[addr, addr + n)` is
    unchanged between `m1` and `m2`. -/
theorem memChangedOnRange_false_read8 {m1 m2 : Memory} :
    ∀ {n : Nat} {addr : BitVec 64},
      ThreadState.memChangedOnRange m1 m2 addr n = false →
      ∀ i < n, m1.read8 (addr + BitVec.ofNat 64 i) = m2.read8 (addr + BitVec.ofNat 64 i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, addr, h, i, hi => by
    simp only [ThreadState.memChangedOnRange, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    cases i with
    | zero =>
      have hz : addr + BitVec.ofNat 64 0 = addr := BitVec.add_zero addr
      rw [hz]; exact h.1.1.1
    | succ j =>
      have hj := memChangedOnRange_false_read8 h.2 j (Nat.lt_of_succ_lt_succ hi)
      have ha : addr + 1#64 + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rwa [ha] at hj

/-! ## 5. Higher-Order Iris Functor Bundle (`MtGF`, `Arm64MtGF`) & `MtIPropFor` -/

/-- Slot 0: impredicative invariant store (`Auth (GenMap (Agree (Later IPre)))`). -/
abbrev InvOF : COFE.OFunctorPre :=
  Iris.Auth.AuthRF (GenMapOF (AgreeRF (LaterOF IdOF)))

/-- Default empty user-extension functor family (all slots `≥ 14` are `constOF Unit`). -/
@[reducible] def DefaultExtra : Nat → Iris.GFunctor := fun _ => ⟨constOF Unit⟩

/-- Open unified Iris global functor bundle for single- and multi-threaded AArch64 verification,
    parameterized by user-extensible base cameras `Extra` starting at slot 14. -/
@[reducible] def MtGF (Extra : Nat → Iris.GFunctor) : Iris.BundledGFunctors
  | 0 => ⟨InvOF⟩
  | 1 => ⟨constOF CoPsetDisj⟩
  | 2 => ⟨constOF MtMachineUR⟩
  | 3 => ⟨constOF StopTraceUR⟩
  | 4 => ⟨constOF GhostUR⟩
  | 5 => ⟨constOF ExecModeUR⟩
  | 6 => ⟨constOF (Iris.Excl (DiscreteVal Nat))⟩
  | 7 => ⟨constOF (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat))⟩
  | 8 => ⟨constOF LaterCreditUR⟩
  | 9 => ⟨constOF SpawnUR⟩
  | 10 => ⟨constOF TraceChannelsUR⟩
  | 11 => ⟨constOF SpecStateUR⟩
  | 12 => ⟨SavedPropOF⟩
  | 13 => ⟨constOF ExclMonUR⟩
  | n + 14 => Extra n

/-- Default closed Iris global functor bundle for AArch64 (`Extra := DefaultExtra`). -/
abbrev Arm64MtGF : Iris.BundledGFunctors := MtGF DefaultExtra

/-- Higher-order step-indexed Iris proposition type for AArch64 with user extension `Extra`. -/
abbrev MtIPropFor (Extra : Nat → Iris.GFunctor) := Iris.IProp (MtGF Extra)

/-- Higher-order step-indexed Iris proposition type for AArch64 (default `Extra`). -/
abbrev MtIProp := MtIPropFor DefaultExtra

abbrev InvGName : GName := 0
abbrev MaskGName : GName := 0
abbrev MachineGName : GName := 0
abbrev StopTraceGName : GName := 0
abbrev GhostGName : GName := 0
abbrev ModeGName : GName := 0
abbrev LcGName : GName := 0
abbrev SpawnGName : GName := 0
abbrev TraceChanGName : GName := 0
abbrev SpecStateGName : GName := 0
abbrev SavedPropGName : GName := 0
abbrev ExclMonGName : GName := 0

/-- Type of elements stored at functor slot `i` of `MtGF Extra`. -/
abbrev SlotElemFor (Extra : Nat → Iris.GFunctor) (i : GType) :=
  (MtGF Extra i).F (IPre (MtGF Extra)) (IPre (MtGF Extra))

/-- Type of elements stored at functor slot `i` of `Arm64MtGF`. -/
abbrev SlotElem (i : GType) := SlotElemFor DefaultExtra i

abbrev InvElemFor (Extra : Nat → Iris.GFunctor) := SlotElemFor Extra 0
abbrev InvMapFor (Extra : Nat → Iris.GFunctor) := GenMap (Agree (Later (IPre (MtGF Extra))))
abbrev InvElem := InvElemFor DefaultExtra
abbrev InvMap := InvMapFor DefaultExtra

private theorem uora_unit_right_id {α : Type} [UORA α] (x : α) : x • UORA.unit = x :=
  ORA.comm.trans UORA.unit_left_id

/-- Build an `IResUR (MtGF Extra)` with a single entry at functor slot `i` and ghost name `γ`. -/
def resAt {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName) (x : SlotElemFor Extra i) :
    IResUR (MtGF Extra) :=
  fun j => if h : j = i then h ▸ GenMap.singleton γ x else GenMap.empty

theorem resAt_op {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    (x y : SlotElemFor Extra i) :
    resAt (Extra := Extra) i γ (x • y) = resAt i γ x • resAt i γ y := by
  funext j
  by_cases h : j = i
  · subst h
    apply GenMap.ext
    funext k
    change (resAt j γ (x • y) j).car k = (resAt j γ x j).car k • (resAt j γ y j).car k
    simp only [resAt, ↓reduceDIte]
    by_cases hk : k = γ
    · subst hk
      simp [GenMap.singleton_map_in, ORA.op]
    · simp [GenMap.singleton_map_none hk, ORA.op]
  · apply GenMap.ext
    funext k
    change (resAt i γ (x • y) j).car k = (resAt i γ x j).car k • (resAt i γ y j).car k
    simp [resAt, h, GenMap.empty_map_lookup, ORA.op]

theorem resAt_validN {Extra : Nat → Iris.GFunctor} {n : Nat} {i : GType} {γ : GName}
    {x : SlotElemFor Extra i} :
    ✓{n} resAt (Extra := Extra) i γ x ↔ ✓{n} x := by
  constructor
  · intro hv
    have h0 := hv i γ
    simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at h0
    exact h0
  · intro hv j k
    by_cases h : j = i
    · subst h
      simp only [resAt, ↓reduceDIte]
      by_cases hk : k = γ
      · subst hk
        simp only [GenMap.singleton_map_in]
        exact hv
      · simp only [GenMap.singleton_map_none hk]
        trivial
    · simp only [resAt, h, ↓reduceDIte, GenMap.empty_map_lookup]
      trivial

theorem resAt_coreIdFor {Extra : Nat → Iris.GFunctor} {i : GType} {γ : GName}
    {x : SlotElemFor Extra i} [CoreId x] :
    CoreId (resAt (Extra := Extra) i γ x) := by
  refine ⟨OFE.eq_dist.mpr fun n => ?_⟩
  rw [ORA.pcore_eq_core]
  change some (ORA.core (resAt i γ x)) ≡{n}≡ some (resAt i γ x)
  intro j k
  change ORA.core ((resAt i γ x j).car k) ≡{n}≡ (resAt i γ x j).car k
  by_cases h : j = i
  · subst h
    simp only [resAt, ↓reduceDIte]
    by_cases hk : k = γ
    · subst hk
      simp only [GenMap.singleton_map_in]
      exact (OFE.eq_dist.mp (CoreId.core_id (x := x))) n
    · simp only [GenMap.singleton_map_none hk]
      exact OFE.Dist.rfl
  · simp only [resAt, h, ↓reduceDIte, GenMap.empty_map_lookup]
    exact OFE.Dist.rfl

theorem resAt_coreId {i : GType} {γ : GName}
    {x : SlotElem i} [CoreId x] :
    CoreId (resAt (Extra := DefaultExtra) i γ x) :=
  resAt_coreIdFor

theorem own_resAt_op {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    (x y : SlotElemFor Extra i) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (resAt i γ (x • y)) : MtIPropFor Extra) ⊣⊢
      iprop(UPred.ownM (M := IResUR (MtGF Extra)) (resAt i γ x) ∗
            UPred.ownM (M := IResUR (MtGF Extra)) (resAt i γ y)) := by
  rw [resAt_op]
  exact UPred.ownM_op (M := IResUR (MtGF Extra)) _ _

/-- Slot-local frame-preserving update lifts cleanly into `IResUR (MtGF Extra)`. -/
theorem resAt_updateP {Extra : Nat → Iris.GFunctor} {i : GType} {γ : GName}
    {x : SlotElemFor Extra i}
    {P : SlotElemFor Extra i → Prop}
    (hupd : x ~~>: P) :
    resAt (Extra := Extra) i γ x ~~>: (fun r => ∃ y, P y ∧ r = resAt i γ y) := by
  intro n mz hv
  let mzi : Option (SlotElemFor Extra i) :=
    match mz with | none => none | some z => (z i).car γ
  have hslot : ✓{n} (some x • mzi) := by
    cases mz with
    | none =>
      have h0 : ✓{n} ((resAt i γ x i).car γ) := hv i γ
      simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at h0
      exact h0
    | some z =>
      have h0 : ✓{n} ((resAt i γ x i).car γ • (z i).car γ) := hv i γ
      simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at h0
      exact h0
  have hupd_step : ∃ y, P y ∧ ✓{n} (some y • mzi) := by
    cases hmzi : mzi with
    | none =>
      have hvx : ✓{n} x := by rw [hmzi] at hslot; exact hslot
      obtain ⟨y, hPy, hvy⟩ := hupd n none hvx
      exact ⟨y, hPy, hvy⟩
    | some zval =>
      have hvxz : ✓{n} (x • zval) := by rw [hmzi] at hslot; exact hslot
      obtain ⟨y, hPy, hvyz⟩ := hupd n (some zval) hvxz
      exact ⟨y, hPy, hvyz⟩
  obtain ⟨y, hPy, hvy⟩ := hupd_step
  refine ⟨resAt i γ y, ⟨y, hPy, rfl⟩, ?_⟩
  cases mz with
  | none =>
    have hvy' : ✓{n} y := hvy
    exact resAt_validN.mpr hvy'
  | some z =>
    intro j k
    by_cases hj : j = i
    · subst hj
      by_cases hk : k = γ
      · subst hk
        change ✓{n} ((resAt j k y j).car k • (z j).car k)
        simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in]
        exact hvy
      · have hz : ✓{n} ((resAt j γ x j).car k • (z j).car k) := hv j k
        change ✓{n} ((resAt j γ y j).car k • (z j).car k)
        simp only [resAt, ↓reduceDIte, GenMap.singleton_map_none hk] at hz ⊢
        exact hz
    · have hz : ✓{n} ((resAt i γ x j).car k • (z j).car k) := hv j k
      change ✓{n} ((resAt i γ y j).car k • (z j).car k)
      simp only [resAt, hj, ↓reduceDIte] at hz ⊢
      exact hz

theorem resAt_update {Extra : Nat → Iris.GFunctor} {i : GType} {γ : GName}
    {x y : SlotElemFor Extra i}
    (hupd : x ~~> y) :
    resAt (Extra := Extra) i γ x ~~> resAt i γ y := by
  intro n mz hv
  have hP : x ~~>: (· = y) := fun m mf hvf => ⟨y, rfl, hupd m mf hvf⟩
  obtain ⟨r', ⟨y', hy', rfl⟩, hvr'⟩ := resAt_updateP hP n mz hv
  subst hy'
  exact hvr'

/-! ## 6. Unital Slot Ownership (`ownUCMRA`) & Concrete Resource Assertions in `MtIPropFor` -/

/-- Extract the element at `(slot i, ghost name γ)` of an `IResUR (MtGF Extra)`, defaulting absent
    entries (`none`) to `HasUnit.unit` for any unital slot. -/
def getUCMRASlot {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)]
    (r : IResUR (MtGF Extra)) : SlotElemFor Extra i :=
  match (r i).car γ with
  | none => HasUnit.unit
  | some x => x

/-- Update the entry at `(slot i, ghost name γ)` of an `IResUR (MtGF Extra)` to `some x`. -/
def setSlot {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName) (x : SlotElemFor Extra i)
    (r : IResUR (MtGF Extra)) : IResUR (MtGF Extra) :=
  fun j => if h : j = i then h ▸ ((r i).alter γ (some x)) else r j

theorem genMap_alter_car_eq {β : Type _} (g : GenMap β) (γ : Nat) (v : Option β) :
    (g.alter γ v).car γ = v := by
  simp [GenMap.alter, Iris.alter]

theorem genMap_alter_car_ne {β : Type _} (g : GenMap β) {γ k : Nat} (hne : k ≠ γ) (v : Option β) :
    (g.alter γ v).car k = g.car k := by
  have hne' : γ ≠ k := hne.symm
  simp [GenMap.alter, Iris.alter, hne']

private theorem unital_unit_right_id {α : Type} [ORA α] [HasUnit α] [Unital α] (x : α) :
    x • HasUnit.unit = x :=
  ORA.comm.trans Unital.unit_left_id

theorem getUCMRASlot_op {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    (r1 r2 : IResUR (MtGF Extra)) :
    getUCMRASlot i γ (r1 • r2) = getUCMRASlot i γ r1 • getUCMRASlot i γ r2 := by
  unfold getUCMRASlot
  have hlk : ((r1 • r2) i).car γ = (r1 i).car γ • (r2 i).car γ := rfl
  rw [hlk]
  cases h1 : (r1 i).car γ with
  | none =>
    cases h2 : (r2 i).car γ with
    | none => exact (Unital.unit_left_id (α := SlotElemFor Extra i)).symm
    | some y => exact (Unital.unit_left_id (α := SlotElemFor Extra i)).symm
  | some x =>
    cases h2 : (r2 i).car γ with
    | none => exact (unital_unit_right_id x).symm
    | some y => rfl

theorem getUCMRASlot_core {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [IsTotal (SlotElemFor Extra i)] (r : IResUR (MtGF Extra)) :
    getUCMRASlot i γ (ORA.core r) = ORA.core (getUCMRASlot i γ r) := by
  unfold getUCMRASlot
  have hlk : ((ORA.core r) i).car γ = ORA.core ((r i).car γ) := rfl
  rw [hlk]
  cases h1 : (r i).car γ with
  | none =>
    have hcu : ORA.core (HasUnit.unit : SlotElemFor Extra i) = HasUnit.unit := by
      have hp : ORA.pcore (HasUnit.unit : SlotElemFor Extra i) = some HasUnit.unit := Unital.pcore_unit
      rw [ORA.pcore_eq_core] at hp
      exact Option.some.inj hp
    exact hcu.symm
  | some x =>
    change (match ORA.pcore x with | none => HasUnit.unit | some c => c) = ORA.core x
    rw [ORA.pcore_eq_core]

theorem getUCMRASlot_validN {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    {n : Nat} {r : IResUR (MtGF Extra)} (hv : ✓{n} r) :
    ✓{n} getUCMRASlot i γ r := by
  unfold getUCMRASlot
  have hi : ✓{n} ((r i).car γ) := hv i γ
  cases h1 : (r i).car γ with
  | none => exact (Unital.unit_valid (α := SlotElemFor Extra i)).validN
  | some x =>
    rw [h1] at hi
    exact hi

private theorem getUCMRASlot_of_ordN {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    {n : Nat} {r1 r2 : IResUR (MtGF Extra)} (hord : r1 ≼ₒ{n} r2) :
    getUCMRASlot i γ r1 ≼ getUCMRASlot i γ r2 := by
  have hgi : (r1 i).car γ ≼ₒ{n} (r2 i).car γ := hord i γ
  unfold getUCMRASlot
  cases h1 : (r1 i).car γ with
  | none => exact ⟨getUCMRASlot i γ r2, (Unital.unit_left_id (α := SlotElemFor Extra i)).symm⟩
  | some a =>
    cases h2 : (r2 i).car γ with
    | none =>
      rw [h1, h2] at hgi
      exact False.elim hgi
    | some b =>
      rw [h1, h2] at hgi
      cases hgi with
      | inl hdist =>
        have hab : a = b := Iris.OFE.Discrete.discrete_0 (hdist.le (Nat.zero_le _))
        exact ⟨HasUnit.unit, by rw [hab, unital_unit_right_id]⟩
      | inr hord' =>
        obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord'
        have hab : b = a • c := Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
        exact ⟨c, hab⟩

/-- Unit-normalized ownership of an element `x : SlotElemFor Extra i` in a discrete unital slot
    `(i, γ)`. Crucially satisfies `ownUCMRA i γ HasUnit.unit = iprop(emp)` and
    `ownUCMRA i γ (x • y) = ownUCMRA i γ x ∗ ownUCMRA i γ y` with exact propositional equality. -/
def ownUCMRA {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    (x : SlotElemFor Extra i) : MtIPropFor Extra where
  holds := fun _ r => x ≼ getUCMRASlot i γ r.val
  mono := fun {n1 n2 r1 r2} h hord _ => by
    obtain ⟨c1, hc1⟩ := h
    obtain ⟨c2, hc2⟩ := getUCMRASlot_of_ordN i γ hord
    exact ⟨c1 • c2, by rw [hc2, hc1, ORA.assoc]⟩

instance instTimelessOwnUCMRA {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    (x : SlotElemFor Extra i) :
    Iris.BI.Timeless (ownUCMRA (Extra := Extra) i γ x) where
  timeless := by
    intro n r h
    cases n with
    | zero => exact Or.inl fun _ hm => absurd hm (Nat.not_lt_zero _)
    | succ m => exact Or.inr (h m (Nat.lt_succ_self m))

theorem ownUCMRA_unit {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)] :
    ownUCMRA (Extra := Extra) i γ HasUnit.unit = (iprop(emp) : MtIPropFor Extra) :=
  Iris.BI.BiEntails.to_eq
    ⟨Iris.BI.Affine.affine,
     fun _ r _ => ⟨getUCMRASlot i γ r.val, (Unital.unit_left_id (α := SlotElemFor Extra i)).symm⟩⟩

theorem ownUCMRA_op {Extra : Nat → Iris.GFunctor} (i : GType) (γ : GName)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    (x y : SlotElemFor Extra i) :
    ownUCMRA (Extra := Extra) i γ (x • y) =
      iprop(ownUCMRA (Extra := Extra) i γ x ∗ ownUCMRA (Extra := Extra) i γ y) := by
  apply Iris.BI.BiEntails.to_eq
  constructor
  · intro n r ⟨c, hc⟩
    cases hlk : (r.val i).car γ with
    | none =>
      have hunit : getUCMRASlot i γ r.val = HasUnit.unit := by simp [getUCMRASlot, hlk]
      rw [hunit] at hc
      refine ⟨r.val, UORA.unit, ?_, ?_, ?_⟩
      · rw [uora_unit_right_id]
      · exact ⟨y • c, by rw [hunit, hc, ORA.assoc]⟩
      · have hu : getUCMRASlot i γ (UORA.unit : IResUR (MtGF Extra)) = HasUnit.unit := by
          simp [getUCMRASlot, UORA.unit, GenMap.empty_map_lookup]
        exact ⟨x • c, by rw [hu, hc, ORA.comm (x := x), ORA.assoc]⟩
    | some w =>
      let r1 : IResUR (MtGF Extra) := setSlot i γ x r.val
      let r2 : IResUR (MtGF Extra) := resAt i γ (y • c)
      have hdist : r1 • r2 ≡{n}≡ r.val := by
        intro j k
        by_cases hj : j = i
        · subst hj
          by_cases hk : k = γ
          · subst hk
            have hw : getUCMRASlot j k r.val = w := by simp [getUCMRASlot, hlk]
            rw [hw] at hc
            change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
            rw [hlk]
            simp only [r1, r2, setSlot, resAt, ↓reduceDIte, genMap_alter_car_eq, GenMap.singleton_map_in]
            change some (x • (y • c)) ≡{n}≡ some w
            rw [ORA.assoc, ← hc]
          · change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
            simp only [r1, r2, setSlot, resAt, ↓reduceDIte, genMap_alter_car_ne _ hk, GenMap.singleton_map_none hk]
            cases (r.val j).car k <;> exact OFE.Dist.rfl
        · change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
          simp only [r1, r2, setSlot, resAt, hj, ↓reduceDIte, GenMap.empty_map_lookup]
          cases (r.val j).car k <;> exact OFE.Dist.rfl
      refine ⟨r1, r2, ORA.ordN_of_dist hdist, ?_, ?_⟩
      · refine ⟨HasUnit.unit, ?_⟩
        have h1 : getUCMRASlot i γ r1 = x := by
          unfold getUCMRASlot r1 setSlot
          simp only [↓reduceDIte, genMap_alter_car_eq]
        rw [h1, unital_unit_right_id]
      · refine ⟨c, ?_⟩
        have h2 : getUCMRASlot i γ r2 = y • c := by
          unfold getUCMRASlot r2 resAt
          simp only [↓reduceDIte, GenMap.singleton_map_in]
        exact h2
  · intro n r ⟨r1, r2, hord, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩
    obtain ⟨cf, hcf⟩ := getUCMRASlot_of_ordN i γ hord
    rw [getUCMRASlot_op] at hcf
    refine ⟨ORA.op c1 (ORA.op c2 cf), ?_⟩
    rw [hcf, hc1, hc2]
    have h1 : ORA.op (ORA.op x c1) (ORA.op y c2) = ORA.op (ORA.op x y) (ORA.op c1 c2) := by
      rw [← ORA.assoc (x := x), ORA.assoc (x := c1), ORA.comm (x := c1) (y := y),
          ← ORA.assoc (x := y), ORA.assoc (x := x)]
    rw [h1, ← ORA.assoc (x := ORA.op x y), ← ORA.assoc (x := c1)]

theorem ownUCMRA_valid {Extra : Nat → Iris.GFunctor} (i : GType)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    [Iris.ORA.Discrete (SlotElemFor Extra i)]
    (γ : GName) (x : SlotElemFor Extra i) :
    ownUCMRA (Extra := Extra) i γ x ⊢ (⌜✓ x⌝ : MtIPropFor Extra) := by
  intro n r ⟨c, hc⟩
  have hvs := getUCMRASlot_validN i γ r.property
  rw [hc] at hvs
  exact Iris.ORA.Discrete.discrete_valid (ORA.validN_op_left (ORA.validN_of_le (Nat.zero_le _) hvs))

theorem ownUCMRA_coreId_pers {Extra : Nat → Iris.GFunctor} (i : GType)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [IsTotal (SlotElemFor Extra i)] [OrdInc (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    (γ : GName) (x : SlotElemFor Extra i) [CoreId x] :
    ownUCMRA (Extra := Extra) i γ x ⊢ □ ownUCMRA (Extra := Extra) i γ x := by
  intro n r ⟨c, hc⟩
  have hcore : ORA.core x = x := ORA.coreId_iff_core_eq_self.mp inferInstance
  have hslot : getUCMRASlot i γ (ORA.core r.val) = ORA.core (getUCMRASlot i γ r.val) :=
    getUCMRASlot_core i γ r.val
  have hmono : ORA.core x ≼ ORA.core (getUCMRASlot i γ r.val) := by
    have hx : ORA.pcore x = some (ORA.core x) := ORA.pcore_eq_core x
    obtain ⟨cy, hcy, hinc⟩ := ORA.pcore_mono' ⟨c, hc⟩ hx
    rw [ORA.pcore_eq_core] at hcy
    exact (Option.some.inj hcy) ▸ hinc
  rw [hcore, ← hslot] at hmono
  exact ⟨(Iris.BI.Affine.affine (P := ownUCMRA (Extra := Extra) i γ x)) n r ⟨c, hc⟩, hmono⟩

theorem ownUCMRA_update {Extra : Nat → Iris.GFunctor} (i : GType)
    [HasUnit (SlotElemFor Extra i)] [Unital (SlotElemFor Extra i)]
    [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    (γ : GName) {x y : SlotElemFor Extra i}
    (hupd : x ~~> y) :
    ownUCMRA (Extra := Extra) i γ x ⊢ |==> ownUCMRA (Extra := Extra) i γ y := by
  intro n r ⟨c, hc⟩ k rf _ hvr
  have hslot_rf : getUCMRASlot i γ (r.val • rf) = x • (c • getUCMRASlot i γ rf) := by
    rw [getUCMRASlot_op, hc, ← ORA.assoc]
  have hvs := getUCMRASlot_validN i γ hvr
  rw [hslot_rf] at hvs
  have hvy : ✓{k} (y • (c • getUCMRASlot i γ rf)) :=
    hupd k (some (c • getUCMRASlot i γ rf)) hvs
  let r' : IResUR (MtGF Extra) := setSlot i γ (y • c) r.val
  refine ⟨r', ?_, ?_⟩
  · intro j m
    by_cases hj : j = i
    · subst hj
      by_cases hm : m = γ
      · subst hm
        have hlk : ((r' • rf) j).car m = some (y • c) • (rf j).car m := by
          change (r' j).car m • (rf j).car m = _
          simp [r', setSlot, genMap_alter_car_eq]
        rw [hlk]
        cases hrf_lk : (rf j).car m with
        | none =>
          have hrf0 : getUCMRASlot j m rf = HasUnit.unit := by simp [getUCMRASlot, hrf_lk]
          rw [hrf0, unital_unit_right_id] at hvy
          exact hvy
        | some z =>
          have hrfz : getUCMRASlot j m rf = z := by simp [getUCMRASlot, hrf_lk]
          rw [hrfz, ORA.assoc] at hvy
          exact hvy
      · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
        change ✓{k} ((r' j).car m • (rf j).car m)
        simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m)
      simpa [r', setSlot, hj] using hv0
  · refine ⟨c, ?_⟩
    unfold getUCMRASlot r' setSlot
    simp only [↓reduceDIte, genMap_alter_car_eq]

-- Expose the discrete unital CMRA mixins for each constant slot (`1..5, 7..11`) of `MtGF Extra`.
instance {Extra} : HasUnit (SlotElemFor Extra 1) := inferInstanceAs (HasUnit CoPsetDisj)
instance {Extra} : Unital (SlotElemFor Extra 1) := inferInstanceAs (Unital CoPsetDisj)
instance {Extra} : OrdIncN (SlotElemFor Extra 1) := inferInstanceAs (OrdIncN CoPsetDisj)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 1) := inferInstanceAs (Iris.OFE.Discrete CoPsetDisj)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 1) := inferInstanceAs (Iris.ORA.Discrete CoPsetDisj)

instance {Extra} : HasUnit (SlotElemFor Extra 2) := inferInstanceAs (HasUnit MtMachineUR)
instance {Extra} : Unital (SlotElemFor Extra 2) := inferInstanceAs (Unital MtMachineUR)
instance {Extra} : OrdInc (SlotElemFor Extra 2) := inferInstanceAs (OrdInc MtMachineUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 2) := inferInstanceAs (OrdIncN MtMachineUR)
instance {Extra} : IsTotal (SlotElemFor Extra 2) := inferInstanceAs (IsTotal MtMachineUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 2) := inferInstanceAs (Iris.OFE.Discrete MtMachineUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 2) := inferInstanceAs (Iris.ORA.Discrete MtMachineUR)

instance {Extra} : HasUnit (SlotElemFor Extra 3) := inferInstanceAs (HasUnit StopTraceUR)
instance {Extra} : Unital (SlotElemFor Extra 3) := inferInstanceAs (Unital StopTraceUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 3) := inferInstanceAs (OrdIncN StopTraceUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 3) := inferInstanceAs (Iris.OFE.Discrete StopTraceUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 3) := inferInstanceAs (Iris.ORA.Discrete StopTraceUR)

instance {Extra} : HasUnit (SlotElemFor Extra 4) := inferInstanceAs (HasUnit GhostUR)
instance {Extra} : Unital (SlotElemFor Extra 4) := inferInstanceAs (Unital GhostUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 4) := inferInstanceAs (OrdIncN GhostUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 4) := inferInstanceAs (Iris.OFE.Discrete GhostUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 4) := inferInstanceAs (Iris.ORA.Discrete GhostUR)

instance {Extra} : HasUnit (SlotElemFor Extra 5) := inferInstanceAs (HasUnit ExecModeUR)
instance {Extra} : Unital (SlotElemFor Extra 5) := inferInstanceAs (Unital ExecModeUR)
instance {Extra} : OrdInc (SlotElemFor Extra 5) := inferInstanceAs (OrdInc ExecModeUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 5) := inferInstanceAs (OrdIncN ExecModeUR)
instance {Extra} : IsTotal (SlotElemFor Extra 5) := inferInstanceAs (IsTotal ExecModeUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 5) := inferInstanceAs (Iris.OFE.Discrete ExecModeUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 5) := inferInstanceAs (Iris.ORA.Discrete ExecModeUR)

instance {Extra} : HasUnit (SlotElemFor Extra 7) := inferInstanceAs (HasUnit (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat)))
instance {Extra} : Unital (SlotElemFor Extra 7) := inferInstanceAs (Unital (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat)))
instance {Extra} : OrdIncN (SlotElemFor Extra 7) := inferInstanceAs (OrdIncN (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat)))
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 7) := inferInstanceAs (Iris.OFE.Discrete (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat)))
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 7) := inferInstanceAs (Iris.ORA.Discrete (Iris.ExclAuth.ExclAuthUR (A := DiscreteVal Nat)))

instance {Extra} : HasUnit (SlotElemFor Extra 8) := inferInstanceAs (HasUnit LaterCreditUR)
instance {Extra} : Unital (SlotElemFor Extra 8) := inferInstanceAs (Unital LaterCreditUR)
instance {Extra} : OrdInc (SlotElemFor Extra 8) := inferInstanceAs (OrdInc LaterCreditUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 8) := inferInstanceAs (OrdIncN LaterCreditUR)
instance {Extra} : IsTotal (SlotElemFor Extra 8) := inferInstanceAs (IsTotal LaterCreditUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 8) := inferInstanceAs (Iris.OFE.Discrete LaterCreditUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 8) := inferInstanceAs (Iris.ORA.Discrete LaterCreditUR)

instance {Extra} : HasUnit (SlotElemFor Extra 9) := inferInstanceAs (HasUnit SpawnUR)
instance {Extra} : Unital (SlotElemFor Extra 9) := inferInstanceAs (Unital SpawnUR)
instance {Extra} : OrdInc (SlotElemFor Extra 9) := inferInstanceAs (OrdInc SpawnUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 9) := inferInstanceAs (OrdIncN SpawnUR)
instance {Extra} : IsTotal (SlotElemFor Extra 9) := inferInstanceAs (IsTotal SpawnUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 9) := inferInstanceAs (Iris.OFE.Discrete SpawnUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 9) := inferInstanceAs (Iris.ORA.Discrete SpawnUR)

instance {Extra} : HasUnit (SlotElemFor Extra 10) := inferInstanceAs (HasUnit TraceChannelsUR)
instance {Extra} : Unital (SlotElemFor Extra 10) := inferInstanceAs (Unital TraceChannelsUR)
instance {Extra} : OrdInc (SlotElemFor Extra 10) := inferInstanceAs (OrdInc TraceChannelsUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 10) := inferInstanceAs (OrdIncN TraceChannelsUR)
instance {Extra} : IsTotal (SlotElemFor Extra 10) := inferInstanceAs (IsTotal TraceChannelsUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 10) := inferInstanceAs (Iris.OFE.Discrete TraceChannelsUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 10) := inferInstanceAs (Iris.ORA.Discrete TraceChannelsUR)

instance {Extra} : HasUnit (SlotElemFor Extra 11) := inferInstanceAs (HasUnit SpecStateUR)
instance {Extra} : Unital (SlotElemFor Extra 11) := inferInstanceAs (Unital SpecStateUR)
instance {Extra} : OrdInc (SlotElemFor Extra 11) := inferInstanceAs (OrdInc SpecStateUR)
instance {Extra} : OrdIncN (SlotElemFor Extra 11) := inferInstanceAs (OrdIncN SpecStateUR)
instance {Extra} : IsTotal (SlotElemFor Extra 11) := inferInstanceAs (IsTotal SpecStateUR)
instance {Extra} : Iris.OFE.Discrete (SlotElemFor Extra 11) := inferInstanceAs (Iris.OFE.Discrete SpecStateUR)
instance {Extra} : Iris.ORA.Discrete (SlotElemFor Extra 11) := inferInstanceAs (Iris.ORA.Discrete SpecStateUR)

def ownInvRaw {Extra : Nat → Iris.GFunctor} (x : InvElemFor Extra) : MtIPropFor Extra :=
  UPred.ownM (resAt 0 InvGName x)
def ownMaskRaw {Extra : Nat → Iris.GFunctor} (x : CoPsetDisj) : MtIPropFor Extra :=
  ownUCMRA 1 MaskGName x
def ownE {Extra : Nat → Iris.GFunctor} (E : CoPset) : MtIPropFor Extra :=
  ownMaskRaw (.set E)
def ownMachineRaw {Extra : Nat → Iris.GFunctor} (x : MtMachineUR) : MtIPropFor Extra :=
  ownUCMRA 2 MachineGName x
def ownMtStateAuth {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) : MtIPropFor Extra :=
  ownMachineRaw (●V (DiscreteVal.mk (ExecMode.conc, false, ms)))
def ownMtFrag {Extra : Nat → Iris.GFunctor} (f : MtMachineFrag) : MtIPropFor Extra :=
  ownMachineRaw (◯V f)
def ownStopTraceRaw {Extra : Nat → Iris.GFunctor} (x : StopTraceUR) : MtIPropFor Extra :=
  ownUCMRA 3 StopTraceGName x
def ownGhostRaw {Extra : Nat → Iris.GFunctor} (g : GhostUR) : MtIPropFor Extra :=
  ownUCMRA 4 GhostGName g
def ownMode {Extra : Nat → Iris.GFunctor} (m : ExecMode) : MtIPropFor Extra :=
  ownUCMRA 5 ModeGName (some (Iris.toAgree ⟨m⟩))
def ownExclNat {Extra : Nat → Iris.GFunctor} (γ : GName) (v : Nat) : MtIPropFor Extra :=
  UPred.ownM (resAt 6 γ (Iris.Excl.excl ⟨v⟩))
def ownAuthNat {Extra : Nat → Iris.GFunctor} (γ : GName) (n : Nat) : MtIPropFor Extra :=
  ownUCMRA 7 γ (Iris.ExclAuth.auth ⟨n⟩)
def ownFragNat {Extra : Nat → Iris.GFunctor} (γ : GName) (n : Nat) : MtIPropFor Extra :=
  ownUCMRA 7 γ (Iris.ExclAuth.frag ⟨n⟩)

theorem ownMtFrag_unit {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra) {} = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 2 MachineGName

theorem ownMtFrag_op {Extra : Nat → Iris.GFunctor} (a b : MtMachineFrag) :
    ownMtFrag (Extra := Extra) (a • b) = iprop(ownMtFrag a ∗ ownMtFrag b) :=
  ownUCMRA_op 2 MachineGName (◯V a) (◯V b)

theorem ownMtFrag_eq {Extra : Nat → Iris.GFunctor} (f : MtMachineFrag) :
    ownMtFrag (Extra := Extra) f = ownUCMRA 2 MachineGName (◯V f : MtMachineUR) := rfl

theorem ownMtFrag_coreId_pers {Extra : Nat → Iris.GFunctor} (f : MtMachineFrag)
    [Iris.ORA.CoreId f] :
    ownMtFrag (Extra := Extra) f ⊢ □ ownMtFrag f :=
  ownUCMRA_coreId_pers 2 MachineGName (◯V f : MtMachineUR)

/-- Agreement lemma for `concExclMonAtFrag`: in `.conc` mode, owning `concExclMonAtFrag tid ea sz`
    guarantees thread `tid`'s hardware exclusive monitor is either cleared (`none`) or matches
    `(ea, sz)` exactly (forbidding any mismatched `STXR` trap). -/
theorem ownMtStateAuth_concExclMonAt_agree {Extra : Nat → Iris.GFunctor}
    (ms : GhostMtState) (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (concExclMonAtFrag tid ea sz)) ⊢
      (⌜∀ ts, ms.threads tid = some ts → ts.exclMon = none ∨ ts.exclMon = some ⟨ea, sz⟩⌝ : MtIPropFor Extra) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hrel := (Iris.View.auth_one_op_frag_validN_iff (n := 0)).mp hv.validN
  intro ts hts
  have hc := hrel.2.2.2.2.2.2.2.1.2.1 tid ts hts
  simpa only [concExclMonAtFrag, BEq.rfl, ↓reduceIte, ExclMonAddrRelConc] using hc

/-- State-preserving update forgetting a concurrent exact reservation `concExclMonAtFrag tid ea sz`
    back to wildcard `atTid tid (fragExclMon none)` in `.conc` mode. -/
theorem ownMtStateAuth_forget_concExclMonAt {Extra : Nat → Iris.GFunctor}
    (ms : GhostMtState) (tid : Tid) (ea : BitVec 64) (sz : Nat) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (concExclMonAtFrag tid ea sz)) ⊢
      |==> iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragExclMon none))) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _, ← ownUCMRA_op 2 MachineGName _ _]
  exact ownUCMRA_update 2 MachineGName (mtMachine_forget_concExclMonAt (allowOom := false) (ms := ms) tid ea sz)

theorem mtDitRel_atTid (ms : GhostMtState) (tid : Tid) (f : MachineFrag) :
    MtDitRel ms (atTid tid f) := by
  intro t hne
  by_cases ht : t = tid
  · subst ht; simp [atTid, toThreadCpu] at hne
  · simp [atTid, ht] at hne

theorem ownE_empty {Extra : Nat → Iris.GFunctor} :
    ownE (Extra := Extra) ∅ = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 1 MaskGName

theorem ownE_union_of_disj {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    (h : coPsetDisjBool E1 E2 = true) :
    ownE (Extra := Extra) (E1 ∪ E2) = iprop(ownE E1 ∗ ownE E2) := by
  unfold ownE ownMaskRaw
  rw [← CoPsetDisj.op_set_of_disj h]
  exact ownUCMRA_op 1 MaskGName (.set E1) (.set E2)

theorem ownMode_pers {Extra : Nat → Iris.GFunctor} (m : ExecMode) :
    ownMode (Extra := Extra) m ⊢ □ ownMode m := by
  haveI : CoreId (some (Iris.toAgree (DiscreteVal.mk m))) := ⟨by
    change some (some (Iris.toAgree (DiscreteVal.mk m))) = some (some (Iris.toAgree (DiscreteVal.mk m)))
    rfl⟩
  exact ownUCMRA_coreId_pers 5 ModeGName (some (Iris.toAgree ⟨m⟩))

theorem ownMode_agree {Extra : Nat → Iris.GFunctor} (m1 m2 : ExecMode) :
    iprop(ownMode (Extra := Extra) m1 ∗ ownMode m2) ⊢ (⌜m1 = m2⌝ : MtIPropFor Extra) := by
  unfold ownMode
  rw [← ownUCMRA_op 5 ModeGName _ _]
  refine (ownUCMRA_valid 5 ModeGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hd : DiscreteVal.mk m1 = DiscreteVal.mk m2 :=
    Iris.OFE.Discrete.discrete_0 (Iris.Agree.toAgree_injN (Iris.Agree.op_invN (hv.validN (n := 0))))
  exact congrArg DiscreteVal.val hd

/-! ## 7. Slot 8: Later Credits (`LaterCreditUR`) -/

def ownLcRaw {Extra : Nat → Iris.GFunctor} (x : LaterCreditUR) : MtIPropFor Extra :=
  ownUCMRA 8 LcGName x

def ownLcAuth {Extra : Nat → Iris.GFunctor} (n : Nat) : MtIPropFor Extra :=
  ownLcRaw (lcAuth n)

def ownLcFrag {Extra : Nat → Iris.GFunctor} (n : Nat) : MtIPropFor Extra :=
  ownLcRaw (lcFrag n)

instance instTimelessOwnLcAuth {Extra : Nat → Iris.GFunctor} (n : Nat) :
    Iris.BI.Timeless (ownLcAuth (Extra := Extra) n) :=
  instTimelessOwnUCMRA 8 LcGName (lcAuth n)

instance instTimelessOwnLcFrag {Extra : Nat → Iris.GFunctor} (n : Nat) :
    Iris.BI.Timeless (ownLcFrag (Extra := Extra) n) :=
  instTimelessOwnUCMRA 8 LcGName (lcFrag n)

theorem ownLcFrag_zero {Extra : Nat → Iris.GFunctor} :
    ownLcFrag (Extra := Extra) 0 = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 8 LcGName

theorem ownLcFrag_op {Extra : Nat → Iris.GFunctor} (m n : Nat) :
    ownLcFrag (Extra := Extra) (m + n) = iprop(ownLcFrag m ∗ ownLcFrag n) := by
  unfold ownLcFrag ownLcRaw
  rw [lcFrag_op]
  exact ownUCMRA_op 8 LcGName (lcFrag m) (lcFrag n)

theorem ownLcAuth_frag_valid {Extra : Nat → Iris.GFunctor} (m n : Nat) :
    iprop(ownLcAuth (Extra := Extra) m ∗ ownLcFrag n) ⊢ (⌜n ≤ m⌝ : MtIPropFor Extra) := by
  unfold ownLcAuth ownLcFrag ownLcRaw
  rw [← ownUCMRA_op 8 LcGName _ _]
  exact (ownUCMRA_valid 8 LcGName _).trans
    (Iris.BI.pure_mono (lcAuth_op_lcFrag_valid_iff m n).mp)

theorem ownLc_alloc {Extra : Nat → Iris.GFunctor} (m n : Nat) :
    ownLcAuth (Extra := Extra) m ⊢ |==> iprop(ownLcAuth (m + n) ∗ ownLcFrag n) := by
  unfold ownLcAuth ownLcFrag ownLcRaw
  rw [← ownUCMRA_op 8 LcGName _ _]
  exact ownUCMRA_update 8 LcGName (lc_update_alloc m n)

theorem ownLc_consume {Extra : Nat → Iris.GFunctor} (m n : Nat) :
    iprop(ownLcAuth (Extra := Extra) (m + n) ∗ ownLcFrag n) ⊢ |==> ownLcAuth m := by
  unfold ownLcAuth ownLcFrag ownLcRaw
  rw [← ownUCMRA_op 8 LcGName _ _]
  exact ownUCMRA_update 8 LcGName (lc_update_consume m n)

theorem ownLc_consume_one {Extra : Nat → Iris.GFunctor} (m : Nat) :
    iprop(ownLcAuth (Extra := Extra) (m + 1) ∗ ownLcFrag 1) ⊢ |==> ownLcAuth m :=
  ownLc_consume m 1

/-! ## 8. Slot 9: View-Coupled Single- / Multi-Thread Spawn Token (`SpawnUR`) -/

def ownSpawnRaw {Extra : Nat → Iris.GFunctor} (x : SpawnUR) : MtIPropFor Extra :=
  ownUCMRA 9 SpawnGName x

def ownSpawnAuth {Extra : Nat → Iris.GFunctor} (isMulti : Bool) : MtIPropFor Extra :=
  ownSpawnRaw (spawnAuth isMulti)

def singleThread {Extra : Nat → Iris.GFunctor} (dq : Iris.DFrac) : MtIPropFor Extra :=
  ownSpawnRaw (spawnSingle dq)

def multiThreaded {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  ownSpawnRaw spawnMulti

instance instTimelessOwnSpawnAuth {Extra : Nat → Iris.GFunctor} (isMulti : Bool) :
    Iris.BI.Timeless (ownSpawnAuth (Extra := Extra) isMulti) :=
  instTimelessOwnUCMRA 9 SpawnGName (spawnAuth isMulti)

instance instTimelessSingleThread {Extra : Nat → Iris.GFunctor} (dq : Iris.DFrac) :
    Iris.BI.Timeless (singleThread (Extra := Extra) dq) :=
  instTimelessOwnUCMRA 9 SpawnGName (spawnSingle dq)

instance instTimelessMultiThreaded {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Timeless (multiThreaded (Extra := Extra)) :=
  instTimelessOwnUCMRA 9 SpawnGName spawnMulti

theorem singleThread_op {Extra : Nat → Iris.GFunctor} (dq1 dq2 : Iris.DFrac) :
    singleThread (Extra := Extra) (dq1 • dq2) = iprop(singleThread dq1 ∗ singleThread dq2) := by
  unfold singleThread ownSpawnRaw
  rw [spawnSingle_op]
  exact ownUCMRA_op 9 SpawnGName (spawnSingle dq1) (spawnSingle dq2)

theorem singleThread_discard {Extra : Nat → Iris.GFunctor} (q : Iris.Qp) :
    singleThread (Extra := Extra) (.own q) ⊢ |==> singleThread .discard :=
  ownUCMRA_update 9 SpawnGName (spawnSingle_discard_update q)

theorem singleThread_discard_pers {Extra : Nat → Iris.GFunctor} :
    singleThread (Extra := Extra) .discard ⊢ □ singleThread .discard :=
  ownUCMRA_coreId_pers 9 SpawnGName (spawnSingle .discard)

instance instPersistentSingleThreadDiscard {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (singleThread (Extra := Extra) .discard) where
  persistent := singleThread_discard_pers.trans Iris.BI.affinely_elim

theorem multiThreaded_pers {Extra : Nat → Iris.GFunctor} :
    multiThreaded (Extra := Extra) ⊢ □ multiThreaded :=
  ownUCMRA_coreId_pers 9 SpawnGName spawnMulti

instance instPersistentMultiThreaded {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (multiThreaded (Extra := Extra)) where
  persistent := multiThreaded_pers.trans Iris.BI.affinely_elim

theorem singleThread_multi_false {Extra : Nat → Iris.GFunctor} (dq : Iris.DFrac) :
    iprop(singleThread (Extra := Extra) dq ∗ multiThreaded) ⊢ (⌜False⌝ : MtIPropFor Extra) := by
  unfold singleThread multiThreaded ownSpawnRaw
  rw [← ownUCMRA_op 9 SpawnGName _ _]
  exact (ownUCMRA_valid 9 SpawnGName _).trans
    (Iris.BI.pure_mono (spawnSingle_multi_invalid dq))

theorem spawnAuth_false_multi_false {Extra : Nat → Iris.GFunctor} :
    iprop(ownSpawnAuth (Extra := Extra) false ∗ multiThreaded) ⊢ (⌜False⌝ : MtIPropFor Extra) := by
  unfold ownSpawnAuth multiThreaded ownSpawnRaw
  rw [← ownUCMRA_op 9 SpawnGName _ _]
  exact (ownUCMRA_valid 9 SpawnGName _).trans
    (Iris.BI.pure_mono spawnAuth_false_multi_invalid)

theorem spawnAuth_true_single_false {Extra : Nat → Iris.GFunctor} (dq : Iris.DFrac) :
    iprop(ownSpawnAuth (Extra := Extra) true ∗ singleThread dq) ⊢ (⌜False⌝ : MtIPropFor Extra) := by
  unfold ownSpawnAuth singleThread ownSpawnRaw
  rw [← ownUCMRA_op 9 SpawnGName _ _]
  exact (ownUCMRA_valid 9 SpawnGName _).trans
    (Iris.BI.pure_mono (spawnAuth_true_single_invalid dq))

theorem spawn_transition {Extra : Nat → Iris.GFunctor} :
    iprop(ownSpawnAuth (Extra := Extra) false ∗ singleThread (.own 1)) ⊢
      |==> iprop(ownSpawnAuth true ∗ multiThreaded) := by
  unfold ownSpawnAuth singleThread multiThreaded ownSpawnRaw
  rw [← ownUCMRA_op 9 SpawnGName _ _, ← ownUCMRA_op 9 SpawnGName _ _]
  exact ownUCMRA_update 9 SpawnGName spawn_transition_update

/-! ## 9. Slot 10: Orthogonal 4-Channel Effect Trace (`TraceChannelsUR`) -/

def ownTraceChanRaw {Extra : Nat → Iris.GFunctor} (x : TraceChannelsUR) : MtIPropFor Extra :=
  ownUCMRA 10 TraceChanGName x

def ownTraceChanAuth {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) (rem : Nat) :
    MtIPropFor Extra :=
  ownTraceChanRaw (traceChannelsAuth tr rem)

def effOwn {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) : MtIPropFor Extra :=
  ownTraceChanRaw (effChanOwn tr)

def effIgnored {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  ownTraceChanRaw effChanIgnored

def ctOwn {Extra : Nat → Iris.GFunctor} (ct : List Arm64.Effect) : MtIPropFor Extra :=
  ownTraceChanRaw (ctChanOwn ct)

def ctIgnored {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  ownTraceChanRaw ctChanIgnored

def syscOwn {Extra : Nat → Iris.GFunctor} (sy : List Arm64.SyscallEvent) : MtIPropFor Extra :=
  ownTraceChanRaw (syscChanOwn sy)

def syscIgnored {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  ownTraceChanRaw syscChanIgnored

def memCred {Extra : Nat → Iris.GFunctor} (k : Nat) : MtIPropFor Extra :=
  ownTraceChanRaw (memChanCred k)

def memCredUnbounded {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  ownTraceChanRaw memChanUnbounded

theorem effOwn_eq {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) :
    effOwn (Extra := Extra) tr = ownTraceChanRaw (effChanOwn tr) := rfl

theorem effIgnored_eq {Extra : Nat → Iris.GFunctor} :
    effIgnored (Extra := Extra) = ownTraceChanRaw effChanIgnored := rfl

theorem ctOwn_eq {Extra : Nat → Iris.GFunctor} (ct : List Arm64.Effect) :
    ctOwn (Extra := Extra) ct = ownTraceChanRaw (ctChanOwn ct) := rfl

theorem ctIgnored_eq {Extra : Nat → Iris.GFunctor} :
    ctIgnored (Extra := Extra) = ownTraceChanRaw ctChanIgnored := rfl

theorem syscOwn_eq {Extra : Nat → Iris.GFunctor} (sy : List Arm64.SyscallEvent) :
    syscOwn (Extra := Extra) sy = ownTraceChanRaw (syscChanOwn sy) := rfl

theorem syscIgnored_eq {Extra : Nat → Iris.GFunctor} :
    syscIgnored (Extra := Extra) = ownTraceChanRaw syscChanIgnored := rfl

theorem memCred_eq {Extra : Nat → Iris.GFunctor} (k : Nat) :
    memCred (Extra := Extra) k = ownTraceChanRaw (memChanCred k) := rfl

theorem memCredUnbounded_eq {Extra : Nat → Iris.GFunctor} :
    memCredUnbounded (Extra := Extra) = ownTraceChanRaw memChanUnbounded := rfl

instance instTimelessOwnTraceChanAuth {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) (rem : Nat) :
    Iris.BI.Timeless (ownTraceChanAuth (Extra := Extra) tr rem) :=
  instTimelessOwnUCMRA 10 TraceChanGName (traceChannelsAuth tr rem)

instance instTimelessEffOwn {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) :
    Iris.BI.Timeless (effOwn (Extra := Extra) tr) :=
  instTimelessOwnUCMRA 10 TraceChanGName (effChanOwn tr)

instance instTimelessEffIgnored {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Timeless (effIgnored (Extra := Extra)) :=
  instTimelessOwnUCMRA 10 TraceChanGName effChanIgnored

instance instTimelessCtOwn {Extra : Nat → Iris.GFunctor} (ct : List Arm64.Effect) :
    Iris.BI.Timeless (ctOwn (Extra := Extra) ct) :=
  instTimelessOwnUCMRA 10 TraceChanGName (ctChanOwn ct)

instance instTimelessCtIgnored {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Timeless (ctIgnored (Extra := Extra)) :=
  instTimelessOwnUCMRA 10 TraceChanGName ctChanIgnored

instance instTimelessSyscOwn {Extra : Nat → Iris.GFunctor} (sy : List Arm64.SyscallEvent) :
    Iris.BI.Timeless (syscOwn (Extra := Extra) sy) :=
  instTimelessOwnUCMRA 10 TraceChanGName (syscChanOwn sy)

instance instTimelessSyscIgnored {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Timeless (syscIgnored (Extra := Extra)) :=
  instTimelessOwnUCMRA 10 TraceChanGName syscChanIgnored

instance instTimelessMemCred {Extra : Nat → Iris.GFunctor} (k : Nat) :
    Iris.BI.Timeless (memCred (Extra := Extra) k) :=
  instTimelessOwnUCMRA 10 TraceChanGName (memChanCred k)

instance instTimelessMemCredUnbounded {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Timeless (memCredUnbounded (Extra := Extra)) :=
  instTimelessOwnUCMRA 10 TraceChanGName memChanUnbounded

theorem effOwn_discard {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) :
    effOwn (Extra := Extra) tr ⊢ |==> effIgnored :=
  ownUCMRA_update 10 TraceChanGName (effChan_discard tr)

theorem ctOwn_discard {Extra : Nat → Iris.GFunctor} (ct : List Arm64.Effect) :
    ctOwn (Extra := Extra) ct ⊢ |==> ctIgnored :=
  ownUCMRA_update 10 TraceChanGName (ctChan_discard ct)

theorem syscOwn_discard {Extra : Nat → Iris.GFunctor} (sy : List Arm64.SyscallEvent) :
    syscOwn (Extra := Extra) sy ⊢ |==> syscIgnored :=
  ownUCMRA_update 10 TraceChanGName (syscChan_discard sy)

theorem memCred_zero {Extra : Nat → Iris.GFunctor} :
    memCred (Extra := Extra) 0 = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 10 TraceChanGName

theorem memCred_op {Extra : Nat → Iris.GFunctor} (a b : Nat) :
    memCred (Extra := Extra) (a + b) = iprop(memCred a ∗ memCred b) := by
  unfold memCred ownTraceChanRaw
  rw [memChanCred_op]
  exact ownUCMRA_op 10 TraceChanGName (memChanCred a) (memChanCred b)

theorem memCred_discard_full {Extra : Nat → Iris.GFunctor} (tr : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ memCred rem) ⊢
      |==> iprop(ownTraceChanAuth tr 0 ∗ memCredUnbounded) := by
  unfold ownTraceChanAuth memCred memCredUnbounded ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _, ← ownUCMRA_op 10 TraceChanGName _ _]
  exact ownUCMRA_update 10 TraceChanGName (memChan_discard_full tr rem)

theorem effIgnored_pers {Extra : Nat → Iris.GFunctor} :
    effIgnored (Extra := Extra) ⊢ □ effIgnored :=
  ownUCMRA_coreId_pers 10 TraceChanGName effChanIgnored

instance instPersistentEffIgnored {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (effIgnored (Extra := Extra)) where
  persistent := effIgnored_pers.trans Iris.BI.affinely_elim

theorem ctIgnored_pers {Extra : Nat → Iris.GFunctor} :
    ctIgnored (Extra := Extra) ⊢ □ ctIgnored :=
  ownUCMRA_coreId_pers 10 TraceChanGName ctChanIgnored

instance instPersistentCtIgnored {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (ctIgnored (Extra := Extra)) where
  persistent := ctIgnored_pers.trans Iris.BI.affinely_elim

theorem syscIgnored_pers {Extra : Nat → Iris.GFunctor} :
    syscIgnored (Extra := Extra) ⊢ □ syscIgnored :=
  ownUCMRA_coreId_pers 10 TraceChanGName syscChanIgnored

instance instPersistentSyscIgnored {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (syscIgnored (Extra := Extra)) where
  persistent := syscIgnored_pers.trans Iris.BI.affinely_elim

theorem memCredUnbounded_pers {Extra : Nat → Iris.GFunctor} :
    memCredUnbounded (Extra := Extra) ⊢ □ memCredUnbounded :=
  ownUCMRA_coreId_pers 10 TraceChanGName memChanUnbounded

instance instPersistentMemCredUnbounded {Extra : Nat → Iris.GFunctor} :
    Iris.BI.Persistent (memCredUnbounded (Extra := Extra)) where
  persistent := memCredUnbounded_pers.trans Iris.BI.affinely_elim

theorem ownTraceChanAuth_effOwn_agree {Extra : Nat → Iris.GFunctor}
    (tr tr' : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ effOwn tr') ⊢ (⌜tr = tr'⌝ : MtIPropFor Extra) := by
  unfold ownTraceChanAuth effOwn ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _]
  exact (ownUCMRA_valid 10 TraceChanGName _).trans
    (Iris.BI.pure_mono (traceChannelsAuth_effChanOwn_valid_iff tr tr' rem).mp)

theorem ownTraceChanAuth_ctOwn_agree {Extra : Nat → Iris.GFunctor}
    (tr ct : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ ctOwn ct) ⊢
      (⌜Arm64.ctTrace? tr = some ct⌝ : MtIPropFor Extra) := by
  unfold ownTraceChanAuth ctOwn ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _]
  exact (ownUCMRA_valid 10 TraceChanGName _).trans
    (Iris.BI.pure_mono (traceChannelsAuth_ctChanOwn_valid_iff tr ct rem).mp)

theorem ownTraceChanAuth_syscOwn_agree {Extra : Nat → Iris.GFunctor}
    (tr : List Arm64.Effect) (sy : List Arm64.SyscallEvent) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ syscOwn sy) ⊢
      (⌜Arm64.syscallTrace tr = sy⌝ : MtIPropFor Extra) := by
  unfold ownTraceChanAuth syscOwn ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _]
  exact (ownUCMRA_valid 10 TraceChanGName _).trans
    (Iris.BI.pure_mono (traceChannelsAuth_syscChanOwn_valid_iff tr sy rem).mp)

theorem ownTraceChanAuth_memCred_valid {Extra : Nat → Iris.GFunctor}
    (tr : List Arm64.Effect) (rem k : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ memCred k) ⊢ (⌜k ≤ rem⌝ : MtIPropFor Extra) := by
  unfold ownTraceChanAuth memCred ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _]
  exact (ownUCMRA_valid 10 TraceChanGName _).trans
    (Iris.BI.pure_mono (traceChannelsAuth_memChanCred_valid_iff tr rem k).mp)

private theorem traceChannels_quad_eq
    (a : OptOutAuthUR (List Arm64.Effect))
    (b : OptOutAuthUR (Option (List Arm64.Effect)))
    (c : OptOutAuthUR (List Arm64.SyscallEvent))
    (d : MemBudgetUR) :
    ((a, b, c, d) : TraceChannelsUR) =
      injEffChan a • (injCtChan b • (injSyscChan c • injMemChan d)) := by
  apply Prod.ext
  · exact (uora_unit_right_id a).symm
  · apply Prod.ext
    · exact (UORA.unit_left_id.trans (uora_unit_right_id b)).symm
    · apply Prod.ext
      · exact (UORA.unit_left_id.trans (UORA.unit_left_id.trans (uora_unit_right_id c))).symm
      · exact (UORA.unit_left_id.trans (UORA.unit_left_id.trans UORA.unit_left_id)).symm

theorem ownTraceChanRaw_quad {Extra : Nat → Iris.GFunctor}
    (a : OptOutAuthUR (List Arm64.Effect))
    (b : OptOutAuthUR (Option (List Arm64.Effect)))
    (c : OptOutAuthUR (List Arm64.SyscallEvent))
    (d : MemBudgetUR) :
    ownTraceChanRaw (Extra := Extra) (a, b, c, d) =
      iprop(ownTraceChanRaw (injEffChan a) ∗ ownTraceChanRaw (injCtChan b) ∗
            ownTraceChanRaw (injSyscChan c) ∗ ownTraceChanRaw (injMemChan d)) := by
  unfold ownTraceChanRaw
  rw [traceChannels_quad_eq a b c d,
      ownUCMRA_op 10 TraceChanGName, ownUCMRA_op 10 TraceChanGName, ownUCMRA_op 10 TraceChanGName]

theorem traceChan_step {Extra : Nat → Iris.GFunctor}
    {tr delta : List Arm64.Effect} {rem rem' : Nat}
    {fEff fEff' : OptOutAuthUR (List Arm64.Effect)}
    {fCt fCt' : OptOutAuthUR (Option (List Arm64.Effect))}
    {fSysc fSysc' : OptOutAuthUR (List Arm64.SyscallEvent)}
    {fMem fMem' : MemBudgetUR}
    (hEff : optOutAuth tr • fEff ~~> optOutAuth (tr ++ delta) • fEff')
    (hCt : optOutAuth (Arm64.ctTrace? tr) • fCt ~~> optOutAuth (Arm64.ctTrace? (tr ++ delta)) • fCt')
    (hSysc : optOutAuth (Arm64.syscallTrace tr) • fSysc ~~>
      optOutAuth (Arm64.syscallTrace (tr ++ delta)) • fSysc')
    (hMem : memBudgetAuth (Arm64.memAccessBytes tr) rem • fMem ~~>
      memBudgetAuth (Arm64.memAccessBytes (tr ++ delta)) rem' • fMem') :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ ownTraceChanRaw (fEff, fCt, fSysc, fMem)) ⊢
      |==> iprop(ownTraceChanAuth (tr ++ delta) rem' ∗ ownTraceChanRaw (fEff', fCt', fSysc', fMem')) := by
  unfold ownTraceChanAuth ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _, ← ownUCMRA_op 10 TraceChanGName _ _]
  exact ownUCMRA_update 10 TraceChanGName (traceChannels_step hEff hCt hSysc hMem)

theorem traceChan_step_eff {Extra : Nat → Iris.GFunctor}
    {tr delta ct ctDelta : List Arm64.Effect} {rem : Nat}
    (hct : Arm64.ctTrace? tr = some ct) (hd : Arm64.ctTrace? delta = some ctDelta) :
    iprop(ownTraceChanAuth (Extra := Extra) tr (rem + Arm64.memAccessBytes delta) ∗
          (effOwn tr ∗ ctOwn ct ∗ syscOwn (Arm64.syscallTrace tr) ∗
           memCred (Arm64.memAccessBytes delta))) ⊢
      |==> iprop(ownTraceChanAuth (tr ++ delta) rem ∗
          (effOwn (tr ++ delta) ∗ ctOwn (ct ++ ctDelta) ∗
           syscOwn (Arm64.syscallTrace tr ++ Arm64.syscallTrace delta) ∗ memCred 0)) := by
  have hL := ownTraceChanRaw_quad (Extra := Extra) (optOutActive tr) (optOutActive (some ct))
    (optOutActive (Arm64.syscallTrace tr)) (memBudgetCred (Arm64.memAccessBytes delta))
  have hR := ownTraceChanRaw_quad (Extra := Extra) (optOutActive (tr ++ delta))
    (optOutActive (some (ct ++ ctDelta)))
    (optOutActive (Arm64.syscallTrace tr ++ Arm64.syscallTrace delta)) (memBudgetCred 0)
  unfold effOwn ctOwn syscOwn memCred effChanOwn ctChanOwn syscChanOwn memChanCred
  rw [← hL, ← hR]
  unfold ownTraceChanAuth ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _, ← ownUCMRA_op 10 TraceChanGName _ _]
  exact ownUCMRA_update 10 TraceChanGName (traceChannels_step_eff hct hd)

theorem traceChan_step_erased {Extra : Nat → Iris.GFunctor}
    (tr delta : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗
          (effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCredUnbounded)) ⊢
      |==> iprop(ownTraceChanAuth (tr ++ delta) rem ∗
          (effIgnored ∗ ctIgnored ∗ syscIgnored ∗ memCredUnbounded)) := by
  have hQ := ownTraceChanRaw_quad (Extra := Extra)
    (optOutIgnored (α := List Arm64.Effect))
    (optOutIgnored (α := Option (List Arm64.Effect)))
    (optOutIgnored (α := List Arm64.SyscallEvent))
    memBudgetUnbounded
  unfold effIgnored ctIgnored syscIgnored memCredUnbounded
    effChanIgnored ctChanIgnored syscChanIgnored memChanUnbounded
  rw [← hQ]
  unfold ownTraceChanAuth ownTraceChanRaw
  rw [← ownUCMRA_op 10 TraceChanGName _ _, ← ownUCMRA_op 10 TraceChanGName _ _]
  exact ownUCMRA_update 10 TraceChanGName (traceChannels_step_erased tr delta rem)

/-! ## 10. Slot 11: Specification-Program State (`SpecStateUR`) -/

def ownSpecStateRaw {Extra : Nat → Iris.GFunctor} (x : SpecStateUR) : MtIPropFor Extra :=
  ownUCMRA 11 SpecStateGName x

def ownSpecStateAuth {Extra : Nat → Iris.GFunctor} (ms : MtState) (k : Nat) : MtIPropFor Extra :=
  ownSpecStateRaw (specStateAuth ms k)

def ownSpecStateFrag {Extra : Nat → Iris.GFunctor} (ms : MtState) (k : Nat) : MtIPropFor Extra :=
  ownSpecStateRaw (specStateFrag ms k)

instance instTimelessOwnSpecStateAuth {Extra : Nat → Iris.GFunctor} (ms : MtState) (k : Nat) :
    Iris.BI.Timeless (ownSpecStateAuth (Extra := Extra) ms k) :=
  instTimelessOwnUCMRA 11 SpecStateGName (specStateAuth ms k)

instance instTimelessOwnSpecStateFrag {Extra : Nat → Iris.GFunctor} (ms : MtState) (k : Nat) :
    Iris.BI.Timeless (ownSpecStateFrag (Extra := Extra) ms k) :=
  instTimelessOwnUCMRA 11 SpecStateGName (specStateFrag ms k)

theorem ownSpecState_agree {Extra : Nat → Iris.GFunctor}
    (ms1 ms2 : MtState) (k1 k2 : Nat) :
    iprop(ownSpecStateAuth (Extra := Extra) ms1 k1 ∗ ownSpecStateFrag ms2 k2) ⊢
      (⌜ms1 = ms2 ∧ k1 = k2⌝ : MtIPropFor Extra) := by
  unfold ownSpecStateAuth ownSpecStateFrag ownSpecStateRaw
  rw [← ownUCMRA_op 11 SpecStateGName _ _]
  exact (ownUCMRA_valid 11 SpecStateGName _).trans (Iris.BI.pure_mono specState_agree)

theorem ownSpecState_update {Extra : Nat → Iris.GFunctor}
    (ms1 ms2 ms' : MtState) (k1 k2 k' : Nat) :
    iprop(ownSpecStateAuth (Extra := Extra) ms1 k1 ∗ ownSpecStateFrag ms2 k2) ⊢
      |==> iprop(ownSpecStateAuth ms' k' ∗ ownSpecStateFrag ms' k') := by
  unfold ownSpecStateAuth ownSpecStateFrag ownSpecStateRaw
  rw [← ownUCMRA_op 11 SpecStateGName _ _, ← ownUCMRA_op 11 SpecStateGName _ _]
  exact ownUCMRA_update 11 SpecStateGName (specState_update ms1 ms2 ms' k1 k2 k')

/-! ## 11. Slot 12: Impredicative Saved Propositions (`SavedPropOF`) -/

abbrev SavedPropMapFor (Extra : Nat → Iris.GFunctor) :=
  GenMap (Agree (Later (IPre (MtGF Extra))))

def ownSavedPropRaw {Extra : Nat → Iris.GFunctor} (m : SavedPropMapFor Extra) : MtIPropFor Extra :=
  UPred.ownM (resAt 12 SavedPropGName m)

def savedPropEncode {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) :
    Iris.Agree (Iris.Later (Iris.IPre (MtGF Extra))) :=
  Iris.toAgree (Iris.Later.next (IProp.unfold (MtGF Extra) P))

def savedProp {Extra : Nat → Iris.GFunctor} (γ : GName) (P : MtIPropFor Extra) : MtIPropFor Extra :=
  ownSavedPropRaw (GenMap.singleton γ (savedPropEncode P))

private instance instCoreIdSavedPropMap {Extra : Nat → Iris.GFunctor}
    (γ : GName) (P : MtIPropFor Extra) :
    CoreId (GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra) := by
  refine ⟨OFE.eq_dist.mpr fun n => ?_⟩
  rw [ORA.pcore_eq_core]
  change some (ORA.core (GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra)) ≡{n}≡
    some (GenMap.singleton γ (savedPropEncode P))
  intro k
  change ORA.core ((GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra).car k) ≡{n}≡
    (GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra).car k
  by_cases hk : k = γ
  · subst hk
    simp only [GenMap.singleton_map_in]
    exact OFE.Dist.rfl
  · simp only [GenMap.singleton_map_none hk]
    exact OFE.Dist.rfl

instance instPersistentSavedProp {Extra : Nat → Iris.GFunctor}
    (γ : GName) (P : MtIPropFor Extra) :
    Iris.BI.Persistent (savedProp γ P) := by
  unfold savedProp ownSavedPropRaw
  haveI : CoreId (resAt (Extra := Extra) 12 SavedPropGName (GenMap.singleton γ (savedPropEncode P))) :=
    resAt_coreIdFor
  exact UPred.ownM_persistent _

private theorem ordN_of_inc' {α : Type _} [ORA α] [IncOrd α] {n : Nat} {a b : α} (h : a ≼ b) :
    a ≼ₒ{n} b :=
  ORA.ordN_of_ord n (IncOrd.inc_ord h)

theorem savedProp_persistent {Extra : Nat → Iris.GFunctor}
    (γ : GName) (P : MtIPropFor Extra) :
    savedProp γ P ⊢ □ savedProp γ P :=
  Iris.BI.and_intro Iris.BI.Affine.affine (Iris.BI.Persistent.persistent (P := savedProp γ P))

theorem savedProp_alloc {Extra : Nat → Iris.GFunctor} (P : MtIPropFor Extra) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, savedProp γ P) := by
  intro n r _ k rf _ hvr
  let m1 : SavedPropMapFor Extra :=
    match (r.val 12).car SavedPropGName with | none => GenMap.empty | some m => m
  let m2 : SavedPropMapFor Extra :=
    match (rf 12).car SavedPropGName with | none => GenMap.empty | some m => m
  obtain ⟨N1, hN1⟩ := m1.bound
  obtain ⟨N2, hN2⟩ := m2.bound
  let γ : GName := max N1 N2
  have hm1γ : m1.car γ = none := hN1 γ (Nat.le_max_left _ _)
  have hm2γ : m2.car γ = none := hN2 γ (Nat.le_max_right _ _)
  let m1' : SavedPropMapFor Extra := m1.alter γ (some (savedPropEncode P))
  let r' : IResUR (MtGF Extra) := setSlot 12 SavedPropGName m1' r.val
  refine ⟨r', ?_, savedProp γ P, ⟨γ, rfl⟩, ?_⟩
  · intro j u
    by_cases hj : j = 12
    · subst hj
      by_cases hu : u = SavedPropGName
      · subst hu
        change ✓{k} ((r' 12).car SavedPropGName • (rf 12).car SavedPropGName)
        simp only [r', setSlot, ↓reduceDIte, genMap_alter_car_eq]
        have hv0 : ✓{k} ((r.val 12).car SavedPropGName • (rf 12).car SavedPropGName) :=
          hvr 12 SavedPropGName
        cases hrf : (rf 12).car SavedPropGName with
        | none =>
          intro idx
          by_cases hidx : idx = γ
          · subst hidx
            simp only [m1', genMap_alter_car_eq]
            exact Iris.Agree.toAgree_validN (n := k) (a := Iris.Later.next (IProp.unfold (MtGF Extra) P))
          · simp only [m1', genMap_alter_car_ne _ hidx]
            cases hr : (r.val 12).car SavedPropGName with
            | none =>
              have hempty : m1.car idx = none := by simp [m1, hr, GenMap.empty_map_lookup]
              rw [hempty]; trivial
            | some mv =>
              rw [hr, hrf] at hv0
              have hm1_eq : m1 = mv := by simp [m1, hr]
              rw [hm1_eq]
              exact hv0 idx
        | some mv2 =>
          intro idx
          change ✓{k} (m1'.car idx • mv2.car idx)
          by_cases hidx : idx = γ
          · subst hidx
            have hmv2γ : mv2.car γ = none := by simpa [m2, hrf] using hm2γ
            simp only [m1', genMap_alter_car_eq, hmv2γ]
            exact Iris.Agree.toAgree_validN (n := k) (a := Iris.Later.next (IProp.unfold (MtGF Extra) P))
          · simp only [m1', genMap_alter_car_ne _ hidx]
            cases hr : (r.val 12).car SavedPropGName with
            | none =>
              rw [hr, hrf] at hv0
              have hempty : m1.car idx = none := by simp [m1, hr, GenMap.empty_map_lookup]
              rw [hempty]
              exact hv0 idx
            | some mv1 =>
              rw [hr, hrf] at hv0
              have hm1_eq : m1 = mv1 := by simp [m1, hr]
              rw [hm1_eq]
              exact hv0 idx
      · have hv0 : ✓{k} ((r.val 12).car u • (rf 12).car u) := hvr 12 u
        change ✓{k} ((r' 12).car u • (rf 12).car u)
        simpa [r', setSlot, genMap_alter_car_ne _ hu] using hv0
    · have hv0 : ✓{k} ((r.val j).car u • (rf j).car u) := hvr j u
      change ✓{k} ((r' j).car u • (rf j).car u)
      simpa [r', setSlot, hj] using hv0
  · change resAt (Extra := Extra) 12 SavedPropGName (GenMap.singleton γ (savedPropEncode P)) ≼ₒ{k} r'
    intro j u
    by_cases hj : j = 12
    · subst hj
      by_cases hu : u = SavedPropGName
      · subst hu
        simp only [resAt, r', setSlot, ↓reduceDIte, GenMap.singleton_map_in, genMap_alter_car_eq]
        refine Or.inr (ordN_of_inc' ⟨m1, ?_⟩)
        apply GenMap.ext
        funext idx
        change m1'.car idx = (GenMap.singleton γ (savedPropEncode P)).car idx • m1.car idx
        by_cases hidx : idx = γ
        · subst hidx
          simp [m1', genMap_alter_car_eq, GenMap.singleton_map_in, hm1γ, ORA.op, optionOp]
        · simp [m1', genMap_alter_car_ne _ hidx, GenMap.singleton_map_none hidx, ORA.op, optionOp]
      · simp only [resAt, r', setSlot, ↓reduceDIte, GenMap.singleton_map_none hu, genMap_alter_car_ne _ hu]
        exact ordN_of_inc' ⟨(r.val 12).car u, rfl⟩
    · simp only [resAt, r', setSlot, hj, ↓reduceDIte, GenMap.empty_map_lookup]
      exact ordN_of_inc' ⟨(r.val j).car u, rfl⟩

theorem savedProp_agree {Extra : Nat → Iris.GFunctor}
    (γ : GName) (P Q : MtIPropFor Extra) :
    iprop(savedProp γ P ∗ savedProp γ Q) ⊢ iprop(▷ (P ∗-∗ Q)) := by
  intro n x h
  cases n with
  | zero => exact fun _ hm => absurd hm (Nat.not_lt_zero _)
  | succ k =>
    have hcomb : (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt 12 SavedPropGName
          ((GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra) •
            GenMap.singleton γ (savedPropEncode Q))) : MtIPropFor Extra) (k + 1) x := by
      rw [resAt_op]
      exact (UPred.ownM_op _ _).mpr (k + 1) x h
    have hval : ✓{k + 1} (resAt (Extra := Extra) 12 SavedPropGName
        ((GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra) •
          GenMap.singleton γ (savedPropEncode Q))) :=
      UPred.ownM_valid _ (k + 1) x hcomb
    have hv0 : ✓{k + 1} ((GenMap.singleton γ (savedPropEncode P) : SavedPropMapFor Extra) •
        GenMap.singleton γ (savedPropEncode Q)) :=
      resAt_validN.mp hval
    have hvγ : ✓{k + 1} (savedPropEncode P • savedPropEncode Q) := by
      have h0 := hv0 γ
      change ✓{k + 1} ((GenMap.singleton γ (savedPropEncode P)).car γ •
        (GenMap.singleton γ (savedPropEncode Q)).car γ) at h0
      simp only [GenMap.singleton_map_in] at h0
      exact h0
    have hdist_later : Iris.Later.next (IProp.unfold (MtGF Extra) P) ≡{k + 1}≡
        Iris.Later.next (IProp.unfold (MtGF Extra) Q) :=
      Iris.Agree.toAgree_op_validN_iff_dist.mp hvγ
    have hdist_pre : IProp.unfold (MtGF Extra) P ≡{k}≡ IProp.unfold (MtGF Extra) Q :=
      hdist_later k (Nat.lt_succ_self k)
    have hdist_pq : P ≡{k}≡ Q := by
      rw [← IProp.fold_unfold (MtGF Extra) P, ← IProp.fold_unfold (MtGF Extra) Q]
      exact (IProp.fold (MtGF Extra)).ne.ne hdist_pre
    intro m hm
    have hmk : m ≤ k := Nat.le_of_lt_succ hm
    constructor
    · intro j r' hj hv hp
      have hjk : j ≤ k := Nat.le_trans hj hmk
      exact Q.mono ((hdist_pq j r' hjk (ORA.validN_op_right hv)).mp hp)
        (ordN_of_inc' ⟨x.val, ORA.comm (x := x.val) (y := r')⟩) SIdx.le_refl
    · intro j r' hj hv hq
      have hjk : j ≤ k := Nat.le_trans hj hmk
      exact P.mono ((hdist_pq j r' hjk (ORA.validN_op_right hv)).mpr hq)
        (ordN_of_inc' ⟨x.val, ORA.comm (x := x.val) (y := r')⟩) SIdx.le_refl

/-! ## 12. Open User-Extensible Base Cameras (`InConstG`, `ownInG`, `singleExtra`) -/

/-- Typeclass witnessing that user extension `Extra` stores constant camera `A` at slot `slot`
    (global `MtGF Extra` slot `slot + 14`). -/
class InConstG (Extra : Nat → Iris.GFunctor) (A : Type) [Iris.UCMRA A] where
  slot : Nat
  eq : Extra slot = ⟨constOF A⟩

section CastG

local instance (g : Iris.GFunctor) : RFunctorContractive g.F := g.contractive

def castToG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (a : A) : g.F X X :=
  cast (congrArg (fun f : Iris.GFunctor => f.F X X) h).symm a

def castFromG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (x : g.F X X) : A :=
  cast (congrArg (fun f : Iris.GFunctor => f.F X X) h) x

private theorem castFromG_castToG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (a : A) :
    castFromG (X := X) h (castToG (X := X) h a) = a := by
  subst h; rfl

private theorem castToG_castFromG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (x : g.F X X) :
    castToG (X := X) h (castFromG (X := X) h x) = x := by
  subst h; rfl

private theorem castFromG_op {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (x y : g.F X X) :
    castFromG (X := X) h (x • y) = castFromG (X := X) h x • castFromG (X := X) h y := by
  subst h; rfl

private theorem castFromG_core {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (x : g.F X X) :
    castFromG (X := X) h (ORA.core x) = ORA.core (castFromG (X := X) h x) := by
  subst h; rfl

private theorem castFromG_pcore {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (x : g.F X X) :
    (ORA.pcore x).map (castFromG (X := X) h) = ORA.pcore (castFromG (X := X) h x) := by
  subst h
  change Option.map id (ORA.pcore x) = ORA.pcore x
  exact congrFun Option.map_id (ORA.pcore x)

private theorem castFromG_validN {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) {n : Nat} {x : g.F X X} (hv : ✓{n} x) :
    ✓{n} castFromG (X := X) h x := by
  subst h; exact hv

private theorem castToG_validN {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) {n : Nat} {a : A} (hv : ✓{n} a) :
    ✓{n} castToG (X := X) h a := by
  subst h; exact hv

private theorem castToG_op {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) (a b : A) :
    castToG (X := X) h (a • b) = castToG (X := X) h a • castToG (X := X) h b := by
  subst h; rfl

private theorem castToG_dist {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) {n : Nat} {a b : A} (hd : a ≡{n}≡ b) :
    castToG (X := X) h a ≡{n}≡ castToG (X := X) h b := by
  subst h; exact hd

private theorem castFromG_dist {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) {n : Nat} {x y : g.F X X} (hd : x ≡{n}≡ y) :
    castFromG (X := X) h x ≡{n}≡ castFromG (X := X) h y := by
  subst h; exact hd

private theorem castFromG_ordN {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor}
    (h : g = ⟨constOF A⟩) {n : Nat} {x y : g.F X X} (ho : x ≼ₒ{n} y) :
    castFromG (X := X) h x ≼ₒ{n} castFromG (X := X) h y := by
  subst h; exact ho

/-- Extract the element at `(slot inst.slot + 14, γ)` in `IResUR (MtGF Extra)`, defaulting `none`
    to `UORA.unit : A`. -/
def getInGSlot {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    (γ : GName) (r : IResUR (MtGF Extra)) : A :=
  match (r (inst.slot + 14)).car γ with
  | none => UORA.unit
  | some x => castFromG inst.eq x

private theorem getInGSlot_op {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) (r1 r2 : IResUR (MtGF Extra)) :
    getInGSlot (A := A) γ (r1 • r2) = getInGSlot (A := A) γ r1 • getInGSlot (A := A) γ r2 := by
  unfold getInGSlot
  have hlk : ((r1 • r2) (inst.slot + 14)).car γ =
      (r1 (inst.slot + 14)).car γ • (r2 (inst.slot + 14)).car γ := rfl
  rw [hlk]
  cases h1 : (r1 (inst.slot + 14)).car γ with
  | none =>
    cases h2 : (r2 (inst.slot + 14)).car γ with
    | none => exact (UORA.unit_left_id (α := A)).symm
    | some y => exact (UORA.unit_left_id (α := A)).symm
  | some x =>
    cases h2 : (r2 (inst.slot + 14)).car γ with
    | none => exact (uora_unit_right_id (castFromG inst.eq x)).symm
    | some y => exact castFromG_op inst.eq x y

private theorem getInGSlot_core {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) (r : IResUR (MtGF Extra)) :
    getInGSlot (A := A) γ (ORA.core r) = ORA.core (getInGSlot (A := A) γ r) := by
  unfold getInGSlot
  have hlk : ((ORA.core r) (inst.slot + 14)).car γ = ORA.core ((r (inst.slot + 14)).car γ) := rfl
  rw [hlk]
  cases h1 : (r (inst.slot + 14)).car γ with
  | none =>
    have hcu : ORA.core (UORA.unit : A) = UORA.unit := by
      have hp : ORA.pcore (UORA.unit : A) = some UORA.unit := UORA.pcore_unit
      rw [ORA.pcore_eq_core] at hp
      exact Option.some.inj hp
    exact hcu.symm
  | some x =>
    change (match ORA.pcore x with | none => UORA.unit | some c => castFromG inst.eq c) =
      ORA.core (castFromG inst.eq x)
    have hp := castFromG_pcore inst.eq x
    rw [ORA.pcore_eq_core (castFromG inst.eq x)] at hp
    cases hpx : ORA.pcore x with
    | none => rw [hpx] at hp; cases hp
    | some c =>
      rw [hpx] at hp
      exact Option.some.inj hp

private theorem getInGSlot_validN {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) {n : Nat} {r : IResUR (MtGF Extra)} (hv : ✓{n} r) :
    ✓{n} getInGSlot (A := A) γ r := by
  unfold getInGSlot
  have hi : ✓{n} ((r (inst.slot + 14)).car γ) := hv (inst.slot + 14) γ
  cases h1 : (r (inst.slot + 14)).car γ with
  | none => exact (UORA.unit_valid (α := A)).validN
  | some x =>
    rw [h1] at hi
    exact castFromG_validN inst.eq hi

theorem getInGSlot_of_ordN {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) {n : Nat} {r1 r2 : IResUR (MtGF Extra)}
    (hord : r1 ≼ₒ{n} r2) :
    getInGSlot (A := A) γ r1 ≼ₒ{n} getInGSlot (A := A) γ r2 := by
  have hgi : (r1 (inst.slot + 14)).car γ ≼ₒ{n} (r2 (inst.slot + 14)).car γ :=
    hord (inst.slot + 14) γ
  unfold getInGSlot
  cases h1 : (r1 (inst.slot + 14)).car γ with
  | none =>
    exact ordN_of_inc' ⟨getInGSlot γ r2, (UORA.unit_left_id (α := A)).symm⟩
  | some x =>
    cases h2 : (r2 (inst.slot + 14)).car γ with
    | none =>
      rw [h1, h2] at hgi
      exact False.elim hgi
    | some y =>
      rw [h1, h2] at hgi
      cases hgi with
      | inl hd => exact ORA.ordN_of_dist (castFromG_dist inst.eq hd)
      | inr ho => exact castFromG_ordN inst.eq ho

/-- Unit-normalized ownership of `a : A` at ghost name `γ` inside any user-registered base camera
    `InConstG Extra A`. Works for arbitrary (discrete or step-indexed) `Iris.UCMRA A`. -/
def ownInG {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    (γ : GName) (a : A) : MtIPropFor Extra where
  holds := fun n r => a ≼ₒ{n} getInGSlot γ r.val
  mono := fun h hord hle =>
    ORA.ordN_trans (ORA.ordN_of_ordN_le hle h) (getInGSlot_of_ordN γ hord)

theorem ownInG_unit {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) :
    ownInG (Extra := Extra) (A := A) γ UORA.unit = (iprop(emp) : MtIPropFor Extra) :=
  Iris.BI.BiEntails.to_eq
    ⟨Iris.BI.Affine.affine,
     fun _ r _ => ordN_of_inc' ⟨getInGSlot γ r.val, (UORA.unit_left_id (α := A)).symm⟩⟩

theorem ownInG_op {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) (a b : A) :
    ownInG (Extra := Extra) γ (a • b) = iprop(ownInG γ a ∗ ownInG γ b) := by
  apply Iris.BI.BiEntails.to_eq
  constructor
  · intro n r hord
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
    cases hlk : (r.val (inst.slot + 14)).car γ with
    | none =>
      have hunit : getInGSlot (A := A) γ r.val = UORA.unit := by simp [getInGSlot, hlk]
      rw [hunit] at hc
      refine ⟨r.val, UORA.unit, ?_, ?_, ?_⟩
      · rw [uora_unit_right_id]
      · refine Iris.IncOrd.incN_ordN ⟨b • c, ?_⟩
        rw [hunit]
        exact hc.trans (OFE.Dist.of_eq (ORA.assoc (x := a) (y := b) (z := c)).symm)
      · have hu : getInGSlot (A := A) γ (UORA.unit : IResUR (MtGF Extra)) = UORA.unit := by
          simp [getInGSlot, UORA.unit, GenMap.empty_map_lookup]
        refine Iris.IncOrd.incN_ordN ⟨a • c, ?_⟩
        rw [hu]
        exact hc.trans (OFE.Dist.of_eq (by rw [ORA.comm (x := a), ← ORA.assoc]))
    | some w =>
      let r1 : IResUR (MtGF Extra) := setSlot (inst.slot + 14) γ (castToG inst.eq a) r.val
      let r2 : IResUR (MtGF Extra) := resAt (inst.slot + 14) γ (castToG inst.eq (b • c))
      have hdist : r1 • r2 ≡{n}≡ r.val := by
        intro j k
        by_cases hj : j = inst.slot + 14
        · subst hj
          by_cases hk : k = γ
          · subst hk
            have hw : getInGSlot (A := A) k r.val = castFromG inst.eq w := by
              simp [getInGSlot, hlk]
            rw [hw] at hc
            change (r1 (inst.slot + 14)).car k • (r2 (inst.slot + 14)).car k ≡{n}≡
              (r.val (inst.slot + 14)).car k
            rw [hlk]
            simp only [r1, r2, setSlot, resAt, ↓reduceDIte, genMap_alter_car_eq, GenMap.singleton_map_in]
            change some (ORA.op (castToG inst.eq a) (castToG inst.eq (b • c))) ≡{n}≡ some w
            rw [← castToG_op inst.eq, ORA.assoc, ← castToG_castFromG inst.eq w]
            exact castToG_dist inst.eq hc.symm
          · change (r1 (inst.slot + 14)).car k • (r2 (inst.slot + 14)).car k ≡{n}≡
              (r.val (inst.slot + 14)).car k
            simp only [r1, r2, setSlot, resAt, ↓reduceDIte, genMap_alter_car_ne _ hk, GenMap.singleton_map_none hk]
            cases (r.val (inst.slot + 14)).car k <;> exact OFE.Dist.rfl
        · change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
          simp only [r1, r2, setSlot, resAt, hj, ↓reduceDIte, GenMap.empty_map_lookup]
          cases (r.val j).car k <;> exact OFE.Dist.rfl
      refine ⟨r1, r2, ORA.ordN_of_dist hdist, ?_, ?_⟩
      · have h1 : getInGSlot (A := A) γ r1 = a := by
          unfold getInGSlot r1 setSlot
          simp only [↓reduceDIte, genMap_alter_car_eq, castFromG_castToG]
        change a ≼ₒ{n} getInGSlot (A := A) γ r1
        rw [h1]
      · have h2 : getInGSlot (A := A) γ r2 = b • c := by
          unfold getInGSlot r2 resAt
          simp only [↓reduceDIte, GenMap.singleton_map_in, castFromG_castToG]
        change b ≼ₒ{n} getInGSlot (A := A) γ r2
        rw [h2]
        exact ordN_of_inc' ⟨c, rfl⟩
  · intro n r ⟨r1, r2, hord, h1, h2⟩
    obtain ⟨c1, hc1⟩ := OrdIncN.ordN_incN h1
    obtain ⟨c2, hc2⟩ := OrdIncN.ordN_incN h2
    have hop : a • b ≼ₒ{n} getInGSlot (A := A) γ r1 • getInGSlot (A := A) γ r2 := by
      refine Iris.IncOrd.incN_ordN ⟨c1 • c2, ?_⟩
      have hd1 : getInGSlot (A := A) γ r1 • getInGSlot (A := A) γ r2 ≡{n}≡
          (a • c1) • getInGSlot (A := A) γ r2 := by
        rw [ORA.comm (x := getInGSlot (A := A) γ r1), ORA.comm (x := a • c1)]
        exact ORA.op_ne.ne hc1
      have hd2 : (a • c1) • getInGSlot (A := A) γ r2 ≡{n}≡ (a • c1) • (b • c2) :=
        ORA.op_ne.ne hc2
      refine (hd1.trans hd2).trans (OFE.Dist.of_eq ?_)
      rw [← ORA.assoc (x := a), ORA.assoc (x := c1), ORA.comm (x := c1) (y := b),
          ← ORA.assoc (x := b), ORA.assoc (x := a)]
    rw [← getInGSlot_op] at hop
    exact ORA.ordN_trans hop (getInGSlot_of_ordN γ hord)

theorem ownInG_valid {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [Iris.ORA.Discrete A] [inst : InConstG Extra A] (γ : GName) (a : A) :
    ownInG (Extra := Extra) γ a ⊢ (⌜✓ a⌝ : MtIPropFor Extra) := by
  intro n r hord
  have hvs := getInGSlot_validN (A := A) γ r.property
  have hva : ✓{n} a := ORA.validN_of_ordN hord hvs
  exact Iris.ORA.Discrete.discrete_valid (ORA.validN_of_le (Nat.zero_le _) hva)

theorem ownInG_coreId_pers {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) (a : A) [CoreId a] :
    ownInG (Extra := Extra) γ a ⊢ □ ownInG γ a := by
  intro n r hord
  have hcore : ORA.core a = a := ORA.coreId_iff_core_eq_self.mp inferInstance
  have hslot : getInGSlot (A := A) γ (ORA.core r.val) = ORA.core (getInGSlot γ r.val) :=
    getInGSlot_core γ r.val
  have hmono : ORA.core a ≼ₒ{n} ORA.core (getInGSlot γ r.val) := ORA.core_ordN_core hord
  rw [hcore, ← hslot] at hmono
  exact ⟨(Iris.BI.Affine.affine (P := ownInG (Extra := Extra) γ a)) n r hord, hmono⟩

instance instPersistentOwnInG {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) (a : A) [CoreId a] :
    Iris.BI.Persistent (ownInG (Extra := Extra) γ a) where
  persistent := (ownInG_coreId_pers γ a).trans Iris.BI.affinely_elim

instance instTimelessOwnInG {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [Iris.OFE.Discrete A] [inst : InConstG Extra A] (γ : GName) (a : A) :
    Iris.BI.Timeless (ownInG (Extra := Extra) γ a) where
  timeless := by
    intro n r h
    cases n with
    | zero => exact Or.inl fun _ hm => absurd hm (Nat.not_lt_zero _)
    | succ m =>
      right
      obtain ⟨c, hc⟩ := OrdIncN.ordN_incN (h m (Nat.lt_succ_self m))
      have heq : getInGSlot (A := A) γ r.val = a • c :=
        Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
      exact ordN_of_inc' ⟨c, heq⟩

theorem ownInG_update {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] (γ : GName) {a b : A} (hupd : a ~~> b) :
    ownInG (Extra := Extra) γ a ⊢ |==> ownInG γ b := by
  intro n r hord k rf hkn hvr
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN (ORA.ordN_of_ordN_le hkn hord)
  have hslot_rf : getInGSlot (A := A) γ (r.val • rf) ≡{k}≡ a • (c • getInGSlot (A := A) γ rf) := by
    rw [getInGSlot_op]
    have hd : getInGSlot (A := A) γ r.val • getInGSlot (A := A) γ rf ≡{k}≡
        (a • c) • getInGSlot (A := A) γ rf := by
      rw [ORA.comm (x := getInGSlot (A := A) γ r.val), ORA.comm (x := a • c)]
      exact ORA.op_ne.ne hc
    exact hd.trans (OFE.Dist.of_eq ORA.assoc.symm)
  have hvs := getInGSlot_validN (A := A) γ hvr
  have hvs' : ✓{k} (a • (c • getInGSlot (A := A) γ rf)) :=
    ORA.validN_ne hslot_rf hvs
  have hvy : ✓{k} (b • (c • getInGSlot (A := A) γ rf)) :=
    hupd k (some (c • getInGSlot (A := A) γ rf)) hvs'
  let r' : IResUR (MtGF Extra) := setSlot (inst.slot + 14) γ (castToG inst.eq (b • c)) r.val
  refine ⟨r', ?_, ?_⟩
  · intro j m
    by_cases hj : j = inst.slot + 14
    · subst hj
      by_cases hm : m = γ
      · subst hm
        have hlk : ((r' • rf) (inst.slot + 14)).car m =
            some (castToG inst.eq (b • c)) • (rf (inst.slot + 14)).car m := by
          change (r' (inst.slot + 14)).car m • (rf (inst.slot + 14)).car m = _
          simp [r', setSlot, genMap_alter_car_eq]
        rw [hlk]
        cases hrf_lk : (rf (inst.slot + 14)).car m with
        | none =>
          have hrf0 : getInGSlot (A := A) m rf = UORA.unit := by simp [getInGSlot, hrf_lk]
          rw [hrf0, uora_unit_right_id] at hvy
          exact castToG_validN inst.eq hvy
        | some z =>
          have hrfz : getInGSlot (A := A) m rf = castFromG inst.eq z := by
            simp [getInGSlot, hrf_lk]
          rw [hrfz, ORA.assoc] at hvy
          change ✓{k} (ORA.op (castToG inst.eq (b • c)) z)
          rw [← castToG_castFromG inst.eq z, ← castToG_op inst.eq]
          exact castToG_validN inst.eq hvy
      · have hv0 : ✓{k} ((r.val (inst.slot + 14)).car m • (rf (inst.slot + 14)).car m) :=
          hvr (inst.slot + 14) m
        change ✓{k} ((r' (inst.slot + 14)).car m • (rf (inst.slot + 14)).car m)
        simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m)
      simpa [r', setSlot, hj] using hv0
  · have hslot : getInGSlot (A := A) γ r' = b • c := by
      unfold getInGSlot r' setSlot
      simp only [↓reduceDIte, genMap_alter_car_eq, castFromG_castToG]
    change b ≼ₒ{k} getInGSlot (A := A) γ r'
    rw [hslot]
    exact ordN_of_inc' ⟨c, rfl⟩

theorem ownInG_alloc {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A]
    [inst : InConstG Extra A] {a : A} (hva : ✓ a) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, ownInG (Extra := Extra) γ a) := by
  intro n r _ k rf _ hvr
  let s : GType := inst.slot + 14
  obtain ⟨N1, hN1⟩ := (r.val s).bound
  obtain ⟨N2, hN2⟩ := (rf s).bound
  let γ : GName := max N1 N2
  have hrfγ : (rf s).car γ = none := hN2 γ (Nat.le_max_right _ _)
  let r' : IResUR (MtGF Extra) := setSlot s γ (castToG inst.eq a) r.val
  refine ⟨r', ?_, ownInG (Extra := Extra) γ a, ⟨γ, rfl⟩, ?_⟩
  · intro j m
    by_cases hj : j = s
    · subst hj
      by_cases hm : m = γ
      · subst hm
        change ✓{k} ((r' s).car γ • (rf s).car γ)
        simp only [r', setSlot, ↓reduceDIte, genMap_alter_car_eq, hrfγ]
        exact castToG_validN inst.eq hva.validN
      · have hv0 : ✓{k} ((r.val s).car m • (rf s).car m) := hvr s m
        change ✓{k} ((r' s).car m • (rf s).car m)
        simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m)
      simpa [r', setSlot, hj] using hv0
  · have hslot : getInGSlot (A := A) γ r' = a := by
      unfold getInGSlot r' setSlot
      simp only [s, ↓reduceDIte, genMap_alter_car_eq, castFromG_castToG]
    change a ≼ₒ{k} getInGSlot (A := A) γ r'
    rw [hslot]

end CastG

/-- Convenience 1-slot user extension plugging a single custom camera `A` into slot 14. -/
@[reducible] def singleExtra (A : Type) [Iris.UCMRA A] : Nat → Iris.GFunctor
  | 0 => ⟨constOF A⟩
  | _ => ⟨constOF Unit⟩

instance instInConstGSingleExtra (A : Type) [Iris.UCMRA A] : InConstG (singleExtra A) A where
  slot := 0
  eq := rfl

/-! ## 13. Explicit-`tid` Resource Helpers (`ditOwnAt`) -/

/-- Explicit-`tid` ownership of thread `tid`'s `PSTATE.DIT` flag with discardable fraction `dq`. -/
def ditOwnAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    MtIPropFor Extra :=
  ownMtFrag (ditFragAt tid dq d)

instance instTimelessDitOwnAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    Iris.BI.Timeless (ditOwnAt (Extra := Extra) tid dq d) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (ditFragAt tid dq d))

theorem ditOwnAt_op {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq1 dq2 : Iris.DFrac) (d : Bool) :
    ditOwnAt (Extra := Extra) tid (dq1 • dq2) d = iprop(ditOwnAt tid dq1 d ∗ ditOwnAt tid dq2 d) := by
  unfold ditOwnAt
  rw [ditFragAt_op, ownMtFrag_op]

theorem ditOwnAt_discard {Extra : Nat → Iris.GFunctor} (tid : Tid) (dq : Iris.DFrac) (d : Bool) :
    ditOwnAt (Extra := Extra) tid dq d ⊢ |==> ditOwnAt tid .discard d :=
  ownUCMRA_update 2 MachineGName (mtMachine_discard_dit tid dq d)

theorem ditOwnAt_discard_pers {Extra : Nat → Iris.GFunctor} (tid : Tid) (d : Bool) :
    ditOwnAt (Extra := Extra) tid .discard d ⊢ □ ditOwnAt tid .discard d := by
  haveI : CoreId (◯V (ditFragAt tid .discard d) : MtMachineUR) := Iris.View.instCoreIdFrag
  exact ownUCMRA_coreId_pers 2 MachineGName (◯V (ditFragAt tid .discard d))

instance instPersistentDitOwnAtDiscard {Extra : Nat → Iris.GFunctor} (tid : Tid) (d : Bool) :
    Iris.BI.Persistent (ditOwnAt (Extra := Extra) tid .discard d) where
  persistent := (ditOwnAt_discard_pers tid d).trans Iris.BI.affinely_elim

theorem ditOwnAt_agree {Extra : Nat → Iris.GFunctor}
    (tid : Tid) (dq1 dq2 : Iris.DFrac) (d1 d2 : Bool) :
    iprop(ditOwnAt (Extra := Extra) tid dq1 d1 ∗ ditOwnAt tid dq2 d2) ⊢
      (⌜d1 = d2⌝ : MtIPropFor Extra) := by
  unfold ditOwnAt ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have ⟨a, hvr⟩ := (Iris.View.frag_validN_iff (R := MtMachineViewRel) (n := 0)).mp (hv.validN (n := 0))
  have hvfrag : ✓ (ditFragAt tid dq1 d1 • ditFragAt tid dq2 d2) :=
    mtMachineRelPropOom_valid hvr.2.2.1
  have hvdit : ✓ (Iris.DFracAgree.mk dq1 (DiscreteVal.mk d1) • Iris.DFracAgree.mk dq2 (DiscreteVal.mk d2)) := by
    have h0 := (hvfrag.1 tid).2.2.2.2.2.2.1
    simp only [MtMachineFrag.op_threads, ditFragAt, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_dit, ThreadCpuFrag.ditFrag] at h0
    exact h0
  exact congrArg DiscreteVal.val (Iris.DFracAgree.op_valid.mp hvdit).2

/-! ## 14. Monotone-Invalidation LL/SC Reservation Ownership (`ownExclMonAuth`, `exclMonAt`) -/

/-- Authoritative exclusive-monitor interpretation coupled to `ms : GhostMtState` (Slot 13). -/
def ownExclMonAuth {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) : MtIPropFor Extra :=
  ownUCMRA 13 ExclMonGName (●V (DiscreteVal.mk ms))

/-- Per-thread exclusive ownership of thread `tid`'s tracked LL/SC reservation `r` (Slot 13). -/
def exclMonAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (r : ExclRes) : MtIPropFor Extra :=
  ownUCMRA 13 ExclMonGName (◯V (exclMonSingleton tid r))

instance instTimelessOwnExclMonAuth {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    Iris.BI.Timeless (ownExclMonAuth (Extra := Extra) ms) :=
  instTimelessOwnUCMRA 13 ExclMonGName (●V (DiscreteVal.mk ms))

instance instTimelessExclMonAt {Extra : Nat → Iris.GFunctor} (tid : Tid) (r : ExclRes) :
    Iris.BI.Timeless (exclMonAt (Extra := Extra) tid r) :=
  instTimelessOwnUCMRA 13 ExclMonGName (◯V (exclMonSingleton tid r))

theorem exclMon_init_valid {ms : GhostMtState} (hnext : mainTid < ms.nextTid) :
    ✓ ((●V (DiscreteVal.mk ms) : ExclMonUR) • (◯V (exclMonSingleton mainTid none) : ExclMonUR)) := by
  refine ORA.valid_iff_validN.mpr fun n => ?_
  refine (Iris.View.auth_one_op_frag_validN_iff (R := ExclMonViewRel) (n := n)).mpr fun t => ?_
  by_cases ht : t = mainTid
  · subst ht; simp [exclMonSingleton, hnext]
  · simp [exclMonSingleton, ht]

private theorem exclMon_auth_unit_eq (ms : GhostMtState) :
    (●V (DiscreteVal.mk ms) : ExclMonUR) =
      (●V (DiscreteVal.mk ms) : ExclMonUR) • (◯V (UORA.unit : ExclMonFrag) : ExclMonUR) :=
  (ORA.comm.trans (UORA.unit_left_id (α := ExclMonUR))).symm

theorem exclMon_exclusive {Extra : Nat → Iris.GFunctor} (tid : Tid) (r1 r2 : ExclRes) :
    iprop(exclMonAt (Extra := Extra) tid r1 ∗ exclMonAt tid r2) ⊢ ⌜False⌝ := by
  unfold exclMonAt
  rw [← ownUCMRA_op 13 ExclMonGName]
  refine (ownUCMRA_valid 13 ExclMonGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hfrag : ((◯V (exclMonSingleton tid r1) : ExclMonUR) •
      (◯V (exclMonSingleton tid r2) : ExclMonUR)) =
      (◯V (exclMonSingleton tid r1 • exclMonSingleton tid r2) : ExclMonUR) := rfl
  rw [hfrag] at hv
  obtain ⟨_, hr⟩ := (Iris.View.frag_validN_iff (R := ExclMonViewRel) (n := 0)).mp
    (hv.validN (n := 0))
  have ht := hr tid
  simp only [ExclMonFrag.op_atTid, exclMonSingleton, ↓reduceIte, optExclRes_some_op_some] at ht

theorem exclMon_drop {Extra : Nat → Iris.GFunctor} (tid : Tid) (r : ExclRes) :
    exclMonAt (Extra := Extra) tid r ⊢ |==> exclMonAt tid none := by
  unfold exclMonAt
  refine ownUCMRA_update 13 ExclMonGName
    (Iris.View.frag_update (R := ExclMonViewRel) fun ms _ bf hrel t => ?_)
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid] at ht ⊢
  by_cases h : t = tid
  · subst h
    simp only [exclMonSingleton, ↓reduceIte] at ht ⊢
    cases hbf : bf.atTid t with
    | none => rw [hbf, optExclRes_op_none] at ht; rw [optExclRes_op_none]; exact ⟨ht.1, trivial⟩
    | some e => rw [hbf, optExclRes_some_op_some] at ht; exact False.elim ht
  · simp only [exclMonSingleton, h, ↓reduceIte] at ht ⊢; exact ht

theorem exclMon_agree {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hts : ms.threads tid = some ts) :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid (some (addr, bs))) ⊢
      ⌜ExclMonMatches ms ts addr bs⌝ := by
  unfold ownExclMonAuth exclMonAt
  rw [← ownUCMRA_op 13 ExclMonGName]
  refine (ownUCMRA_valid 13 ExclMonGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hr := (Iris.View.auth_one_op_frag_validN_iff (R := ExclMonViewRel) (n := 0)).mp
    (hv.validN (n := 0))
  have ht := hr tid
  simp only [exclMonSingleton, ↓reduceIte] at ht
  exact ht.2 ts hts

private theorem exclMonMatches_of_ro {ms ms' : GhostMtState} {t : Tid} {addr : BitVec 64}
    {bs : List (BitVec 8)} (hmem : ms'.shared.mem = ms.shared.mem)
    (hmon : ExclMonPreservedOrCleared ms ms')
    (hprev : ∀ ts, ms.threads t = some ts → ExclMonMatches ms ts addr bs) :
    ∀ ts', ms'.threads t = some ts' → ExclMonMatches ms' ts' addr bs := by
  intro ts' hts'
  rcases hmon t ts' hts' with hnone | ⟨ts, hts, heq⟩
  · exact Or.inl hnone
  · rcases hprev ts hts with hnone | ⟨hm, hread⟩
    · exact Or.inl (heq.trans hnone)
    · exact Or.inr ⟨heq.trans hm, fun i hi => by rw [hmem]; exact hread i hi⟩

theorem exclMon_step_ro {Extra : Nat → Iris.GFunctor} {ms ms' : GhostMtState}
    (hmem : ms'.shared.mem = ms.shared.mem)
    (hnext : ms.nextTid ≤ ms'.nextTid)
    (hmon : ExclMonPreservedOrCleared ms ms') :
    ownExclMonAuth (Extra := Extra) ms ⊢ |==> ownExclMonAuth ms' := by
  unfold ownExclMonAuth
  refine ownUCMRA_update 13 ExclMonGName ?_
  rw [exclMon_auth_unit_eq ms, exclMon_auth_unit_eq ms']
  refine Iris.View.auth_one_op_frag_update (R := ExclMonViewRel) fun _ bf hrel t => ?_
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid, ExclMonFrag.unit_eq, optExclRes_none_op] at ht ⊢
  cases hbf : bf.atTid t with
  | none => trivial
  | some e =>
    rw [hbf] at ht
    cases e with
    | invalid => exact False.elim ht
    | excl r =>
      refine ⟨Nat.lt_of_lt_of_le ht.1 hnext, ?_⟩
      cases hr : r.val with
      | none => trivial
      | some p =>
        have ht2 := ht.2
        rw [hr] at ht2
        exact exclMonMatches_of_ro hmem hmon ht2

theorem exclMon_step_write {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {r : ExclRes} :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
      |==> iprop(ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon true) ∗
                 exclMonAt tid none) := by
  unfold ownExclMonAuth exclMonAt
  rw [← ownUCMRA_op 13 ExclMonGName, ← ownUCMRA_op 13 ExclMonGName]
  refine ownUCMRA_update 13 ExclMonGName ?_
  refine Iris.View.auth_one_op_frag_update (R := ExclMonViewRel) fun _ bf hrel t => ?_
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid] at ht ⊢
  by_cases h : t = tid
  · subst h
    simp only [exclMonSingleton, ↓reduceIte] at ht ⊢
    cases hbf : bf.atTid t with
    | none => rw [hbf, optExclRes_op_none] at ht; rw [optExclRes_op_none]; exact ⟨ht.1, trivial⟩
    | some e => rw [hbf, optExclRes_some_op_some] at ht; exact False.elim ht
  · simp only [exclMonSingleton, h, ↓reduceIte, optExclRes_none_op] at ht ⊢
    cases hbf : bf.atTid t with
    | none => trivial
    | some e =>
      rw [hbf] at ht
      cases e with
      | invalid => exact False.elim ht
      | excl rv =>
        refine ⟨ht.1, ?_⟩
        cases hrv : rv.val with
        | none => trivial
        | some p =>
          rcases p with ⟨addr, bs⟩
          have ht2 := ht.2
          rw [hrv] at ht2
          intro ts' hts'
          rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon true h] at hts'
          simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
          obtain ⟨ts0, hts0, rfl⟩ := hts'
          rcases ht2 ts0 hts0 with hnone | ⟨hm, hread⟩
          · exact Or.inl (by simp [ThreadState.invalidateExclMonIfChanged, hnone])
          · simp only [ExclMonMatches, ThreadState.invalidateExclMonIfChanged, hm]
            cases hchg : ThreadState.memChangedOnRange ms.shared.mem s'.mem addr bs.length with
            | true => simp
            | false =>
              right
              refine ⟨by simp, fun i hi => ?_⟩
              have heq := memChangedOnRange_false_read8 hchg i hi
              change s'.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi
              rw [← heq]; exact hread i hi

theorem exclMon_step_ldxr {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {addr : BitVec 64} {bs : List (BitVec 8)} {r : ExclRes}
    (hmem : s'.mem = ms.shared.mem)
    (hread : ∀ (i : Nat) (hi : i < bs.length),
      ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
      |==> iprop(ownExclMonAuth (ms.applyThreadSingle tid ts s' (some ⟨addr, bs.length⟩) false) ∗
                 exclMonAt tid (some (addr, bs))) := by
  unfold ownExclMonAuth exclMonAt
  rw [← ownUCMRA_op 13 ExclMonGName, ← ownUCMRA_op 13 ExclMonGName]
  refine ownUCMRA_update 13 ExclMonGName ?_
  refine Iris.View.auth_one_op_frag_update (R := ExclMonViewRel) fun _ bf hrel t => ?_
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid] at ht ⊢
  by_cases h : t = tid
  · subst h
    simp only [exclMonSingleton, ↓reduceIte] at ht ⊢
    cases hbf : bf.atTid t with
    | none =>
      rw [hbf, optExclRes_op_none] at ht; rw [optExclRes_op_none]
      refine ⟨ht.1, fun ts' hts' => ?_⟩
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'
      exact Or.inr ⟨rfl, fun i hi => by
        change s'.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi
        rw [hmem]; exact hread i hi⟩
    | some e => rw [hbf, optExclRes_some_op_some] at ht; exact False.elim ht
  · simp only [exclMonSingleton, h, ↓reduceIte, optExclRes_none_op] at ht ⊢
    cases hbf : bf.atTid t with
    | none => trivial
    | some e =>
      rw [hbf] at ht
      cases e with
      | invalid => exact False.elim ht
      | excl rv =>
        refine ⟨ht.1, ?_⟩
        cases hrv : rv.val with
        | none => trivial
        | some p =>
          rcases p with ⟨a0, b0⟩
          have ht2 := ht.2
          rw [hrv] at ht2
          intro ts' hts'
          rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' (some ⟨addr, bs.length⟩) false h] at hts'
          simp only [Bool.false_eq_true, ↓reduceIte] at hts'
          rcases ht2 ts' hts' with hnone | ⟨hm, hr0⟩
          · exact Or.inl hnone
          · exact Or.inr ⟨hm, fun i hi => by
              change s'.mem.read8 (a0 + BitVec.ofNat 64 i) = b0[i]'hi
              rw [hmem]; exact hr0 i hi⟩

theorem exclMon_step_clone {Extra : Nat → Iris.GFunctor} {ms ms' : GhostMtState}
    (hmem : ms'.shared.mem = ms.shared.mem)
    (hnext : ms'.nextTid = ms.nextTid + 1)
    (hmon : ExclMonPreservedOrCleared ms ms') :
    ownExclMonAuth (Extra := Extra) ms ⊢
      |==> iprop(ownExclMonAuth ms' ∗ exclMonAt ms.nextTid none) := by
  unfold ownExclMonAuth exclMonAt
  rw [← ownUCMRA_op 13 ExclMonGName]
  refine ownUCMRA_update 13 ExclMonGName ?_
  rw [exclMon_auth_unit_eq ms]
  refine Iris.View.auth_one_op_frag_update (R := ExclMonViewRel) fun _ bf hrel t => ?_
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid, ExclMonFrag.unit_eq, optExclRes_none_op] at ht
  simp only [ExclMonFrag.op_atTid]
  by_cases h : t = ms.nextTid
  · subst h
    simp only [exclMonSingleton, ↓reduceIte]
    cases hbf : bf.atTid ms.nextTid with
    | none =>
      rw [optExclRes_op_none]
      exact ⟨show ms.nextTid < ms'.nextTid by rw [hnext]; exact Nat.lt_succ_self _, trivial⟩
    | some e =>
      rw [hbf] at ht
      cases e with
      | invalid => exact False.elim ht
      | excl _ => exact False.elim (Nat.lt_irrefl _ ht.1)
  · simp only [exclMonSingleton, h, ↓reduceIte, optExclRes_none_op]
    cases hbf : bf.atTid t with
    | none => trivial
    | some e =>
      rw [hbf] at ht
      cases e with
      | invalid => exact False.elim ht
      | excl rv =>
        have ht1 : t < ms.nextTid := ht.1
        refine ⟨show t < ms'.nextTid by rw [hnext]; exact Nat.lt_succ_of_lt ht1, ?_⟩
        cases hrv : rv.val with
        | none => trivial
        | some p =>
          have ht2 := ht.2
          rw [hrv] at ht2
          exact exclMonMatches_of_ro hmem hmon ht2

theorem exclMon_step_apply_ro {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {r : ExclRes}
    (hmem : s'.mem = ms.shared.mem) :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
      |==> iprop(ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon false) ∗
                 exclMonAt tid none) := by
  unfold ownExclMonAuth exclMonAt
  rw [← ownUCMRA_op 13 ExclMonGName, ← ownUCMRA_op 13 ExclMonGName]
  refine ownUCMRA_update 13 ExclMonGName ?_
  refine Iris.View.auth_one_op_frag_update (R := ExclMonViewRel) fun _ bf hrel t => ?_
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid] at ht ⊢
  by_cases h : t = tid
  · subst h
    simp only [exclMonSingleton, ↓reduceIte] at ht ⊢
    cases hbf : bf.atTid t with
    | none => rw [hbf, optExclRes_op_none] at ht; rw [optExclRes_op_none]; exact ⟨ht.1, trivial⟩
    | some e => rw [hbf, optExclRes_some_op_some] at ht; exact False.elim ht
  · simp only [exclMonSingleton, h, ↓reduceIte, optExclRes_none_op] at ht ⊢
    cases hbf : bf.atTid t with
    | none => trivial
    | some e =>
      rw [hbf] at ht
      cases e with
      | invalid => exact False.elim ht
      | excl rv =>
        refine ⟨ht.1, ?_⟩
        cases hrv : rv.val with
        | none => trivial
        | some p =>
          rcases p with ⟨a0, b0⟩
          have ht2 := ht.2
          rw [hrv] at ht2
          intro ts' hts'
          rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon false h] at hts'
          simp only [Bool.false_eq_true, ↓reduceIte] at hts'
          rcases ht2 ts' hts' with hnone | ⟨hm, hr0⟩
          · exact Or.inl hnone
          · exact Or.inr ⟨hm, fun i hi => by
              change s'.mem.read8 (a0 + BitVec.ofNat 64 i) = b0[i]'hi
              rw [hmem]; exact hr0 i hi⟩

theorem exclMon_step_apply {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {r : ExclRes}
    (hmem : invOthers = false → s'.mem = ms.shared.mem) :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
      |==> iprop(ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 exclMonAt tid none) := by
  cases invOthers with
  | false => exact exclMon_step_apply_ro (hmem rfl)
  | true => exact exclMon_step_write

/-! ## 14. `Timeless` Instances for Discrete Built-In Slots -/

instance instTimelessOwnMtFrag {Extra : Nat → Iris.GFunctor} (f : MtMachineFrag) :
    Iris.BI.Timeless (ownMtFrag (Extra := Extra) f) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V f)

instance instTimelessOwnMtStateAuth {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    Iris.BI.Timeless (ownMtStateAuth (Extra := Extra) ms) :=
  instTimelessOwnUCMRA 2 MachineGName (●V (DiscreteVal.mk (ExecMode.conc, false, ms)))

instance instTimelessOwnAuthNat {Extra : Nat → Iris.GFunctor} (γ : GName) (v : Nat) :
    Iris.BI.Timeless (ownAuthNat (Extra := Extra) γ v) :=
  instTimelessOwnUCMRA 7 γ (Iris.ExclAuth.auth ⟨v⟩)

instance instTimelessOwnFragNat {Extra : Nat → Iris.GFunctor} (γ : GName) (v : Nat) :
    Iris.BI.Timeless (ownFragNat (Extra := Extra) γ v) :=
  instTimelessOwnUCMRA 7 γ (Iris.ExclAuth.frag ⟨v⟩)

instance instTimelessOwnStopTraceRaw {Extra : Nat → Iris.GFunctor} (st : StopTraceUR) :
    Iris.BI.Timeless (ownStopTraceRaw (Extra := Extra) st) :=
  instTimelessOwnUCMRA 3 StopTraceGName st

instance instTimelessOwnGhostRaw {Extra : Nat → Iris.GFunctor} (g : GhostUR) :
    Iris.BI.Timeless (ownGhostRaw (Extra := Extra) g) :=
  instTimelessOwnUCMRA 4 GhostGName g

instance instTimelessOwnMode {Extra : Nat → Iris.GFunctor} (m : ExecMode) :
    Iris.BI.Timeless (ownMode (Extra := Extra) m) :=
  instTimelessOwnUCMRA 5 ModeGName (some (Iris.toAgree ⟨m⟩))

instance instTimelessOwnExclNat {Extra : Nat → Iris.GFunctor} (γ : GName) (v : Nat) :
    Iris.BI.Timeless (ownExclNat (Extra := Extra) γ v) where
  timeless := by
    intro n r h
    cases n with
    | zero => exact Or.inl (fun _ hm => nomatch hm)
    | succ m =>
      right
      have hm := h m (Nat.lt_succ_self m)
      intro j k
      have hjk := hm j k
      by_cases hj : j = 6
      · subst hj
        by_cases hk : k = γ
        · subst hk
          simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at hjk ⊢
          change some (Iris.Excl.excl (DiscreteVal.mk v)) ≼ₒ{m} (r.val 6).car k at hjk
          cases hrv : (r.val 6).car k with
          | none => rw [hrv] at hjk; exact False.elim hjk
          | some e =>
            rw [hrv] at hjk
            cases hjk with
            | inl hd =>
              haveI : Iris.OFE.Discrete (SlotElemFor Extra 6) :=
                inferInstanceAs (Iris.OFE.Discrete (Iris.Excl (DiscreteVal Nat)))
              have heq : Iris.Excl.excl (DiscreteVal.mk v) = e :=
                Iris.OFE.Discrete.discrete_0 (hd.le (Nat.zero_le _))
              exact Or.inl (OFE.Dist.of_eq heq)
            | inr ho =>
              haveI : Iris.OFE.Discrete (SlotElemFor Extra 6) :=
                inferInstanceAs (Iris.OFE.Discrete (Iris.Excl (DiscreteVal Nat)))
              obtain ⟨c, hc⟩ := OrdIncN.ordN_incN ho
              have heq : e = Iris.Excl.excl (DiscreteVal.mk v) • c :=
                Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
              exact Or.inr (Ordered.ordN_of_ord (m + 1) (IncOrd.inc_ord ⟨c, heq⟩))
        · simp only [resAt, ↓reduceDIte, GenMap.singleton_map_none hk] at hjk ⊢
          exact Ordered.ordN_of_ord (m + 1) (IncOrd.inc_ord ⟨(r.val 6).car k, rfl⟩)
      · simp only [resAt, hj, ↓reduceDIte, GenMap.empty_map_lookup] at hjk ⊢
        exact Ordered.ordN_of_ord (m + 1) (IncOrd.inc_ord ⟨(r.val j).car k, rfl⟩)

end AtomSep.MtIris
