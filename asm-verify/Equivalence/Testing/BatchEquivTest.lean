/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import Equivalence.Testing.PilotElfKit
public import ProofLib.Arm64.Process.MtCompat

import Equivalence.Proofs.BatchEquiv
import ProofLib.Arm64.Process.ElfInit

/-!
# `Equivalence.Testing.BatchEquivTest`: End-to-End Tests for `Equivalence.Proofs.BatchEquiv`

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose**: Exercises `BatchEquiv` end-to-end on two distinct minimal static AArch64 `ET_EXEC`
  ELF64 binaries (`batchElfA` and `batchElfB`) built with `PilotElfKit.mkPilotElf`:
  1. Both binaries write `'A'` (`0x41`) to `stdout` via `SYS_write` and exit cleanly with code `0`
     via `SYS_exit_group` using different instruction sequences.
  2. Proves standalone `Arm64.Process.ElfRunsTo` theorems under `Program.pureMem` (both
     `.oomAllowed` and finite-budget `oom := False` forms).
  3. Lifts them in one call to `Equivalence.ElfInteractiveRefines` under `Observer.stdio` via:
     - `elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_oomTrue_and_budgeted` (`MemLimit.noLimit`),
     - `elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted` (model-mediated `MemLimit.noLimit`),
     - `elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_budgeted_scaled` (`MemLimit.scaled 2 0`),
     - `elfInteractiveRefines_of_elfRunsTo_budgeted_scaled` (model-mediated `MemLimit.scaled 2 0`).
-/

set_option autoImplicit false

namespace Equivalence.Testing.BatchEquivTest

open Arm64 Arm64.Process AsmCore AtomSep AtomSep.Process
open Equivalence Equivalence.Testing

/-! ## 1. Two Distinct Static ELF64 Binaries Writing `'A'` to `stdout` and Exiting `0` -/

/-- Reference binary `batchElfA`: stores `'A'` (`0x41`) to `pilotBufAddr`, calls `SYS_write(1, buf, 1)`,
    and calls `SYS_exit_group(0)`. -/
@[expose] public def batchWordsA : List (BitVec 32) :=
  [ wMovzX 1 0x41 1,    -- 0x400100: x1 := 0x410000 (pilotBufAddr)
    wMovzX 3 0x41 0,    -- 0x400104: x3 := 0x41 ('A')
    wStrb 3 1 0,        -- 0x400108: [x1] := 'A'
    wMovzX 0 1 0,       -- 0x40010c: x0 := 1 (stdout)
    wMovzX 2 1 0,       -- 0x400110: x2 := 1 (len)
    wMovzX 8 64 0,      -- 0x400114: x8 := SYS_write
    wSvc0,              -- 0x400118: svc #0
    wMovzX 0 0 0,       -- 0x40011c: x0 := 0
    wMovzX 8 94 0,      -- 0x400120: x8 := SYS_exit_group
    wSvc0 ]             -- 0x400124: svc #0

@[expose] public def batchElfA : List (BitVec 8) := mkPilotElf batchWordsA

/-- Candidate binary `batchElfB`: computes `'A'` as `0x40 + 1` and reorders register setup before
    calling `SYS_write(1, buf, 1)` and `SYS_exit_group(0)`. -/
@[expose] public def batchWordsB : List (BitVec 32) :=
  [ wMovzX 1 0x41 1,    -- 0x400100: x1 := 0x410000 (pilotBufAddr)
    wMovzX 3 0x40 0,    -- 0x400104: x3 := 0x40
    wAddXImm 3 3 1,     -- 0x400108: x3 := 0x41 ('A')
    wStrb 3 1 0,        -- 0x40010c: [x1] := 'A'
    wMovzX 2 1 0,       -- 0x400110: x2 := 1 (len)
    wMovzX 0 1 0,       -- 0x400114: x0 := 1 (stdout)
    wMovzX 8 64 0,      -- 0x400118: x8 := SYS_write
    wSvc0,              -- 0x40011c: svc #0
    wMovzX 8 94 0,      -- 0x400120: x8 := SYS_exit_group
    wMovzX 0 0 0,       -- 0x400124: x0 := 0
    wSvc0 ]             -- 0x400128: svc #0

@[expose] public def batchElfB : List (BitVec 8) := mkPilotElf batchWordsB

/-! ## 2. Compact ELF Parse & Decode Certificates -/

private def batchSpecOk (e : List (BitVec 8)) (instrs : List (BitVec 64 × Instr)) : Bool :=
  match ElfImage.parse e with
  | .error _ => false
  | .ok img =>
      let snap : Memory := ⟨Snapshot.loadCellAt img.segments⟩
      img.WellFormed &&
      decide (img.entry = pilotEntry) &&
      decide (img.brkStart = pilotBrkStart) &&
      decide (img.brkStart.toNat ≤ STACK_BASE_MIN) &&
      decide (snap.perm pilotBufAddr = some Perm.rw) &&
      decide (snap.isLazyFree pilotBufAddr = false) &&
      instrs.all fun p =>
        decide (0x400000 ≤ p.1.toNat) &&
        decide (p.1.toNat + 4 ≤ 0x401000) &&
        decide (Program.pureMem.fetchMem snap p.1 = some p.2)

private structure BatchParsed (e : List (BitVec 8)) (instrs : List (BitVec 64 × Instr)) (img : ElfImage) : Prop where
  hParse : ElfImage.parse e = .ok img
  hWf    : img.WellFormed = true
  hEntry : img.entry = pilotEntry
  hBrkLe : img.brkStart.toNat ≤ STACK_BASE_MIN
  hPerm0 : (⟨Snapshot.loadCellAt img.segments⟩ : Memory).perm pilotBufAddr = some Perm.rw
  hLazy0 : (⟨Snapshot.loadCellAt img.segments⟩ : Memory).isLazyFree pilotBufAddr = false
  hAll   : ∀ p ∈ instrs,
    0x400000 ≤ p.1.toNat ∧ p.1.toNat + 4 ≤ 0x401000 ∧
    Program.pureMem.fetchMem ⟨Snapshot.loadCellAt img.segments⟩ p.1 = some p.2

private theorem batchParsed_of_ok {e : List (BitVec 8)} {instrs : List (BitVec 64 × Instr)}
    (h : batchSpecOk e instrs = true) : ∃ img, BatchParsed e instrs img := by
  unfold batchSpecOk at h
  cases hP : ElfImage.parse e with
  | error _ => rw [hP] at h; cases h
  | ok img =>
      rw [hP] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hWf, hEntry⟩, _⟩, hBrkLe⟩, hp0⟩, hl0⟩, hAll⟩
      exact ⟨img,
        { hParse := hP
          hWf := hWf
          hEntry := hEntry
          hBrkLe := hBrkLe
          hPerm0 := hp0
          hLazy0 := hl0
          hAll := fun p hp => ⟨(hAll p hp).1.1, (hAll p hp).1.2, (hAll p hp).2⟩ }⟩

private theorem BatchParsed.fetch {e : List (BitVec 8)} {instrs : List (BitVec 64 × Instr)} {img : ElfImage}
    (P : BatchParsed e instrs img) {s : State} {pc : BitVec 64} {inst : Instr}
    (hRx : PilotRxLoaded img s.mem) (hPc : s.pc = pc)
    (k : Nat) (hAt : instrs[k]? = some (pc, inst)) :
    Program.pureMem.fetchMem s.mem s.pc = some inst := by
  have hMem : (pc, inst) ∈ instrs := List.mem_of_getElem? hAt
  have ⟨hLo, hHi, hSnap⟩ := P.hAll (pc, inst) hMem
  rw [hPc]
  exact (fetchMem_of_pilotRxLoaded hRx hLo hHi).trans hSnap

private def batchInstrsA : List (BitVec 64 × Instr) :=
  [ (0x400100#64, .moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16),
    (0x400104#64, .moveWide .W64 .MOVZ (.gpr 3#5) 0x41#16 0),
    (0x400108#64, .str .B8 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)),
    (0x40010c#64, .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0),
    (0x400110#64, .moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0),
    (0x400114#64, .moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0),
    (0x400118#64, .system false 0#16),
    (0x40011c#64, .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0),
    (0x400120#64, .moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0),
    (0x400124#64, .system false 0#16) ]

private def batchInstrsB : List (BitVec 64 × Instr) :=
  [ (0x400100#64, .moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16),
    (0x400104#64, .moveWide .W64 .MOVZ (.gpr 3#5) 0x40#16 0),
    (0x400108#64, .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 1#12 false),
    (0x40010c#64, .str .B8 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)),
    (0x400110#64, .moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0),
    (0x400114#64, .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0),
    (0x400118#64, .moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0),
    (0x40011c#64, .system false 0#16),
    (0x400120#64, .moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0),
    (0x400124#64, .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0),
    (0x400128#64, .system false 0#16) ]

private theorem batchSpecOkA : batchSpecOk batchElfA batchInstrsA = true := by decide +kernel
private theorem batchSpecOkB : batchSpecOk batchElfB batchInstrsB = true := by decide +kernel

/-! ## 3. Small `StepReachesTrace` Stepping Helpers -/

private theorem srt_pure {done : State → List Effect → Prop} {s s1 : State} {tr : List Effect}
    {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (heq : execInstPure inst s = s1)
    (hnext : StepReachesTrace Program.pureMem done s1 (tr ++ stepEffects Program.pureMem s s1))
    (hicache : ∀ a, s.icache a = .synced := by
      first
      | (intro _; rfl)
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_icache_of_eq; (with_reducible assumption); rfl))
    (hmov : s.sve.pendingMovprfx = none := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_pendingMovprfx_of_eq; (with_reducible assumption); rfl))
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    StepReachesTrace Program.pureMem done s tr := by
  have hiff : ∀ s', Step Program.pureMem s s' ↔ s' = s1 := fun s' => by
    rw [step_pure_iff hrun hfetch hnotSvc hicache hmov hdet, heq]
  exact StepReachesTrace.step hrun ⟨s1, (hiff s1).mpr rfl⟩
    (fun s' hs => (hiff s').mp hs ▸ hnext)

private theorem srt_svc {done : State → List Effect → Prop} {s s1 : State} {tr : List Effect}
    (hrun : s.status = .Running)
    (hiff : ∀ s', Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        s' = { s1 with sve := sve' })
    (hnext : ∀ sve' : SveState, sve'.vlLen = s.sve.vlLen → sve'.pendingMovprfx = none →
      StepReachesTrace Program.pureMem done { s1 with sve := sve' }
        (tr ++ stepEffects Program.pureMem s { s1 with sve := sve' }))
    (hmov : s.sve.pendingMovprfx = none := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_pendingMovprfx_of_eq; (with_reducible assumption); rfl)) :
    StepReachesTrace Program.pureMem done s tr :=
  StepReachesTrace.step hrun ⟨{ s1 with sve := s.sve }, (hiff _).mpr ⟨s.sve, rfl, hmov, rfl⟩⟩
    (fun s' hs => by
      obtain ⟨sve', hvl, hmp', rfl⟩ := (hiff s').mp hs
      exact hnext sve' hvl hmp')

private theorem pilotRx_write8_buf {img : ElfImage} {m : Memory}
    (hRx : PilotRxLoaded img m) (b : BitVec 8) :
    PilotRxLoaded img (m.write8 pilotBufAddr b) :=
  pilotRxLoaded_write8_of_ge hRx (by decide) b

private theorem canWrite_buf_of_perm {m : Memory}
    (hp : m.perm pilotBufAddr = some Perm.rw) :
    m.canWrite pilotBufAddr 1 = true := by
  simp only [Mem.canWrite, Mem.allPerm, hp]; rfl

private theorem canRead_write8_buf {m : Memory}
    (hp : m.perm pilotBufAddr = some Perm.rw) (b : BitVec 8) :
    (m.write8 pilotBufAddr b).canRead pilotBufAddr 1 = true := by
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.perm, Mem.metaReadable,
    Mem.write8, ↓reduceIte]
  simp only [Mem.perm] at hp
  cases hc : m.cells pilotBufAddr with
  | none => rw [hc] at hp; cases hp
  | some cell =>
    rcases cell with ⟨mp, _⟩
    cases mp with
    | none => rw [hc] at hp; cases hp
    | some pm =>
      rw [hc] at hp
      dsimp only at hp ⊢
      injection hp with hpm
      rw [hpm]; rfl

private theorem readBytes1_write8 (m : Memory) (a : BitVec 64) (b : BitVec 8) :
    (m.write8 a b).readBytes a 1 = [b] := by
  simp [Mem.readBytes, read8_write8_eq]

private theorem wrapSvc_rx {img : ElfImage} {s sRaw : State}
    (hRx : PilotRxLoaded img s.mem) (hMem : sRaw.mem = s.mem) (sve' : SveState) :
    PilotRxLoaded img ({ wrapSvcState s sRaw with sve := sve' }).mem := by
  intro a hLo hHi
  have h1 := hRx a hLo hHi
  change (wrapSvcState s sRaw).mem.cells a = _
  dsimp only [wrapSvcState]
  rw [hMem]
  split <;> exact h1

/-- Shared expected postcondition for both `batchElfA` and `batchElfB`. -/
@[expose] public def batchPost (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  out.exitCode = 0#64 ∧
  out.signal = none ∧
  out.stdout = [0x41#8] ∧
  out.stderr = [] ∧
  out.fs.entries = (initFsState inputs).entries ∧
  out.fs.unreadStdin = (initFsState inputs).unreadStdin

private theorem batchPost_of_exited_writeA (inputs : ProcessInputs) (s : State)
    (hfs : s.os.fs = initFsState inputs)
    (htr : s.os.trace = TraceEvent.ofBytes .stdout [0x41#8]) :
    batchPost inputs (ProcessOutcome.ofOsState 0#64 s.os) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change ProcessOutcome.traceStreamBytes .stdout s.os.trace = [0x41#8]
    rw [htr]; rfl
  · change ProcessOutcome.traceStreamBytes .stderr s.os.trace = []
    rw [htr]; rfl
  · change s.os.fs.entries = _; rw [hfs]
  · change s.os.fs.unreadStdin = _; rw [hfs]

/-! ## 4. Standalone `ElfRunsTo` Proofs for `batchElfA` and `batchElfB` -/

private theorem batchElfA_runsTo_general (pre : ProcessInputs → Prop) (oom : ProcessInputs → State → Prop)
    (hValid : ∀ i, pre i → i.Valid) :
    SingleElfRunsTo batchElfA pre batchPost oom Program.pureMem := by
  obtain ⟨imgA, parsedA⟩ := batchParsed_of_ok batchSpecOkA
  unfold SingleElfRunsTo
  refine ⟨imgA, parsedA.hParse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0, hload, hrun0, hpc0, _, _, _, hfs0, htr0, hmem0, _⟩ :=
    pilot_load_ok parsedA.hWf parsedA.hBrkLe (hValid inputs hpre) cpu
  refine ⟨s0, hload, ?_⟩
  have hRx0 : PilotRxLoaded imgA s0.mem := fun a _ hHi =>
    hmem0 a (by unfold STACK_BASE_MIN; omega)
  have hBufCell : s0.mem.cells pilotBufAddr = Snapshot.loadCellAt imgA.segments pilotBufAddr :=
    hmem0 pilotBufAddr (by have : pilotBufAddr.toNat = 0x410000 := rfl; unfold STACK_BASE_MIN; omega)
  have hPerm0 : s0.mem.perm pilotBufAddr = some Perm.rw := by
    unfold Mem.perm; rw [hBufCell]; exact parsedA.hPerm0
  have hpc0' : s0.pc = 0x400100#64 := hpc0.trans parsedA.hEntry
  -- Step 0: movz x1, #0x41, lsl #16
  refine srt_pure hrun0 (parsedA.fetch hRx0 hpc0' 0 rfl) (by decide)
    (exec_movz_x_eq s0 (.gpr 1#5) 0x41#16 16 pilotBufAddr (by decide)) ?_
  -- Step 1: movz x3, #0x41
  let s1 := (s0.writeReg64 (.gpr 1#5) pilotBufAddr).advancePC
  have hpc1 : s1.pc = 0x400104#64 := by rw [pc_writeReg64_adv, hpc0']; decide
  refine srt_pure hrun0 (parsedA.fetch hRx0 hpc1 1 rfl) (by decide)
    (exec_movz_x_eq s1 (.gpr 3#5) 0x41#16 0 0x41#64 (by decide)) ?_
  -- Step 2: strb w3, [x1]
  let s2 := (s1.writeReg64 (.gpr 3#5) 0x41#64).advancePC
  have hpc2 : s2.pc = 0x400108#64 := by rw [pc_writeReg64_adv, hpc1]; decide
  have hx1_2 : s2.readReg64 (.gpr 1#5) = pilotBufAddr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  have hx3_2 : s2.readReg64 (.gpr 3#5) = 0x41#64 :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  have hwr2 : s2.mem.canWrite (s2.readReg64 (.gpr 1#5) + 0#64) 1 = true := by
    rw [hx1_2, BitVec.add_zero]; exact canWrite_buf_of_perm hPerm0
  refine srt_pure hrun0 (parsedA.fetch hRx0 hpc2 2 rfl) (by decide)
    (by rw [exec_strb_imm s2 (.gpr 3#5) (.gpr 1#5) 0#64 (by decide) hwr2,
            hx1_2, hx3_2, BitVec.add_zero]) ?_
  -- Step 3: movz x0, #1
  let s3 := (s2.storeMem (s0.mem.write8 pilotBufAddr 0x41#8)).advancePC
  have hRx3 : PilotRxLoaded imgA s3.mem := pilotRx_write8_buf hRx0 0x41#8
  have hpc3 : s3.pc = 0x40010c#64 := by rw [pc_storeMem_adv, hpc2]; decide
  refine srt_pure hrun0 (parsedA.fetch hRx3 hpc3 3 rfl) (by decide)
    (exec_movz_x_eq s3 (.gpr 0#5) 1#16 0 1#64 (by decide)) ?_
  -- Step 4: movz x2, #1
  let s4 := (s3.writeReg64 (.gpr 0#5) 1#64).advancePC
  have hpc4 : s4.pc = 0x400110#64 := by rw [pc_writeReg64_adv, hpc3]; decide
  refine srt_pure hrun0 (parsedA.fetch hRx3 hpc4 4 rfl) (by decide)
    (exec_movz_x_eq s4 (.gpr 2#5) 1#16 0 1#64 (by decide)) ?_
  -- Step 5: movz x8, #64
  let s5 := (s4.writeReg64 (.gpr 2#5) 1#64).advancePC
  have hpc5 : s5.pc = 0x400114#64 := by rw [pc_writeReg64_adv, hpc4]; decide
  refine srt_pure hrun0 (parsedA.fetch hRx3 hpc5 5 rfl) (by decide)
    (exec_movz_x_eq s5 (.gpr 8#5) 64#16 0 SYS_WRITE (by decide)) ?_
  -- Step 6: svc #0 (SYS_write)
  let s6 := (s5.writeReg64 (.gpr 8#5) SYS_WRITE).advancePC
  have hpc6 : s6.pc = 0x400118#64 := by rw [pc_writeReg64_adv, hpc5]; decide
  have hx8_6 : s6.readReg64 Reg.x8 = SYS_WRITE :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  have hx2_6 : s6.readReg64 Reg.x2 = 1#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  have hx0_6 : s6.readReg64 Reg.x0 = 1#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  have hx1_6 : s6.readReg64 Reg.x1 = pilotBufAddr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]
    exact hx1_2
  have hread6 : s6.mem.canRead pilotBufAddr 1 = true := canRead_write8_buf hPerm0 0x41#8
  have hopen6 : StdoutOpen s6.os.fs := by change StdoutOpen s0.fs; rw [hfs0]; exact stdoutOpen_initFsState inputs
  refine srt_svc hrun0 (fun s' => step_write_stdout_iff hrun0 (parsedA.fetch hRx3 hpc6 6 rfl)
    hx8_6 hx0_6 hx1_6 hx2_6 (by omega) (by decide)
    (by have : pilotBufAddr.toNat = 0x410000 := rfl; unfold USER_VA_LIMIT; omega)
    hread6 hopen6) fun sve' _ hmov7 => ?_
  -- Step 7: movz x0, #0
  let s7 := { wrapSvcState s6 (applySyscallResult s6
    (.retVal s6.mem (s6.os.appendTrace (TraceEvent.ofBytes .stdout (s6.mem.readBytes pilotBufAddr 1))) 1#64)) with
    sve := sve' }
  have hRx7 : PilotRxLoaded imgA s7.mem := wrapSvc_rx hRx3 rfl sve'
  have hpc7 : s7.pc = 0x40011c#64 := by
    dsimp only [s7]; rw [pc_wrapSvc_retVal, hpc6]; decide
  have hrun7 : s7.status = .Running := hrun0
  have hic7 : ∀ a, s7.icache a = .synced :=
    icache_synced_wrapSvc (AtomSep.loadState_icache_of_eq hload rfl)
      (AtomSep.loadState_icache_of_eq hload rfl)
  refine srt_pure hrun7 (parsedA.fetch hRx7 hpc7 7 rfl) (by decide)
    (exec_movz_x_eq s7 (.gpr 0#5) 0#16 0 0#64 (by decide)) ?_ hic7 hmov7
  -- Step 8: movz x8, #94
  let s8 := (s7.writeReg64 (.gpr 0#5) 0#64).advancePC
  have hpc8 : s8.pc = 0x400120#64 := by rw [pc_writeReg64_adv, hpc7]; decide
  refine srt_pure hrun7 (parsedA.fetch hRx7 hpc8 8 rfl) (by decide)
    (exec_movz_x_eq s8 (.gpr 8#5) 94#16 0 SYS_EXIT_GROUP (by decide)) ?_ hic7 hmov7
  -- Step 9: svc #0 (SYS_exit_group)
  let s9 := (s8.writeReg64 (.gpr 8#5) SYS_EXIT_GROUP).advancePC
  have hpc9 : s9.pc = 0x400124#64 := by rw [pc_writeReg64_adv, hpc8]; decide
  have hx8_9 : s9.readReg64 Reg.x8 = SYS_EXIT_GROUP :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  have hx0_9 : s9.readReg64 Reg.x0 = 0#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  refine srt_svc hrun7 (fun s' => step_exitGroup_iff hrun7 (parsedA.fetch hRx7 hpc9 9 rfl) hx8_9 hic7 hmov7)
    (fun sve'' _ _ => ?_) hmov7
  let sf := { wrapSvcState s9 (applySyscallResult s9
    (.halt s9.mem s9.os (.Exited (s9.readReg64 Reg.x0 &&& 0xff#64)))) with sve := sve'' }
  have hex : sf.status = .Exited 0#64 := by
    change ExecStatus.Exited (s9.readReg64 Reg.x0 &&& 0xff#64) = _; rw [hx0_9]; rfl
  have hfsf : sf.os.fs = initFsState inputs := hfs0
  have htrf : sf.os.trace = TraceEvent.ofBytes .stdout [0x41#8] := by
    change s0.trace ++ TraceEvent.ofBytes .stdout ((s0.mem.write8 pilotBufAddr 0x41#8).readBytes pilotBufAddr 1) = _
    rw [htr0, List.nil_append, readBytes1_write8]
  exact StepReachesTrace.here (Or.inl ⟨ProcessOutcome.ofOsState 0#64 sf.os,
    terminated_of_exited hex, batchPost_of_exited_writeA inputs sf hfsf htrf, trivial⟩)

private theorem batchElfB_runsTo_general (pre : ProcessInputs → Prop) (oom : ProcessInputs → State → Prop)
    (hValid : ∀ i, pre i → i.Valid) :
    SingleElfRunsTo batchElfB pre batchPost oom Program.pureMem := by
  obtain ⟨imgB, parsedB⟩ := batchParsed_of_ok batchSpecOkB
  unfold SingleElfRunsTo
  refine ⟨imgB, parsedB.hParse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0, hload, hrun0, hpc0, _, _, _, hfs0, htr0, hmem0, _⟩ :=
    pilot_load_ok parsedB.hWf parsedB.hBrkLe (hValid inputs hpre) cpu
  refine ⟨s0, hload, ?_⟩
  have hRx0 : PilotRxLoaded imgB s0.mem := fun a _ hHi =>
    hmem0 a (by unfold STACK_BASE_MIN; omega)
  have hBufCell : s0.mem.cells pilotBufAddr = Snapshot.loadCellAt imgB.segments pilotBufAddr :=
    hmem0 pilotBufAddr (by have : pilotBufAddr.toNat = 0x410000 := rfl; unfold STACK_BASE_MIN; omega)
  have hPerm0 : s0.mem.perm pilotBufAddr = some Perm.rw := by
    unfold Mem.perm; rw [hBufCell]; exact parsedB.hPerm0
  have hpc0' : s0.pc = 0x400100#64 := hpc0.trans parsedB.hEntry
  -- Step 0: movz x1, #0x41, lsl #16
  refine srt_pure hrun0 (parsedB.fetch hRx0 hpc0' 0 rfl) (by decide)
    (exec_movz_x_eq s0 (.gpr 1#5) 0x41#16 16 pilotBufAddr (by decide)) ?_
  -- Step 1: movz x3, #0x40
  let s1 := (s0.writeReg64 (.gpr 1#5) pilotBufAddr).advancePC
  have hpc1 : s1.pc = 0x400104#64 := by rw [pc_writeReg64_adv, hpc0']; decide
  refine srt_pure hrun0 (parsedB.fetch hRx0 hpc1 1 rfl) (by decide)
    (exec_movz_x_eq s1 (.gpr 3#5) 0x40#16 0 0x40#64 (by decide)) ?_
  -- Step 2: add x3, x3, #1
  let s2 := (s1.writeReg64 (.gpr 3#5) 0x40#64).advancePC
  have hpc2 : s2.pc = 0x400108#64 := by rw [pc_writeReg64_adv, hpc1]; decide
  have hx3_2 : s2.readReg64 (.gpr 3#5) = 0x40#64 :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  refine srt_pure hrun0 (parsedB.fetch hRx0 hpc2 2 rfl) (by decide)
    (s1 := (s2.writeReg64 (.gpr 3#5) 0x41#64).advancePC)
    (by rw [exec_add_imm_x_eq s2 (.gpr 3#5) (.gpr 3#5) 1#12 false 1#64 (by decide), hx3_2]; rfl) ?_
  -- Step 3: strb w3, [x1]
  let s3 := (s2.writeReg64 (.gpr 3#5) 0x41#64).advancePC
  have hpc3 : s3.pc = 0x40010c#64 := by rw [pc_writeReg64_adv, hpc2]; decide
  have hx1_3 : s3.readReg64 (.gpr 1#5) = pilotBufAddr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  have hx3_3 : s3.readReg64 (.gpr 3#5) = 0x41#64 :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  have hwr3 : s3.mem.canWrite (s3.readReg64 (.gpr 1#5) + 0#64) 1 = true := by
    rw [hx1_3, BitVec.add_zero]; exact canWrite_buf_of_perm hPerm0
  refine srt_pure hrun0 (parsedB.fetch hRx0 hpc3 3 rfl) (by decide)
    (by rw [exec_strb_imm s3 (.gpr 3#5) (.gpr 1#5) 0#64 (by decide) hwr3,
            hx1_3, hx3_3, BitVec.add_zero]) ?_
  -- Step 4: movz x2, #1
  let s4 := (s3.storeMem (s0.mem.write8 pilotBufAddr 0x41#8)).advancePC
  have hRx4 : PilotRxLoaded imgB s4.mem := pilotRx_write8_buf hRx0 0x41#8
  have hpc4 : s4.pc = 0x400110#64 := by rw [pc_storeMem_adv, hpc3]; decide
  refine srt_pure hrun0 (parsedB.fetch hRx4 hpc4 4 rfl) (by decide)
    (exec_movz_x_eq s4 (.gpr 2#5) 1#16 0 1#64 (by decide)) ?_
  -- Step 5: movz x0, #1
  let s5 := (s4.writeReg64 (.gpr 2#5) 1#64).advancePC
  have hpc5 : s5.pc = 0x400114#64 := by rw [pc_writeReg64_adv, hpc4]; decide
  refine srt_pure hrun0 (parsedB.fetch hRx4 hpc5 5 rfl) (by decide)
    (exec_movz_x_eq s5 (.gpr 0#5) 1#16 0 1#64 (by decide)) ?_
  -- Step 6: movz x8, #64
  let s6 := (s5.writeReg64 (.gpr 0#5) 1#64).advancePC
  have hpc6 : s6.pc = 0x400118#64 := by rw [pc_writeReg64_adv, hpc5]; decide
  refine srt_pure hrun0 (parsedB.fetch hRx4 hpc6 6 rfl) (by decide)
    (exec_movz_x_eq s6 (.gpr 8#5) 64#16 0 SYS_WRITE (by decide)) ?_
  -- Step 7: svc #0 (SYS_write)
  let s7 := (s6.writeReg64 (.gpr 8#5) SYS_WRITE).advancePC
  have hpc7 : s7.pc = 0x40011c#64 := by rw [pc_writeReg64_adv, hpc6]; decide
  have hx8_7 : s7.readReg64 Reg.x8 = SYS_WRITE :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  have hx0_7 : s7.readReg64 Reg.x0 = 1#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  have hx2_7 : s7.readReg64 Reg.x2 = 1#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  have hx1_7 : s7.readReg64 Reg.x1 = pilotBufAddr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]
    exact hx1_3
  have hread7 : s7.mem.canRead pilotBufAddr 1 = true := canRead_write8_buf hPerm0 0x41#8
  have hopen7 : StdoutOpen s7.os.fs := by change StdoutOpen s0.fs; rw [hfs0]; exact stdoutOpen_initFsState inputs
  refine srt_svc hrun0 (fun s' => step_write_stdout_iff hrun0 (parsedB.fetch hRx4 hpc7 7 rfl)
    hx8_7 hx0_7 hx1_7 hx2_7 (by omega) (by decide)
    (by have : pilotBufAddr.toNat = 0x410000 := rfl; unfold USER_VA_LIMIT; omega)
    hread7 hopen7) fun sve' _ hmov8 => ?_
  -- Step 8: movz x8, #94
  let s8 := { wrapSvcState s7 (applySyscallResult s7
    (.retVal s7.mem (s7.os.appendTrace (TraceEvent.ofBytes .stdout (s7.mem.readBytes pilotBufAddr 1))) 1#64)) with
    sve := sve' }
  have hRx8 : PilotRxLoaded imgB s8.mem := wrapSvc_rx hRx4 rfl sve'
  have hpc8 : s8.pc = 0x400120#64 := by
    dsimp only [s8]; rw [pc_wrapSvc_retVal, hpc7]; decide
  have hrun8 : s8.status = .Running := hrun0
  have hic8 : ∀ a, s8.icache a = .synced :=
    icache_synced_wrapSvc (AtomSep.loadState_icache_of_eq hload rfl)
      (AtomSep.loadState_icache_of_eq hload rfl)
  refine srt_pure hrun8 (parsedB.fetch hRx8 hpc8 8 rfl) (by decide)
    (exec_movz_x_eq s8 (.gpr 8#5) 94#16 0 SYS_EXIT_GROUP (by decide)) ?_ hic8 hmov8
  -- Step 9: movz x0, #0
  let s9 := (s8.writeReg64 (.gpr 8#5) SYS_EXIT_GROUP).advancePC
  have hpc9 : s9.pc = 0x400124#64 := by rw [pc_writeReg64_adv, hpc8]; decide
  refine srt_pure hrun8 (parsedB.fetch hRx8 hpc9 9 rfl) (by decide)
    (exec_movz_x_eq s9 (.gpr 0#5) 0#16 0 0#64 (by decide)) ?_ hic8 hmov8
  -- Step 10: svc #0 (SYS_exit_group)
  let s10 := (s9.writeReg64 (.gpr 0#5) 0#64).advancePC
  have hpc10 : s10.pc = 0x400128#64 := by rw [pc_writeReg64_adv, hpc9]; decide
  have hx0_10 : s10.readReg64 Reg.x0 = 0#64 :=
    readReg64_writeReg64_eq _ ⟨by decide, by decide⟩ _
  have hx8_10 : s10.readReg64 Reg.x8 = SYS_EXIT_GROUP := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ ⟨by decide, by decide⟩]
  refine srt_svc hrun8 (fun s' => step_exitGroup_iff hrun8 (parsedB.fetch hRx8 hpc10 10 rfl) hx8_10 hic8 hmov8)
    (fun sve'' _ _ => ?_) hmov8
  let sf := { wrapSvcState s10 (applySyscallResult s10
    (.halt s10.mem s10.os (.Exited (s10.readReg64 Reg.x0 &&& 0xff#64)))) with sve := sve'' }
  have hex : sf.status = .Exited 0#64 := by
    change ExecStatus.Exited (s10.readReg64 Reg.x0 &&& 0xff#64) = _; rw [hx0_10]; rfl
  have hfsf : sf.os.fs = initFsState inputs := hfs0
  have htrf : sf.os.trace = TraceEvent.ofBytes .stdout [0x41#8] := by
    change s0.trace ++ TraceEvent.ofBytes .stdout ((s0.mem.write8 pilotBufAddr 0x41#8).readBytes pilotBufAddr 1) = _
    rw [htr0, List.nil_append, readBytes1_write8]
  exact StepReachesTrace.here (Or.inl ⟨ProcessOutcome.ofOsState 0#64 sf.os,
    terminated_of_exited hex, batchPost_of_exited_writeA inputs sf hfsf htrf, trivial⟩)

public theorem batchElfA_elfRunsTo_oomTrue :
    SingleElfRunsTo batchElfA ProcessInputs.Valid batchPost (fun _ _ => True) Program.pureMem :=
  batchElfA_runsTo_general ProcessInputs.Valid (fun _ _ => True) (fun _ h => h)

public theorem batchElfA_elfRunsTo_budgeted :
    SingleElfRunsTo batchElfA (fun i => i.Valid ∧ 4096 ≤ i.init.physMemAvail) batchPost
      (fun _ _ => False) Program.pureMem :=
  batchElfA_runsTo_general _ (fun _ _ => False) (fun _ h => h.1)

public theorem batchElfB_elfRunsTo_budgeted :
    SingleElfRunsTo batchElfB (fun i => i.Valid ∧ 8192 ≤ i.init.physMemAvail) batchPost
      (fun _ _ => False) Program.pureMem :=
  batchElfB_runsTo_general _ (fun _ _ => False) (fun _ h => h.1)

/-! ## 5. End-to-End `BatchEquiv` Regression Witnesses -/

private theorem initFsState_withPhysMem (m : Nat) (i : ProcessInputs) :
    initFsState (withPhysMem m i) = initFsState i := rfl

private theorem batchPost_agree {i0 : ProcessInputs} {mA mB : Nat}
    {outA outB : ProcessOutcome}
    (hA : batchPost (withPhysMem mA i0) outA)
    (hB : batchPost (withPhysMem mB i0) outB) :
    outA.stderr = [] ∧ outB.stderr = [] ∧ outB.stdout = outA.stdout ∧
      Observer.stdio.outcome outB = Observer.stdio.outcome outA := by
  obtain ⟨heA, hsA, hoA, hrA, hfA, huA⟩ := hA
  obtain ⟨heB, hsB, hoB, hrB, hfB, huB⟩ := hB
  rw [initFsState_withPhysMem] at hfA huA hfB huB
  refine ⟨hrA, hrB, hoB.trans hoA.symm, stdioOutcome_eq_iff.mpr
    ⟨heB.trans heA.symm, hsB.trans hsA.symm, hfB.trans hfA.symm, huB.trans huA.symm⟩⟩

/-- Test 1: Zero-`tracePost` stdout-only `.oomAllowed` + budgeted refinement (`MemLimit.noLimit`). -/
public theorem test_batch_stdio_stdoutOnly_oomTrue :
    ElfInteractiveRefines batchElfB batchElfA ProcessInputs.Valid Observer.stdio MemLimit.noLimit :=
  elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_oomTrue_and_budgeted
    (fun _ => 8192)
    (fun _ hv => ⟨withPhysMem_valid hv 8192, Nat.le_refl _⟩)
    batchElfA_elfRunsTo_oomTrue
    batchElfB_elfRunsTo_budgeted
    (fun _ _ _ _ hA hB => batchPost_agree (mA := _) (mB := 8192) hA hB)

/-- Test 2: General model-mediated `.oomAllowed` + budgeted refinement (`MemLimit.noLimit`). -/
public theorem test_batch_model_oomTrue :
    ElfInteractiveRefines batchElfB batchElfA ProcessInputs.Valid Observer.stdio MemLimit.noLimit :=
  elfInteractiveRefines_of_elfRunsTo_oomTrue_and_budgeted
    (fun _ => 8192)
    (fun _ => [StdioEvent.stdout 0x41#8])
    (fun i0 =>
      { exitCode := 0#64
        signal := none
        fsEntries := (initFsState i0).entries
        unreadStdin := (initFsState i0).unreadStdin })
    (fun _ hv => ⟨withPhysMem_valid hv 8192, Nat.le_refl _⟩)
    batchElfA_elfRunsTo_oomTrue
    batchElfB_elfRunsTo_budgeted
    (fun _ _ _ _ _ _ _ ht ⟨he, hs, ho, hr, hf, hu⟩ _ =>
      ⟨by rw [stdio_projectTrace_of_terminated_stdoutOnly ht hr, ho]; rfl,
       by unfold Observer.stdio unreadStdin; dsimp only; rw [he, hs, hf, hu]⟩)
    (fun _ _ _ _ _ _ _ ht ⟨he, hs, ho, hr, hf, hu⟩ _ =>
      ⟨by rw [stdio_projectTrace_of_terminated_stdoutOnly ht hr, ho]; rfl,
       by unfold Observer.stdio unreadStdin; dsimp only; rw [he, hs, hf, hu, initFsState_withPhysMem]⟩)

/-- Test 3: Zero-`tracePost` stdout-only both-budgeted scaled refinement (`MemLimit.scaled 2 0`). -/
public theorem test_batch_stdio_stdoutOnly_scaled :
    ElfInteractiveRefines batchElfB batchElfA
      (fun i => i.Valid ∧ 4096 ≤ i.init.physMemAvail)
      Observer.stdio (MemLimit.scaled 2 0) :=
  elfInteractiveRefines_stdio_stdoutOnly_of_elfRunsTo_budgeted_scaled
    2 0 (fun _ => 4096) (fun _ => 8192)
    (fun _ h => ⟨withPhysMem_valid h.1 4096, Nat.le_refl _⟩)
    (fun _ h => ⟨withPhysMem_valid h.1 8192, Nat.le_refl _⟩)
    (fun _ h => h.2)
    (fun _ _ => by omega)
    batchElfA_elfRunsTo_budgeted
    batchElfB_elfRunsTo_budgeted
    (fun _ _ _ _ hA hB => batchPost_agree (mA := 4096) (mB := 8192) hA hB)

/-- Test 4: General model-mediated both-budgeted scaled refinement (`MemLimit.scaled 2 0`). -/
public theorem test_batch_model_scaled :
    ElfInteractiveRefines batchElfB batchElfA
      (fun i => i.Valid ∧ 4096 ≤ i.init.physMemAvail)
      Observer.stdio (MemLimit.scaled 2 0) :=
  elfInteractiveRefines_of_elfRunsTo_budgeted_scaled
    2 0 (fun _ => 4096) (fun _ => 8192)
    (fun _ => [StdioEvent.stdout 0x41#8])
    (fun i0 =>
      { exitCode := 0#64
        signal := none
        fsEntries := (initFsState i0).entries
        unreadStdin := (initFsState i0).unreadStdin })
    (fun _ h => ⟨withPhysMem_valid h.1 4096, Nat.le_refl _⟩)
    (fun _ h => ⟨withPhysMem_valid h.1 8192, Nat.le_refl _⟩)
    (fun _ h => h.2)
    (fun _ _ => by omega)
    batchElfA_elfRunsTo_budgeted
    batchElfB_elfRunsTo_budgeted
    (fun _ _ _ _ _ _ _ ht ⟨he, hs, ho, hr, hf, hu⟩ _ =>
      ⟨by rw [stdio_projectTrace_of_terminated_stdoutOnly ht hr, ho]; rfl,
       by unfold Observer.stdio unreadStdin; dsimp only; rw [he, hs, hf, hu, initFsState_withPhysMem]⟩)
    (fun _ _ _ _ _ _ _ ht ⟨he, hs, ho, hr, hf, hu⟩ _ =>
      ⟨by rw [stdio_projectTrace_of_terminated_stdoutOnly ht hr, ho]; rfl,
       by unfold Observer.stdio unreadStdin; dsimp only; rw [he, hs, hf, hu, initFsState_withPhysMem]⟩)

end Equivalence.Testing.BatchEquivTest
