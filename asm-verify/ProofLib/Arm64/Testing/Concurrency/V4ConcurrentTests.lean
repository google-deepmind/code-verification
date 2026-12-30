/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.V4.Arm64Concurrent
public import ProofLib.Arm64.Process.MtCompat

import ProofLib.Arm64.IPM.Concurrent
import ProofLib.Arm64.Logic.Hoare
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Arm64.BV.MemEval

/-!
# End-to-End Multi-Threaded AArch64 Proofs on Iris + ProofLib V4 (`ProofLib.Arm64.Testing.Concurrency.V4ConcurrentTests`)

- **Layer / Role**: Untrusted end-to-end concurrency regression suite (`Role::Test`, `0` TCB edits).
- **Coverage**:
  1. `mt_spinlock_v4_call_partialRunsTo`: Complete 2-thread AArch64 program (`SYS_clone` with
     honest `-EAGAIN`/`-ENOMEM` OOM handling, LSE `CASAL`/`STLR` spinlock via `spinlock_acquire`/
     `spinlock_release`, worker call to an **unmodified** concurrency-unaware `AbiCallOk` leaf
     function `inc_cell` lifted via `abiCallOk_to_mtWp`, one-shot `LDAR`/`STLR` completion handoff
     backed by `ghostExclAuthNat`/`ghostExclFragNat` + `ghostExclNat`, worker `SYS_exit`, and
     main-thread `SYS_exit_group`), closed down to trusted `Arm64.Process.ProcessPartialRunsTo`
     via `mt_adequacy_fullState`.
  2. `v4_wpFnTerm_to_wpFnConc_demo` & `v4_concLogic_and_ipm_concurrent_demo`: Zero-cost lifting of
     a sequential V4 `wpFnTerm` proof to `wpFnConc` over `arm64V4ConcLogic`, plus `V4ConcLogic`
     and `ProofLib.IPM.Concurrent` invariant-open + `ipm` proof smoke tests.
  3. `single_to_mt_elfRunsTo_demo`: 1-line whole-binary lifting from single-threaded `SingleElfRunsTo`
     to unified `ElfRunsTo` via `Arm64.Process.single_to_mt_elfRunsTo`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Concurrency

open _root_.Arm64
open _root_.Arm64.Process
open ProofLib.V4
open ProofLib.Arm64.V4
open AtomSep
open AtomSep.IPM

local macro "mt_step" next:term "," post:term "," "[" used:ident,* "]" "with" lem:term : tactic =>
  `(tactic| (
    ipm goal apply by ipm_mtWp_step_some (nextPc := $next) (P' := $post)
    ipm goal split left [$used,*]
    · ipm goal apply by $lem
      ipm frame
    refine EnvsEntails.later_intro_env ?_
  ))

/-! ## Section 1: End-to-End 2-Thread Spinlock + Unmodified `AbiCallOk` Leaf Call -/

private def codeBase : BitVec 64 := 0x10000#64
private def mainPc : BitVec 64 := 0x10000#64
private def spinDonePc : BitVec 64 := 0x1000c#64
private def oomExitPc : BitVec 64 := 0x1003c#64
private def workerPc : BitVec 64 := 0x10048#64
private def incCellPc : BitVec 64 := 0x1007c#64

private def dataBase : BitVec 64 := 0x20000#64
private def lockAddr : BitVec 64 := 0x20000#64
private def cellAddr : BitVec 64 := 0x20004#64
private def doneAddr : BitVec 64 := 0x20008#64
private def workerSp : BitVec 64 := 0x30000#64
private def mainSp : BitVec 64 := 0x40000#64

/-! ### 1a. AArch64 Machine Words, Decode Certificates, & Initial State -/

private def cbzX0WorkerWord : BitVec 32 := 0xb4000220#32  -- CBZ X0, +0x44 (0x10004 -> 0x10048)
private def tbnzX0OomWord : BitVec 32 := 0xb7f801a0#32    -- TBNZ X0, #63, +0x34 (0x10008 -> 0x1003c)
private def ldarW1X20Word : BitVec 32 := 0x88dffe81#32    -- LDAR W1, [X20]
private def cbzW1LoopWord : BitVec 32 := 0x34ffffe1#32    -- CBZ W1, #-4 (0x10010 -> 0x1000c)
private def movX0X21Word : BitVec 32 := 0xaa1503e0#32     -- ORR X0, XZR, X21
private def movX0X19Word : BitVec 32 := 0xaa1303e0#32     -- ORR X0, XZR, X19
private def movX0X1Word : BitVec 32 := 0xaa0103e0#32      -- ORR X0, XZR, X1
private def ldrW1X19Word : BitVec 32 := 0xb9400261#32     -- LDR W1, [X19]
private def blIncCellWord : BitVec 32 := 0x94000007#32    -- BL +0x1c (0x10060 -> 0x1007c)
private def stlrW2X20Word : BitVec 32 := 0x889ffe82#32    -- STLR W2, [X20]
private def movzX0ZeroWord : BitVec 32 := 0xd2800000#32   -- MOVZ X0, #0
private def movzX8ExitWord : BitVec 32 := 0xd2800ba8#32   -- MOVZ X8, #93 (SYS_exit)
private def movzX8ExitGrpWord : BitVec 32 := 0xd2800bc8#32 -- MOVZ X8, #94 (SYS_exit_group)

-- Leaf function `inc_cell(uint32_t *p)`: `LDR W1, [X0]; ADD W1, W1, #1; STR W1, [X0]; RET`.
private def ldrW1X0Word : BitVec 32 := 0xb9400001#32
private def addW1OneWord : BitVec 32 := 0x11000421#32
private def strW1X0Word : BitVec 32 := 0xb9000001#32
private def retWord : BitVec 32 := 0xd65f03c0#32

private theorem dec_cbzX0Worker : Arm64.decode cbzX0WorkerWord = some (.cbz .W64 false (.gpr 0#5) 0x44#64) := by decide
private theorem dec_tbnzX0Oom : Arm64.decode tbnzX0OomWord = some (.tbz .W64 true (.gpr 0#5) 63 0x34#64) := by decide
private theorem dec_ldarW1X20 : Arm64.decode ldarW1X20Word = some (.ldarStlr .W32 true (.gpr 20#5) (.gpr 1#5)) := by decide
private theorem dec_cbzW1Loop : Arm64.decode cbzW1LoopWord = some (.cbz .W32 false (.gpr 1#5) 0xfffffffffffffffc#64) := by decide
private theorem dec_movX0X21 : Arm64.decode movX0X21Word = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) := by decide
private theorem dec_movX0X19 : Arm64.decode movX0X19Word = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) := by decide
private theorem dec_movX0X1 : Arm64.decode movX0X1Word = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0) := by decide
private theorem dec_ldrW1X19 : Arm64.decode ldrW1X19Word = some (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 19#5) 0#64)) := by decide
private theorem dec_blIncCell : Arm64.decode blIncCellWord = some (.bl 0x1c#64) := by decide
private theorem dec_stlrW2X20 : Arm64.decode stlrW2X20Word = some (.ldarStlr .W32 false (.gpr 20#5) (.gpr 2#5)) := by decide
private theorem dec_movzX0Zero : Arm64.decode movzX0ZeroWord = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
private theorem dec_movzX8Exit : Arm64.decode movzX8ExitWord = some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by decide
private theorem dec_movzX8ExitGrp : Arm64.decode movzX8ExitGrpWord = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) := by decide
private theorem dec_movzW2One : Arm64.decode spinlockMovOneWord = some (.moveWide .W32 .MOVZ (.gpr 2#5) 1#16 0) := by decide
private theorem dec_ldrW1X0 : Arm64.decode ldrW1X0Word = some (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 0#5) 0#64)) := by decide
private theorem dec_addW1One : Arm64.decode addW1OneWord = some (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false) := by decide
private theorem dec_strW1X0 : Arm64.decode strW1X0Word = some (.str .W32 (.gpr 1#5) (.Offset (.gpr 0#5) 0#64)) := by decide
private theorem dec_ret : Arm64.decode retWord = some (.ret (.gpr 30#5)) := by decide

private def mainWords : List (BitVec 32) := [
  svc0InstrWord, cbzX0WorkerWord, tbnzX0OomWord, ldarW1X20Word, cbzW1LoopWord, movX0X21Word,
  spinlockMovZeroWord, spinlockMovOneWord, spinlockCasalWord, spinlockCbnzLoopWord,
  ldrW1X19Word, spinlockStlrZeroWord, movX0X1Word, movzX8ExitGrpWord, svc0InstrWord,
  movzX0ZeroWord, movzX8ExitGrpWord, svc0InstrWord
]

private def workerWords : List (BitVec 32) := [
  movX0X21Word, spinlockMovZeroWord, spinlockMovOneWord, spinlockCasalWord, spinlockCbnzLoopWord,
  movX0X19Word, blIncCellWord, movX0X21Word, spinlockStlrZeroWord,
  spinlockMovOneWord, stlrW2X20Word, movzX8ExitWord, svc0InstrWord
]

private def incCellWords : List (BitVec 32) := [ldrW1X0Word, addW1OneWord, strW1X0Word, retWord]
private def progWords : List (BitVec 32) := mainWords ++ workerWords ++ incCellWords
private def progBytes : List (BitVec 8) := progWords.flatMap leBytes32
private def dataBytes : List (BitVec 8) := leBytes32 0#32 ++ leBytes32 41#32 ++ leBytes32 0#32

private theorem progBytes_length : progBytes.length = 140 := by
  simp [progBytes, progWords, mainWords, workerWords, incCellWords, leBytes32]

private theorem dataBytes_length : dataBytes.length = 12 := by simp [dataBytes, leBytes32]

private def initBytes (a : BitVec 64) : BitVec 8 :=
  if h1 : (a - codeBase).toNat < progBytes.length then progBytes[(a - codeBase).toNat]'h1
  else if h2 : (a - dataBase).toNat < dataBytes.length then dataBytes[(a - dataBase).toNat]'h2
  else 0#8

private def initPerm (a : BitVec 64) : Option Perm :=
  if (a - codeBase).toNat < progBytes.length then some Perm.rx
  else if (a - dataBase).toNat < dataBytes.length then some Perm.rw
  else none

private def initRegs : RegFile :=
  ((((((RegFile.empty.write 0#5 CLONE_THREAD_REQUIRED).write 1#5 workerSp).write 8#5 SYS_CLONE).write
    19#5 cellAddr).write 20#5 doneAddr).write 21#5 lockAddr)

private def initFds : BitVec 64 → Option FdEntry := fun k =>
  if k == 2#64 then some stdioOutFdEntry
  else if k == 1#64 then some stdioOutFdEntry
  else if k == 0#64 then some (stdinFdEntry 0)
  else none

/-- Initial single-thread machine state `s0` holding the 2-thread program, `inc_cell`, and
    shared data (`lockAddr = 0`, `cellAddr = 41`, `doneAddr = 0`). -/
public def spinlockDemoInitState : Arm64.State := {
  regs := initRegs, vregs := VRegFile.empty, sp := mainSp, pc := mainPc,
  pstate := PState.zero, mem := Mem.ofFn initBytes initPerm, tpidrEl0 := 0#64,
  fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty,
  cpu := .armv8_1, status := .Running, os := { fs := AsmCore.Process.initFsState {} }
}

/-- Exit-code postcondition: `42` on worker completion, `0` on kernel `-EAGAIN`/`-ENOMEM` clone failure. -/
public def demoPost : ProcessOutcome → Prop :=
  fun out => out.exitCode = 42#64 ∨ out.exitCode = 0#64

/-! ### 1b. Generic Single-Step Helpers & Unmodified Sequential `inc_cell` (`AbiCallOk`) -/

private theorem mem_readSized_w32_le (m : Memory) (ea : BitVec 64) (v : BitVec 32)
    (hr8 : ∀ (i : Nat) (hi : i < 4), m.read8 (ea + BitVec.ofNat 64 i) =
      (leBytes32 v)[i]'(by simp [leBytes32]; omega)) :
    m.readSized .W32 false ea = v.zeroExtend 64 := by
  rw [mem_readSized_zero m ea (leBytes32 v) (fun i hi => hr8 i (by simpa [leBytes32] using hi))
    .W32 false (by simp [leBytes32, MemWidth.bytes])]
  simp [decodeMemSizedPure, word32OfBytesLE_leBytes32]

private theorem step_evalPure {onExit : ProcessOutcome → Prop} {E : Mask} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ regsOwn rb') := by
  refine WpOneStep.step_pure_instr_inv halign hdec (fun s hrun hpc hrb hfpcr => ?_) (by intro h; subst h; cases heval)
    (by
      cases inst with
      | msrDitImm _ => cases heval
      | sysReg isRead _ _ =>
        cases isRead
        · dsimp only [evalPureInstr?] at heval; cases heval
        · rfl
      | _ => rfl)
    (by intro rt h; rw [h] at heval; dsimp only [evalPureInstr?] at heval; cases heval)
    (hdet := by
      cases inst with
      | sve _ => dsimp only [evalPureInstr?] at heval; cases heval
      | sysReg isRead _ _ =>
        cases isRead
        · dsimp only [evalPureInstr?] at heval; cases heval
        · rfl
      | _ => rfl)
    (hnm := by
      cases inst with
      | sve _ => dsimp only [evalPureInstr?] at heval; cases heval
      | _ => rfl)
  have heq := evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval)
    (instrSupportedBy_of_baseline hcpu s.cpu)
  dsimp only; rw [heq]
  simp [hrun, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
    CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending]

private theorem step_mov_x0 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc val : BitVec 64} {word : BitVec 32} {src : Reg} {rb : MachineRegs}
    (hpc : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr src .LSL 0))
    (hsrc : rb.readReg64 src = val) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x0 := val }) := by
  refine step_evalPure hpc hdec ?_
  dsimp only [evalPureInstr?, evalLogicalShiftPure, applyOptPState, evalLogicalPure,
    shiftVal, shift64, MachineRegs.readReg]
  rw [hsrc]
  simp [MachineRegs.readReg64, MachineRegs.writeReg, MachineRegs.writeReg64,
    MachineRegs.writeGpr, BitVec.zero_or]

private theorem step_movz_x {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {word : BitVec 32} {rd : BitVec 5} {imm : BitVec 16} {rb rb' : MachineRegs}
    (hpc : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.moveWide .W64 .MOVZ (.gpr rd) imm 0))
    (hrb' : rb.writeReg64 (.gpr rd) (imm.zeroExtend 64) = rb') :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb') := by
  refine step_evalPure hpc hdec ?_
  dsimp only [evalPureInstr?, evalMoveWidePure, applyOptPState]
  simp [MachineRegs.writeReg, hrb']

private theorem step_movz_w2_one {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} (hpc : pc.toNat % 4 = 0) :
    (codeAt pc (leBytes32 spinlockMovOneWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x2 := 1#64 }) := by
  refine step_evalPure hpc dec_movzW2One ?_
  dsimp only [evalPureInstr?, evalMoveWidePure, applyOptPState]
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem untagDataAddr_of_lt_2_48 (s : State) {addr : BitVec 64}
    (h : addr.toNat < 2 ^ 48) : s.untagDataAddr addr = addr := by
  unfold CpuState.untagDataAddr
  have hmask : addr &&& 0x00ffffffffffffff#64 = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have hlt : addr.toNat < 2 ^ 56 := Nat.lt_of_lt_of_le h (by decide)
    have hland : addr.toNat &&& (2 ^ 56 - 1) = addr.toNat := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
    simpa using hland
  cases s.tbi0 <;> simp [hmask]

private theorem step_ldr_w1 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc ea : BitVec 64} {word : BitVec 32} {rn : BitVec 5} {rb : MachineRegs} {v : BitVec 32}
    (hpc : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr rn) 0#64)))
    (hea : rb.readReg64 (.gpr rn) = ea) :
    (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea .full (leBytes32 v)) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x1 := v.zeroExtend 64 } ∗ ptsTo ea .full (leBytes32 v)) := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (assert_pure_left (ptsTo_va_bound (by simp [leBytes32]))))) ?_
  refine Entails.trans (by sep_perm)
    (pure_sepConj_elim_left (φ := ea.toNat + (leBytes32 v).length ≤ USER_VA_LIMIT)
      (P := codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea .full (leBytes32 v)) fun hva => ?_)
  refine WpOneStep.step_mem_read hpc hdec (fun s hrun hpcEq hrb hcr _ hr8 => ?_)
  have hrn : s.readReg64 (.gpr rn) = ea := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hea
  have hcr4 : s.mem.canRead ea 4 = true := by simpa [leBytes32] using hcr
  have huntag : s.untagDataAddr ea = ea :=
    untagDataAddr_of_lt_2_48 s (by dsimp only [USER_VA_LIMIT] at hva; simp [leBytes32] at hva; omega)
  have hrd : s.mem.readSized .W32 false ea = v.zeroExtend 64 :=
    mem_readSized_w32_le s.mem ea v (fun i hi => hr8 i (by simpa [leBytes32] using hi))
  have hreg : MachineRegs.ofState (execInstPure (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr rn) 0#64)) s) =
      { rb with x1 := v.zeroExtend 64 } := by
    dsimp only [execInstPure, execLdr]; unfold checkAddrSPAligned evalAddrMode AddrMode.baseReg
    simp only [checkRegSPAligned, hrn, BitVec.add_zero, huntag, MemWidth.bytes, hcr4, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrd, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, hrb]
    simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  dsimp only [execInstPure, execLdr] at hreg ⊢; unfold checkAddrSPAligned evalAddrMode AddrMode.baseReg at hreg ⊢
  simp only [checkRegSPAligned, hrn, BitVec.add_zero, huntag, MemWidth.bytes, hcr4, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hrd] at hreg ⊢
  exact ⟨hrun, congrArg (· + 4#64) hpcEq, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_ldar_w1_x20 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} {v : BitVec 32}
    (hpc : pc.toNat % 4 = 0) (hx20 : rb.x20 = doneAddr) :
    (codeAt pc (leBytes32 ldarW1X20Word) ∗ regsOwn rb ∗ ptsTo doneAddr .full (leBytes32 v)) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x1 := v.zeroExtend 64 } ∗ ptsTo doneAddr .full (leBytes32 v)) := by
  refine WpOneStep.step_mem_read hpc dec_ldarW1X20 (fun s hrun hpcEq hrb hcr _ hr8 => ?_)
  have hea : s.readReg64 (.gpr 20#5) = doneAddr := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hx20
  have hcr4 : s.mem.canRead doneAddr 4 = true := by simpa [leBytes32] using hcr
  have huntag : s.untagDataAddr doneAddr = doneAddr := untagDataAddr_of_lt_2_48 s (by decide)
  have hrd : s.mem.readSized .W32 false doneAddr = v.zeroExtend 64 :=
    mem_readSized_w32_le s.mem doneAddr v (fun i hi => hr8 i (by simpa [leBytes32] using hi))
  have hal : MemWidth.W32.isAligned doneAddr = true := by decide
  have hreg : MachineRegs.ofState (execInstPure (.ldarStlr .W32 true (.gpr 20#5) (.gpr 1#5)) s) =
      { rb with x1 := v.zeroExtend 64 } := by
    simp only [execInstPure, checkRegSPAligned, hea, huntag, hal, MemWidth.bytes, hcr4, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrd, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, hrb]
    simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  simp only [execInstPure, checkRegSPAligned, hea, huntag, hal, MemWidth.bytes, hcr4,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd] at hreg ⊢
  exact ⟨hrun, congrArg (· + 4#64) hpcEq, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_stlr_w2_x20 {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} {oldBs : List (BitVec 8)}
    (hpc : pc.toNat % 4 = 0) (hx20 : rb.x20 = doneAddr) (hx2 : rb.x2 = 1#64) (hlen : oldBs.length = 4) :
    (codeAt pc (leBytes32 stlrW2X20Word) ∗ regsOwn rb ∗ ptsTo doneAddr .full oldBs) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb ∗ ptsTo doneAddr .full (leBytes32 1#32)) := by
  refine WpOneStep.step_mem_write_ptsTo hpc dec_stlrW2X20 (by simp [leBytes32, hlen]) (fun s hrun hpcEq hrb hcw => ?_)
  have hea : s.readReg64 (.gpr 20#5) = doneAddr := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hx20
  have hr2 : s.readReg64 (.gpr 2#5) = 1#64 := by rw [← MachineRegs.readReg64_ofState, hrb]; exact hx2
  have hcw4 : s.mem.canWrite doneAddr 4 = true := by simpa [leBytes32] using hcw
  have huntag : s.untagDataAddr doneAddr = doneAddr := untagDataAddr_of_lt_2_48 s (by decide)
  have hal : MemWidth.W32.isAligned doneAddr = true := by decide
  have hwr : s.mem.writeSized .W32 doneAddr 1#64 = s.mem.writeBytes doneAddr (leBytes32 1#32) := by
    rw [mem_writeSized_eq_writeBytes]; rfl
  simp only [execInstPure, checkRegSPAligned, hea, huntag, hal, MemWidth.bytes, hcw4,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr2, hwr]
  exact ⟨hrun, congrArg (· + 4#64) hpcEq, hrb,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def incCellCode (entry : BitVec 64) : SepProp :=
  codeAt entry (leBytes32 ldrW1X0Word) ∗ codeAt (entry + 4#64) (leBytes32 addW1OneWord) ∗
  codeAt (entry + 8#64) (leBytes32 strW1X0Word) ∗ codeAt (entry + 12#64) (leBytes32 retWord)

private instance (entry : BitVec 64) : Objective (incCellCode entry) := by unfold incCellCode; infer_instance
private instance (entry : BitVec 64) : SepPersistent (incCellCode entry) := by unfold incCellCode; infer_instance

private def incCellSpec (v : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsTo rb.x0 .full (leBytes32 v)
  post := fun rb _ => ptsTo rb.x0 .full (leBytes32 (v + 1#32))

private theorem reaches_step_seq {onExit : ProcessOutcome → Prop} {pc pc1 : BitVec 64}
    {P Q R F : SepProp} {S : BitVec 64 → SepProp}
    (hpre : P ⊢ (Q ∗ F)) (hstep : Reaches onExit pc Q (fun p => ⌜p = pc1⌝ ∗ R))
    (hk : Reaches onExit pc1 (R ∗ F) S) : Reaches onExit pc P S :=
  Reaches.bind (Reaches.conseq hpre (fun _ => Entails.refl _) (Reaches.frame F hstep)) fun _ => by
    rw [sepConj_assoc]; exact Reaches.pure_left fun h => h ▸ hk

/-- Standard concurrency-unaware sequential `AbiCallOk` proof of `inc_cell(uint32_t *p)`:
    pure `Reaches`, zero mention of `MtWp`, `inv`, or `concMode`. -/
private theorem incCell_abiCallOk {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (halign : entry.toNat % 4 = 0) (v : BitVec 32) :
    AbiCallOk onExit entry (incCellCode entry) (incCellSpec v) .sysv := by
  refine AbiCallOk.of_exact_stack fun rb _ => ?_
  dsimp only [incCellSpec]; simp only [stackBelow_zero, emp_sepConj]
  let rb1 : MachineRegs := { rb with x1 := v.zeroExtend 64 }
  let rb2 : MachineRegs := { rb with x1 := (v + 1#32).zeroExtend 64 }
  have h1 : Reaches onExit entry
      (codeAt entry (leBytes32 ldrW1X0Word) ∗ regsOwn rb ∗ ptsTo rb.x0 .full (leBytes32 v))
      (fun pc' => ⌜pc' = entry + 4#64⌝ ∗ regsOwn rb1 ∗ ptsTo rb.x0 .full (leBytes32 v)) := by
    refine Reaches.step_mem_read_va halign dec_ldrW1X0 (fun s hrun hpc hrb hva hcr _ hr8 => ?_)
    have hea : s.readReg64 (.gpr 0#5) = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
    have hcr4 : s.mem.canRead rb.x0 4 = true := by simpa [leBytes32] using hcr
    have huntag : s.untagDataAddr rb.x0 = rb.x0 := untagDataAddr_eq_of_canReadMem s hva (by omega) hcr4
    have hrd : s.mem.readSized .W32 false rb.x0 = v.zeroExtend 64 :=
      mem_readSized_w32_le s.mem rb.x0 v (fun i hi => hr8 i (by simpa [leBytes32] using hi))
    have hreg : MachineRegs.ofState (execInstPure (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 0#5) 0#64)) s) = rb1 := by
      dsimp only [execInstPure, execLdr]; unfold checkAddrSPAligned evalAddrMode AddrMode.baseReg
      simp only [checkRegSPAligned, hea, BitVec.add_zero, huntag, MemWidth.bytes, hcr4, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hrd, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, hrb]
      simp [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    dsimp only [execInstPure, execLdr] at hreg ⊢; unfold checkAddrSPAligned evalAddrMode AddrMode.baseReg at hreg ⊢
    simp only [checkRegSPAligned, hea, BitVec.add_zero, huntag, MemWidth.bytes, hcr4, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrd] at hreg ⊢
    exact ⟨hrun, congrArg (· + 4#64) hpc, hreg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h2 : Reaches onExit (entry + 4#64)
      (codeAt (entry + 4#64) (leBytes32 addW1OneWord) ∗ regsOwn rb1)
      (fun pc' => ⌜pc' = entry + 8#64⌝ ∗ regsOwn rb2) := by
    refine Reaches.step_evalPureInstr (align4_add4 halign) dec_addW1One ?_
    dsimp only [evalPureInstr?, evalAddSubImmPure, applyOptPState, evalAddSubNoCarry]
    simp [rb1, rb2, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
      MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    bv_omega
  have h3 : Reaches onExit (entry + 8#64)
      (codeAt (entry + 8#64) (leBytes32 strW1X0Word) ∗ regsOwn rb2 ∗ ptsTo rb.x0 .full (leBytes32 v))
      (fun pc' => ⌜pc' = entry + 12#64⌝ ∗ regsOwn rb2 ∗ ptsTo rb.x0 .full (leBytes32 (v + 1#32))) := by
    refine Reaches.step_mem_write_ptsTo_va (align4_add8 halign) dec_strW1X0 (by simp [leBytes32]) (fun s hrun hpc hrb hva hcw => ?_)
    have hea : s.readReg64 (.gpr 0#5) = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
    have hr1 : s.readReg64 (.gpr 1#5) = (v + 1#32).zeroExtend 64 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
    have hcw4 : s.mem.canWrite rb.x0 4 = true := by simpa [leBytes32] using hcw
    have huntag : s.untagDataAddr rb.x0 = rb.x0 := untagDataAddr_eq_of_canWriteMem s hva (by omega) hcw4
    have htrunc : ((v + 1#32).zeroExtend 64).truncate 32 = v + 1#32 := by bv_omega
    have hwr : s.mem.writeSized .W32 rb.x0 ((v + 1#32).zeroExtend 64) = s.mem.writeBytes rb.x0 (leBytes32 (v + 1#32)) := by
      rw [mem_writeSized_eq_writeBytes]; dsimp only [encodeMemSizedPure]; rw [htrunc]
    dsimp only [execInstPure, execStr]; unfold checkAddrSPAligned evalAddrMode AddrMode.baseReg
    simp only [checkRegSPAligned, hea, BitVec.add_zero, huntag, MemWidth.bytes, hcw4, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hr1, hwr]
    exact ⟨hrun, by simp only [CpuState.advancePC, CpuState.storeMem, hpc]; bv_omega,
      hrb,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h4 : Reaches onExit (entry + 12#64) (codeAt (entry + 12#64) (leBytes32 retWord) ∗ regsOwn rb2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ regsOwn rb2) :=
    Reaches.step_evalPureInstr (align4_add_mul4 halign 3) dec_ret rfl
  refine reaches_step_seq (by unfold incCellCode; sep_perm) h1 <|
    reaches_step_seq (by sep_perm) h2 <|
    reaches_step_seq (by sep_perm) h3 <|
    Reaches.conseq (by sep_perm) (fun pc' => ?_) (Reaches.frame (ptsTo rb.x0 .full (leBytes32 (v + 1#32))) h4)
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hpc' => pure_sepConj_intro_left hpc' ?_)
  refine Entails.trans (pure_sepConj_intro_left (φ := CalleeSavedPreservedFor .sysv rb rb2)
    (by simp [CalleeSavedPreservedFor, rb2]; constructor <;> rfl) (Entails.refl _)) ?_
  exact Entails.trans (by sep_perm) (sepExists_intro (fun r => ⌜CalleeSavedPreservedFor .sysv rb r⌝ ∗
    regsOwn r ∗ ptsTo rb.x0 .full (leBytes32 (v + 1#32))) rb2)

/-! ### 1c. Protocol Invariants, Code Splitting, & Worker/Main Thread Proofs (`ipm`) -/

private def nsLock : Namespace := Namespace.root.left
private def nsDone : Namespace := Namespace.root.right

private def lockPayload (γ : GName) : SepProp :=
  ∃ₛ v : BitVec 32, ptsTo cellAddr .full (leBytes32 v) ∗ ghostExclAuthNat γ v.toNat

private def doneInv (γ γClaim : GName) : SepProp :=
  ptsTo doneAddr .full (leBytes32 0#32) ∨ₛ
  (ptsTo doneAddr .full (leBytes32 1#32) ∗ (ghostExclFragNat γ 42 ∨ₛ ghostExclNat γClaim 0))

private instance (γ : GName) : Objective (lockPayload γ) := by unfold lockPayload; infer_instance
private instance (γ : GName) : SepTimeless (lockPayload γ) := by unfold lockPayload; infer_instance
private instance (γ γClaim : GName) : Objective (doneInv γ γClaim) := by unfold doneInv; infer_instance
private instance (γ γClaim : GName) : SepTimeless (doneInv γ γClaim) := by unfold doneInv; infer_instance

private def codeWords (base : BitVec 64) : List (BitVec 32) → SepProp
  | [] => emp
  | w :: ws => codeAt base (leBytes32 w) ∗ codeWords (base + 4#64) ws

private theorem codeAt_flatMap_leBytes32 (base : BitVec 64) :
    ∀ ws : List (BitVec 32), (ws.flatMap leBytes32).length ≤ 2 ^ 64 →
      codeAt base (ws.flatMap leBytes32) = codeWords base ws
  | [], _ => by simp [codeWords, codeAt_nil]
  | w :: ws, hlen => by
    simp only [List.flatMap_cons, List.length_append] at hlen ⊢; dsimp only [codeWords]
    rw [codeAt_append hlen, show (leBytes32 w).length = 4 by simp [leBytes32]]
    exact congrArg (codeAt base (leBytes32 w) ∗ ·) (codeAt_flatMap_leBytes32 (base + 4#64) ws (by omega))

private theorem codeWords_append (base : BitVec 64) (ws1 ws2 : List (BitVec 32)) :
    codeWords base (ws1 ++ ws2) =
      (codeWords base ws1 ∗ codeWords (base + BitVec.ofNat 64 (4 * ws1.length)) ws2) := by
  induction ws1 generalizing base with
  | nil => simp [codeWords, emp_sepConj]
  | cons w ws ih =>
    simp only [List.cons_append, List.length_cons, codeWords, ih (base + 4#64), sepConj_assoc]
    congr 1; congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]; omega

private def workerCode : SepProp := codeWords workerPc workerWords
private def mainCode : SepProp := codeWords mainPc mainWords

private instance (b : BitVec 64) (ws : List (BitVec 32)) : Objective (codeWords b ws) := by
  induction ws generalizing b with
  | nil => unfold codeWords; infer_instance
  | cons _ _ ih => unfold codeWords; exact @objective_sepConj _ _ inferInstance (ih _)

private instance (b : BitVec 64) (ws : List (BitVec 32)) : SepPersistent (codeWords b ws) := by
  induction ws generalizing b with
  | nil => unfold codeWords; infer_instance
  | cons _ _ ih => unfold codeWords; exact @sepPersistent_sepConj _ _ inferInstance (ih _)

/-- Worker thread proof using `ProofLib.IPM.Concurrent` (`ipm`): acquires LSE spinlock, calls
    the **unmodified** sequential `AbiCallOk` function `inc_cell` via `abiCallOk_to_mtWp`, updates
    ghost state `41 → 42`, releases spinlock, publishes `doneAddr := 1`, and exits via `SYS_exit`. -/
private theorem worker_thread_mtWp (γ γClaim : GName) (rb0 : MachineRegs)
    (hx0 : rb0.x0 = 0#64) (hsp : rb0.sp = workerSp)
    (hx19 : rb0.x19 = cellAddr) (hx20 : rb0.x20 = doneAddr) (hx21 : rb0.x21 = lockAddr) :
    ((isMainThread -∗ ⌜False⌝) ∗ concMode ∗ cpuLse ∗
      inv nsLock.mask (spinlockInv lockAddr (lockPayload γ)) ∗
      inv nsDone.mask (doneInv γ γClaim) ∗
      codeAt (mainPc + 4#64) (leBytes32 cbzX0WorkerWord) ∗
      workerCode ∗ incCellCode incCellPc ∗ ghostExclFragNat γ 41 ∗ regsOwn rb0) ⊢
    MtWp demoPost Mask.top (mainPc + 4#64) := by
  have hWCode : workerCode =
      (codeAt workerPc (leBytes32 movX0X21Word) ∗ spinlockAcquireCode (workerPc + 4#64) ∗
       codeAt (workerPc + 0x14#64) (leBytes32 movX0X19Word) ∗ codeAt (workerPc + 0x18#64) (leBytes32 blIncCellWord) ∗
       codeAt (workerPc + 0x1c#64) (leBytes32 movX0X21Word) ∗ codeAt (workerPc + 0x20#64) (leBytes32 spinlockStlrZeroWord) ∗
       codeAt (workerPc + 0x24#64) (leBytes32 spinlockMovOneWord) ∗ codeAt (workerPc + 0x28#64) (leBytes32 stlrW2X20Word) ∗
       codeAt (workerPc + 0x2c#64) (leBytes32 movzX8ExitWord) ∗ codeAt (workerPc + 0x30#64) (leBytes32 svc0InstrWord)) := by
    dsimp only [workerCode, workerWords, codeWords, spinlockAcquireCode, workerPc]
    simp only [sepConj_emp, sepConj_assoc]; rfl
  rw [hWCode]
  ipm enter as [hnm, pers hconc, pers hlse, pers hinvL, pers hinvD, pers hcbz,
    [pers hw0, pers hwAcq, pers hw5, pers hw6, pers hw7, pers hw8, pers hw9, pers hw10, pers hw11, pers hw12],
    pers hinc, hfrag, hreg]
  -- `CBZ X0, workerPc` -> `MOV X0, X21` -> `spinlock_acquire`.
  mt_step workerPc, regsOwn rb0, [hreg] with
    step_evalPure (pc := mainPc + 4#64) (nextPc := workerPc) (rb := rb0) (rb' := rb0) (by decide)
      dec_cbzX0Worker (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.readGpr, hx0, mainPc, workerPc])
  ipm intro hreg
  let rbA := { rb0 with x0 := lockAddr }
  mt_step workerPc + 4#64, regsOwn rbA, [hreg] with
    step_mov_x0 (pc := workerPc) (rb := rb0) (by decide) dec_movX0X21
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx21)
  ipm intro hreg
  ipm goal apply by spinlock_acquire (N := nsLock.mask) (E := Mask.top) (pc := workerPc + 4#64)
    (lockAddr := lockAddr) (R := lockPayload γ) (rb := rbA) nsLock.sub_top (by decide) (by decide) rfl
  ipm goal split left []; · ipm goal exact hlse
  ipm goal split left []; · ipm goal exact hinvL
  ipm goal split left []; · ipm goal exact hwAcq
  ipm goal split left [hreg]; · ipm goal exact hreg
  ipm intro [hreg, hpay]
  rw [show workerPc + 4#64 + 16#64 = workerPc + 0x14#64 by decide]
  unfold lockPayload at *
  ipm have exists v, [hcell, hauth] from hyp hpay
  ipm have [pure hvNat, hauth, hfrag] consuming [hauth, hfrag] by assert_pure_left (ghostExclAuthNat_agree γ v.toNat 41)
  have hvEq : v = 41#32 := BitVec.eq_of_toNat_eq hvNat; subst hvEq
  -- `MOV X0, X19` -> `BL incCellPc` -> unmodified `incCell_abiCallOk` via `abiCallOk_to_mtWp`!
  let rbL := { rbA with x1 := 0#64, x2 := 1#64 }
  let rbArg := { rbL with x0 := cellAddr }
  mt_step workerPc + 0x18#64, regsOwn rbArg, [hreg] with
    step_mov_x0 (pc := workerPc + 0x14#64) (rb := rbL) (by decide) dec_movX0X19
      (by simpa [rbL, rbA, MachineRegs.readReg64, MachineRegs.readGpr] using hx19)
  ipm intro hreg
  let rbCall := { rbArg with x30 := workerPc + 0x1c#64 }
  mt_step incCellPc, regsOwn rbCall, [hreg] with
    step_evalPure (pc := workerPc + 0x18#64) (nextPc := incCellPc) (rb := rbArg) (rb' := rbCall) (by decide)
      dec_blIncCell (by dsimp only [evalPureInstr?]; simp [rbCall, MachineRegs.writeReg64,
        MachineRegs.writeGpr, workerPc, incCellPc])
  ipm intro hreg
  ipm goal apply by abiCallOk_to_mtWp (incCell_abiCallOk incCellPc (by decide) 41#32)
    rbCall 0 emp (by simp [rbCall, rbArg, rbL, rbA, hsp, workerSp]) (Nat.le_refl 0)
  ipm goal split left []; · ipm goal exact hconc
  ipm goal split left []; · ipm goal exact hinc
  ipm goal split left [hreg]; · ipm goal exact hreg
  ipm goal split left []; · rw [stackBelow_zero]; ipm goal pure
  ipm goal split left [hcell]; · dsimp only [incCellSpec, rbCall, rbArg]; ipm goal exact hcell
  ipm goal split left []; · ipm goal pure
  ipm intro exists rbRet, [pure hPres, hreg, _hst, hcell, _he]
  have hx20R : rbRet.x20 = doneAddr := hPres.x20_eq.trans hx20
  have hx21R : rbRet.x21 = lockAddr := hPres.x21_eq.trans hx21
  -- Ghost update `41 → 42`, release spinlock, publish `doneAddr := 1`, `SYS_exit`.
  ipm update [hauth, hfrag] consuming [hauth, hfrag] by ghostExclAuthNat_update γ 41 41 42
  let rbRel := { rbRet with x0 := lockAddr }
  mt_step workerPc + 0x20#64, regsOwn rbRel, [hreg] with
    step_mov_x0 (pc := workerPc + 0x1c#64) (rb := rbRet) (by decide) dec_movX0X21
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx21R)
  ipm intro hreg
  ipm goal apply by spinlock_release (N := nsLock.mask) (E := Mask.top) (pc := workerPc + 0x20#64)
    (lockAddr := lockAddr) (R := lockPayload γ) (rb := rbRel) nsLock.sub_top (by decide) (by decide) rfl
  ipm goal split left []; · ipm goal exact hinvL
  ipm goal split left []; · ipm goal exact hw8
  ipm goal split left [hreg]; · ipm goal exact hreg
  ipm goal split left [hcell, hauth]
  · unfold lockPayload; ipm goal exists 42#32; dsimp only [incCellSpec, rbCall, rbArg]; ipm frame
  ipm intro hreg
  rw [show workerPc + 0x20#64 + 4#64 = workerPc + 0x24#64 by decide]
  let rbPub := { rbRel with x2 := 1#64 }
  mt_step workerPc + 0x28#64, regsOwn rbPub, [hreg] with
    step_movz_w2_one (pc := workerPc + 0x24#64) (rb := rbRel) (by decide)
  ipm intro hreg
  -- Atomic `STLR W2, [X20]` opening `doneInv` and transferring `ghostExclFragNat γ 42`.
  have hPubStep : ∀ oldV : BitVec 32,
      (codeAt (workerPc + 0x28#64) (leBytes32 stlrW2X20Word) ∗ regsOwn rbPub ∗
        ptsTo doneAddr .full (leBytes32 oldV) ∗ ghostExclFragNat γ 42) ⊢
      WpOneStep demoPost (Mask.diff Mask.top nsDone.mask) (workerPc + 0x28#64) (fun opc =>
        doneInv γ γClaim ∗ (⌜opc = some (workerPc + 0x2c#64)⌝ ∗ regsOwn rbPub)) := fun oldV => by
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (ghostExclFragNat γ 42)
      (step_stlr_w2_x20 (pc := workerPc + 0x28#64) (rb := rbPub) (oldBs := leBytes32 oldV)
        (by decide) hx20R rfl (by simp [leBytes32])))
      (Entails.trans (WpOneStep.frame_r _) (WpOneStep.mono fun opc => ?_)))
    rw [show workerPc + 0x28#64 + 4#64 = workerPc + 0x2c#64 by decide]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ (sepOr_intro_left _ _)) (sepOr_intro_right _ _)))
  ipm goal apply by ipm_mtWp_step_some (nextPc := workerPc + 0x2c#64) (P' := regsOwn rbPub)
  ipm goal split left [hreg, hfrag]
  · ipm goal apply by ipm_inv_open_timeless_ns nsDone (doneInv γ γClaim)
    ipm goal split left []; · ipm goal exact hinvD
    ipm intro hD
    ipm have (hd0 | [hd1, _hold]) from hyp hD
    · ipm goal apply by hPubStep 0#32; ipm frame
    · ipm goal apply by hPubStep 1#32; ipm frame
  refine EnvsEntails.later_intro_env ?_; ipm intro hreg
  let rbEx := { rbPub with x8 := SYS_EXIT }
  mt_step workerPc + 0x30#64, regsOwn rbEx, [hreg] with
    step_movz_x (pc := workerPc + 0x2c#64) (rb := rbPub) (rb' := rbEx) (by decide)
      dec_movzX8Exit (by simp [rbEx, SYS_EXIT, MachineRegs.writeReg64, MachineRegs.writeGpr])
  ipm intro hreg
  ipm goal apply by ipm_mtWp_step_none
  ipm goal apply by WpOneStep.step_exit_thread (pc := workerPc + 0x30#64) (rb := rbEx) (by decide) rfl
  ipm frame

/-- Main-thread spin loop (`LDAR W1, [X20]; CBZ W1, #-4`) via `ipm_loeb` + `ipm_inv_open_timeless_ns`,
    atomically exchanging exclusive token `γClaim` for `ghostExclFragNat γ 42`. -/
private theorem main_spin_done_mtWp (γ γClaim : GName) (rb : MachineRegs) (hx20 : rb.x20 = doneAddr) :
    (inv nsDone.mask (doneInv γ γClaim) ∗
     codeAt spinDonePc (leBytes32 ldarW1X20Word) ∗ codeAt (spinDonePc + 4#64) (leBytes32 cbzW1LoopWord) ∗
     ghostExclNat γClaim 0 ∗ regsOwn rb ∗
     ((regsOwn { rb with x1 := 1#64 } ∗ ghostExclFragNat γ 42) -∗ MtWp demoPost Mask.top (spinDonePc + 8#64))) ⊢
    MtWp demoPost Mask.top spinDonePc := by
  ipm enter as [pers hinvD, pers hc0, pers hc1, hcl, hreg, hK]
  have hregIntro : regsOwn rb ⊢ ∃ₛ v1 : BitVec 64, regsOwn { rb with x1 := v1 } := by
    have hrbId : { rb with x1 := rb.x1 } = rb := by cases rb; rfl
    rw [← hrbId]; exact sepExists_intro (fun v1 : BitVec 64 => regsOwn { rb with x1 := v1 }) rb.x1
  ipm have hregE consuming hreg by hregIntro
  refine ipm_loeb "ih" ?_
  ipm have exists v1, hreg from hyp hregE
  ipm goal apply by ipm_mtWp_step_some (nextPc := spinDonePc + 4#64)
    (P' := (regsOwn { rb with x1 := 0#64 } ∗ ghostExclNat γClaim 0) ∨ₛ
           (regsOwn { rb with x1 := 1#64 } ∗ ghostExclFragNat γ 42))
  ipm goal split left [hreg, hcl]
  · ipm goal apply by ipm_inv_open_timeless_ns nsDone (doneInv γ γClaim)
    ipm goal split left []; · ipm goal exact hinvD
    ipm intro hD
    ipm have (hd0 | [hd1, htok]) from hyp hD
    · have hStep0 : (codeAt spinDonePc (leBytes32 ldarW1X20Word) ∗ regsOwn { rb with x1 := v1 } ∗
          ptsTo doneAddr .full (leBytes32 0#32) ∗ ghostExclNat γClaim 0) ⊢
          WpOneStep demoPost (Mask.diff Mask.top nsDone.mask) spinDonePc (fun opc =>
            doneInv γ γClaim ∗ (⌜opc = some (spinDonePc + 4#64)⌝ ∗
              ((regsOwn { rb with x1 := 0#64 } ∗ ghostExclNat γClaim 0) ∨ₛ
               (regsOwn { rb with x1 := 1#64 } ∗ ghostExclFragNat γ 42)))) := by
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (ghostExclNat γClaim 0)
          (step_ldar_w1_x20 (pc := spinDonePc) (rb := { rb with x1 := v1 }) (v := 0#32) (by decide) hx20))
          (Entails.trans (WpOneStep.frame_r _) (WpOneStep.mono fun opc =>
            Entails.trans (by sep_perm) (sepConj_mono (sepOr_intro_left _ _)
              (sepConj_mono_right _ (sepOr_intro_left _ _))))))
      ipm goal apply by hStep0; ipm frame
    · ipm have (hfrag | hcl2) from hyp htok
      · have hStep1 : (codeAt spinDonePc (leBytes32 ldarW1X20Word) ∗ regsOwn { rb with x1 := v1 } ∗
            ptsTo doneAddr .full (leBytes32 1#32) ∗ ghostExclNat γClaim 0 ∗ ghostExclFragNat γ 42) ⊢
            WpOneStep demoPost (Mask.diff Mask.top nsDone.mask) spinDonePc (fun opc =>
              doneInv γ γClaim ∗ (⌜opc = some (spinDonePc + 4#64)⌝ ∗
                ((regsOwn { rb with x1 := 0#64 } ∗ ghostExclNat γClaim 0) ∨ₛ
                 (regsOwn { rb with x1 := 1#64 } ∗ ghostExclFragNat γ 42)))) := by
          refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (ghostExclNat γClaim 0 ∗ ghostExclFragNat γ 42)
            (step_ldar_w1_x20 (pc := spinDonePc) (rb := { rb with x1 := v1 }) (v := 1#32) (by decide) hx20))
            (Entails.trans (WpOneStep.frame_r _) (WpOneStep.mono fun opc =>
              Entails.trans (by sep_perm) (sepConj_mono
                (Entails.trans (sepConj_mono_right _ (sepOr_intro_right _ _)) (sepOr_intro_right _ _))
                (sepConj_mono_right _ (sepOr_intro_right _ _))))))
        ipm goal apply by hStep1; ipm frame
      · ipm have pure hFalse consuming [hcl, hcl2] by ghostExclNat_disjoint γClaim 0 0
        exact False.elim hFalse
  refine EnvsEntails.later_intro_env ?_; ipm intro hres
  ipm have ([hreg, hcl] | [hreg, hfrag]) from hyp hres
  · mt_step spinDonePc, regsOwn { rb with x1 := 0#64 }, [hreg] with
      step_evalPure (pc := spinDonePc + 4#64) (nextPc := spinDonePc)
        (rb := { rb with x1 := 0#64 }) (rb' := { rb with x1 := 0#64 }) (by decide) dec_cbzW1Loop
        (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg, MachineRegs.readReg32,
          MachineRegs.readReg64, MachineRegs.readGpr, spinDonePc])
    ipm intro hreg
    ipm have hregE consuming hreg by sepExists_intro (fun v1 : BitVec 64 => regsOwn { rb with x1 := v1 }) 0#64
    ipm goal apply hyp ih; ipm frame
  · mt_step spinDonePc + 8#64, regsOwn { rb with x1 := 1#64 }, [hreg] with
      step_evalPure (pc := spinDonePc + 4#64) (nextPc := spinDonePc + 8#64)
        (rb := { rb with x1 := 1#64 }) (rb' := { rb with x1 := 1#64 }) (by decide) dec_cbzW1Loop
        (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg, MachineRegs.readReg32,
          MachineRegs.readReg64, MachineRegs.readGpr, spinDonePc])
    ipm intro hreg
    ipm goal apply hyp hK; ipm frame

/-- Complete 2-thread end-to-end theorem closed down to trusted `Arm64.Process.ProcessPartialRunsTo`:
    spawns a worker thread (`SYS_clone`, handling `-EAGAIN`/`-ENOMEM` cleanly), coordinates through
    an LSE spinlock + unmodified sequential `AbiCallOk` call `inc_cell` + one-shot `LDAR`/`STLR`
    handoff, and proves every terminating run exits with `42` (worker completed) or `0` (clone OOM). -/
public theorem mt_spinlock_v4_call_partialRunsTo {oom : MtState → Prop} :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle spinlockDemoInitState) demoPost oom := by
  have hva : UserVaMappedMem spinlockDemoInitState.mem := by
    intro a hm; dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.perm, initPerm] at hm; dsimp only [USER_VA_LIMIT]
    by_cases h1 : (a - codeBase).toNat < progBytes.length
    · rw [progBytes_length] at h1; dsimp only [codeBase] at h1; bv_omega
    · by_cases h2 : (a - dataBase).toNat < dataBytes.length
      · rw [dataBytes_length] at h2; dsimp only [dataBase] at h2; bv_omega
      · simp only [h1, h2, ↓reduceIte, Option.map_none] at hm; cases hm
  refine mt_adequacy_fullState_cpu (s0 := spinlockDemoInitState) rfl hva ⟨rfl, rfl, rfl⟩ rfl rfl rfl ?_
  refine Entails.trans ?_ (fupd_intro Mask.top _)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (cpuLse_of_profile (c := spinlockDemoInitState.cpu) rfl))))) ?_
  rw [fullStateWorldConc_eq, stateBaseWorldConc_eq]
  simp only [sepConj_assoc]
  have hCarve : memPool spinlockDemoInitState.mem (fun _ => true) ⊢
      (mainCode ∗ workerCode ∗ incCellCode incCellPc ∗
       ptsTo lockAddr .full (leBytes32 0#32) ∗ ptsTo cellAddr .full (leBytes32 41#32) ∗
       ptsTo doneAddr .full (leBytes32 0#32)) := by
    rw [memPool_carve _ (sub := addrRangeDom codeBase progBytes.length) (fun _ _ => rfl)]
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (memPool_range_rx _ codeBase progBytes
      (by rw [progBytes_length]; omega) (fun i hi => by
        have hsub : (codeBase + BitVec.ofNat 64 i - codeBase).toNat = i := by
          rw [progBytes_length] at hi; dsimp only [codeBase]; bv_omega
        exact ⟨by dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.perm, initPerm]; simp only [hsub, hi, ↓reduceIte, Option.map_some],
          by dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.isLazyFree, Mem.vmMeta, initPerm]; simp only [hsub, hi, ↓reduceIte, Option.map_some]; rfl,
          by dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.read8, initBytes]; simp only [hsub, hi, ↓reduceDIte]⟩)))) ?_
    have hdisj : ∀ a, addrRangeDom dataBase dataBytes.length a = true →
        (true && !addrRangeDom codeBase progBytes.length a) = true := by
      intro a ha
      simp only [addrRangeDom, decide_eq_true_eq, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at ha ⊢
      rw [progBytes_length]; rw [dataBytes_length] at ha; dsimp only [codeBase, dataBase] at ha ⊢; bv_omega
    rw [memPool_carve _ (sub := addrRangeDom dataBase dataBytes.length) hdisj]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.of_eq (memPool_range_rw _ dataBase dataBytes
      (by rw [dataBytes_length]; omega) (fun i hi => by
        have hge : ¬ ((dataBase + BitVec.ofNat 64 i - codeBase).toNat < progBytes.length) := by
          rw [progBytes_length]; rw [dataBytes_length] at hi; dsimp only [codeBase, dataBase]; bv_omega
        have hsub : (dataBase + BitVec.ofNat 64 i - dataBase).toNat = i := by
          rw [dataBytes_length] at hi; dsimp only [dataBase]; bv_omega
        exact ⟨by dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.perm, initPerm]; simp only [hge, hsub, hi, ↓reduceIte, Option.map_some],
          by dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.isLazyFree, Mem.vmMeta, initPerm]; simp only [hge, hsub, hi, ↓reduceIte, Option.map_some]; rfl,
          by dsimp only [spinlockDemoInitState, Mem.ofFn, Mem.read8, initBytes]; simp only [hge, hsub, hi, ↓reduceDIte]⟩))))) ?_
    have hCodeSplit : codeAt codeBase progBytes = (mainCode ∗ workerCode ∗ incCellCode incCellPc) := by
      have hlen : (progWords.flatMap leBytes32).length ≤ 2 ^ 64 := by
        change progBytes.length ≤ 2 ^ 64; rw [progBytes_length]; omega
      dsimp only [progBytes]; rw [codeAt_flatMap_leBytes32 codeBase progWords hlen]
      dsimp only [progWords]; rw [codeWords_append, codeWords_append]
      dsimp only [mainCode, workerCode, incCellCode, incCellWords, codeWords]
      simp only [mainPc, codeBase, workerPc, incCellPc, mainWords, workerWords, List.length, sepConj_emp, sepConj_assoc]; rfl
    have hDataSplit : ptsTo dataBase .full dataBytes =
        (ptsTo lockAddr .full (leBytes32 0#32) ∗ ptsTo cellAddr .full (leBytes32 41#32) ∗ ptsTo doneAddr .full (leBytes32 0#32)) := by
      dsimp only [dataBytes]; rw [ptsTo_append (by simp [leBytes32]), ptsTo_append (by simp [leBytes32])]
      simp only [dataBase, lockAddr, cellAddr, doneAddr, leBytes32, List.length, sepConj_assoc]; rfl
    rw [hCodeSplit, hDataSplit]
    exact Entails.trans ((by sep_perm) : _ ⊢ (_ ∗ _)) (sepConj_elim_left _ _)
  have hMCode : mainCode =
      (codeAt mainPc (leBytes32 svc0InstrWord) ∗ codeAt (mainPc + 4#64) (leBytes32 cbzX0WorkerWord) ∗
       codeAt (mainPc + 8#64) (leBytes32 tbnzX0OomWord) ∗ codeAt spinDonePc (leBytes32 ldarW1X20Word) ∗
       codeAt (spinDonePc + 4#64) (leBytes32 cbzW1LoopWord) ∗ codeAt (mainPc + 0x14#64) (leBytes32 movX0X21Word) ∗
       spinlockAcquireCode (mainPc + 0x18#64) ∗ codeAt (mainPc + 0x28#64) (leBytes32 ldrW1X19Word) ∗
       codeAt (mainPc + 0x2c#64) (leBytes32 spinlockStlrZeroWord) ∗ codeAt (mainPc + 0x30#64) (leBytes32 movX0X1Word) ∗
       codeAt (mainPc + 0x34#64) (leBytes32 movzX8ExitGrpWord) ∗ codeAt (mainPc + 0x38#64) (leBytes32 svc0InstrWord) ∗
       codeAt oomExitPc (leBytes32 movzX0ZeroWord) ∗ codeAt (oomExitPc + 4#64) (leBytes32 movzX8ExitGrpWord) ∗
       codeAt (oomExitPc + 8#64) (leBytes32 svc0InstrWord)) := by
    dsimp only [mainCode, mainWords, codeWords, spinlockAcquireCode, mainPc, spinDonePc, oomExitPc]
    simp only [sepConj_emp, sepConj_assoc]; rfl
  let rb0 := MachineRegs.ofState spinlockDemoInitState
  have hrb0_x0 : rb0.x0 = CLONE_THREAD_REQUIRED := by decide
  have hrb0_x1 : rb0.x1 = workerSp := by decide
  have hrb0_x8 : rb0.x8 = SYS_CLONE := by decide
  have hrb0_x19 : rb0.x19 = cellAddr := by decide
  have hrb0_x20 : rb0.x20 = doneAddr := by decide
  have hrb0_x21 : rb0.x21 = lockAddr := by decide
  let childRb : MachineRegs := { rb0 with x0 := 0#64, sp := if rb0.x1 == 0#64 then rb0.sp else rb0.x1 }
  have hChildSp : childRb.sp = workerSp := by simp [childRb, hrb0_x1, workerSp]
  rw [hMCode] at hCarve
  ipm enter as [pers hconc, hst, pers _hmain, _hstdin, _hfd1, _hfd2, hreg, pers htp, _hbrk, _hphys, _hfdc, _hva,
    _hsiga, hsas, hsm, _hsp, hout, herr, hfs, hpool, pers hlse]
  ipm have [[pers hm0, pers hm1, pers hm2, pers hm3, pers hm4, pers hm5, pers hmAcq, pers hm10, pers hm11,
    pers hm12, pers hm13, pers hm14, pers hm15, pers hm16, pers hm17],
    pers hwCode, pers hincCode, hlock, hcell, hdone] consuming hpool by hCarve
  -- Allocate ghost state (`γ` for cell value `41`, `γClaim` for one-shot done handoff) & both invariants.
  ipm update exists γ, [hauth, hfrag] by ghostExclAuthNat_alloc 41
  ipm update exists γClaim, hcl by ghostExclNat_alloc 0
  ipm have hpay consuming [hcell, hauth] by
    sepExists_intro (fun v : BitVec 32 => ptsTo cellAddr .full (leBytes32 v) ∗ ghostExclAuthNat γ v.toNat) 41#32
  ipm have mod pers hinvL consuming [hlock, hpay] by spinlock_alloc nsLock Mask.top lockAddr (lockPayload γ)
  ipm have hd0 consuming hdone by
    sepOr_intro_left (ptsTo doneAddr .full (leBytes32 0#32))
      (ptsTo doneAddr .full (leBytes32 1#32) ∗ (ghostExclFragNat γ 42 ∨ₛ ghostExclNat γClaim 0))
  ipm have mod pers hinvD consuming hd0 by ipm_inv_alloc_now nsDone (doneInv γ γClaim)
  -- `SYS_clone` spawning the worker thread (transferring `hfrag` and `worker_thread_mtWp`).
  ipm goal apply by ipm_mtWp_step_some (nextPc := mainPc + 4#64)
    (P' := tpidrOwn .discarded 0#64 ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
      ((∃ₛ childTid : Tid, ⌜2 ≤ childTid ∧ childTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
          multiThreaded ∗ regsOwn { rb0 with x0 := BitVec.ofNat 64 childTid }) ∨ₛ
       (∃ₛ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ spawnGate ∗ regsOwn { rb0 with x0 := err })))
  ipm goal split left [hst, hreg, hsas, hsm, hfrag]
  · ipm goal apply by WpOneStep.step_clone (onExit := demoPost) (E := Mask.top) (pc := mainPc) (rb := rb0)
      (dq := .discarded) (tp := 0#64) (sas := {}) (sm := 0#64) (by decide) hrb0_x8
      (by rw [hrb0_x0]; decide) (by rw [hrb0_x0]; decide) (by rw [hrb0_x0]; decide) (by rw [hrb0_x0]; decide)
    ipm goal split left []; · ipm goal exact hm0
    ipm goal split left [hreg]; · ipm goal exact hreg
    ipm goal split left []; · ipm goal exact htp
    ipm goal split left [hsas]; · ipm goal exact hsas
    ipm goal split left [hsm]; · ipm goal exact hsm
    ipm goal split left [hst]; · ipm goal apply by singleThread_to_spawnGate; ipm goal exact hst
    ipm intro childTid, [pure hlo, _hneq]
    have hNotMain : emp ⊢ atThread childTid (isMainThread -∗ ⌜False⌝) := by
      rw [atThread_sepImp, atThread_pure, atThread_isMainThread]
      refine sepImp_intro ?_; rw [emp_sepConj]
      exact pure_elim fun h => False.elim (by dsimp only [Arm64.Process.Tid, mainTid] at hlo h; omega)
    have hWorkerAt :
        (atThread childTid (isMainThread -∗ ⌜False⌝) ∗ concMode ∗ cpuLse ∗
          inv nsLock.mask (spinlockInv lockAddr (lockPayload γ)) ∗ inv nsDone.mask (doneInv γ γClaim) ∗
          codeAt (mainPc + 4#64) (leBytes32 cbzX0WorkerWord) ∗
          codeWords workerPc workerWords ∗ incCellCode incCellPc ∗ ghostExclFragNat γ 41) ⊢
        atThread childTid ((multiThreaded ∗ regsOwn childRb ∗
          tpidrOwn .discarded (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else 0#64) ∗
          sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) -∗
          MtWp demoPost Mask.top (mainPc + 4#64)) := by
      have hW0 :
          ((isMainThread -∗ ⌜False⌝) ∗ concMode ∗ cpuLse ∗
            inv nsLock.mask (spinlockInv lockAddr (lockPayload γ)) ∗ inv nsDone.mask (doneInv γ γClaim) ∗
            codeAt (mainPc + 4#64) (leBytes32 cbzX0WorkerWord) ∗
            workerCode ∗ incCellCode incCellPc ∗ ghostExclFragNat γ 41) ⊢
          ((multiThreaded ∗ regsOwn childRb ∗
            tpidrOwn .discarded (if (rb0.x0 &&& CLONE_SETTLS) != 0#64 then rb0.x3 else 0#64) ∗
            sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) -∗
            MtWp demoPost Mask.top (mainPc + 4#64)) := by
        refine sepImp_intro ?_; ipm enter
        ipm goal apply by worker_thread_mtWp γ γClaim childRb rfl hChildSp hrb0_x19 hrb0_x20 hrb0_x21
        ipm frame
      simpa only [atThread_sepConj, workerCode, incCellCode, spinlockAcquireCode, Objective.atThread_eq] using
        atThread_mono (t := childTid) hW0
    ipm have hnm by hNotMain
    ipm goal apply by hWorkerAt; ipm frame
  refine EnvsEntails.later_intro_env ?_; ipm intro [_htp, _hsas, _hsm, hres]
  ipm have (exists childTid, [pure hB, pers _hmt, hreg] | exists err, [pure herr, _hsg, hreg]) from hyp hres
  · -- Branch A: `SYS_clone` succeeded -> spin on `doneAddr`, acquire lock, read `42`, release, `SYS_exit_group(42)`.
    obtain ⟨hlo, hhi⟩ := hB
    dsimp only [Arm64.Process.Tid, Arm64.Process.PID_MAX_LIMIT] at hlo hhi
    let rbP := { rb0 with x0 := BitVec.ofNat 64 childTid }
    have hlt63 : (childTid : Nat) < 2 ^ 63 := Nat.lt_trans hhi (by decide)
    have hlt64 : (childTid : Nat) < 2 ^ 64 := Nat.lt_trans hhi (by decide)
    have hne0 : (rbP.x0 == 0#64) = false := by
      simp only [rbP, beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
      have h0 : (0#64).toNat = 0 := rfl; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, h0] at this; omega
    have hbit63 : rbP.x0[63] = false := by
      show rbP.x0.getLsbD 63 = false; simp only [rbP, BitVec.getLsbD_ofNat]; exact Nat.testBit_lt_two_pow hlt63
    mt_step mainPc + 8#64, regsOwn rbP, [hreg] with
      step_evalPure (pc := mainPc + 4#64) (nextPc := mainPc + 8#64) (rb := rbP) (rb' := rbP) (by decide)
        dec_cbzX0Worker (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg, MachineRegs.readReg64,
          MachineRegs.readGpr, hne0, mainPc])
    ipm intro hreg
    mt_step spinDonePc, regsOwn rbP, [hreg] with
      step_evalPure (pc := mainPc + 8#64) (nextPc := spinDonePc) (rb := rbP) (rb' := rbP) (by decide)
        dec_tbnzX0Oom (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg64,
          MachineRegs.readGpr, hbit63, mainPc, spinDonePc])
    ipm intro hreg
    ipm goal apply by main_spin_done_mtWp γ γClaim rbP hrb0_x20
    ipm goal split left []; · ipm goal exact hinvD
    ipm goal split left []; · ipm goal exact hm3
    ipm goal split left []; · ipm goal exact hm4
    ipm goal split left [hcl]; · ipm goal exact hcl
    ipm goal split left [hreg]; · ipm goal exact hreg
    ipm intro [hreg, hfrag]
    rw [show spinDonePc + 8#64 = mainPc + 0x14#64 by decide]
    let rbDone := { rbP with x1 := 1#64 }
    let rbAcq := { rbDone with x0 := lockAddr }
    mt_step mainPc + 0x18#64, regsOwn rbAcq, [hreg] with
      step_mov_x0 (pc := mainPc + 0x14#64) (rb := rbDone) (by decide) dec_movX0X21
        (by simpa [rbDone, rbP, MachineRegs.readReg64, MachineRegs.readGpr] using hrb0_x21)
    ipm intro hreg
    ipm goal apply by spinlock_acquire (N := nsLock.mask) (E := Mask.top) (pc := mainPc + 0x18#64)
      (lockAddr := lockAddr) (R := lockPayload γ) (rb := rbAcq) nsLock.sub_top (by decide) (by decide) rfl
    ipm goal split left []; · ipm goal exact hlse
    ipm goal split left []; · ipm goal exact hinvL
    ipm goal split left []; · ipm goal exact hmAcq
    ipm goal split left [hreg]; · ipm goal exact hreg
    ipm intro [hreg, hpay]
    rw [show mainPc + 0x18#64 + 16#64 = mainPc + 0x28#64 by decide]
    unfold lockPayload at *
    ipm have exists v, [hcell, hauth] from hyp hpay
    ipm have [pure hvNat, hauth, hfrag] consuming [hauth, hfrag] by assert_pure_left (ghostExclAuthNat_agree γ v.toNat 42)
    have hv42 : v = 42#32 := BitVec.eq_of_toNat_eq hvNat; subst hv42
    let rbHeld := { rbAcq with x1 := 0#64, x2 := 1#64 }
    let rb42 := { rbHeld with x1 := (42#32 : BitVec 32).zeroExtend 64 }
    mt_step mainPc + 0x2c#64, (regsOwn rb42 ∗ ptsTo cellAddr .full (leBytes32 42#32)), [hreg, hcell] with
      step_ldr_w1 (pc := mainPc + 0x28#64) (rb := rbHeld) (v := 42#32) (by decide) dec_ldrW1X19 hrb0_x19
    ipm intro [hreg, hcell]
    ipm goal apply by spinlock_release (N := nsLock.mask) (E := Mask.top) (pc := mainPc + 0x2c#64)
      (lockAddr := lockAddr) (R := lockPayload γ) (rb := rb42) nsLock.sub_top (by decide) (by decide) rfl
    ipm goal split left []; · ipm goal exact hinvL
    ipm goal split left []; · ipm goal exact hm11
    ipm goal split left [hreg]; · ipm goal exact hreg
    ipm goal split left [hcell, hauth]
    · unfold lockPayload; ipm goal exists 42#32; ipm frame
    ipm intro hreg
    rw [show mainPc + 0x2c#64 + 4#64 = mainPc + 0x30#64 by decide]
    let rbEx0 := { rb42 with x0 := 42#64 }
    mt_step mainPc + 0x34#64, regsOwn rbEx0, [hreg] with
      step_mov_x0 (pc := mainPc + 0x30#64) (rb := rb42) (by decide) dec_movX0X1
        (by simp [rb42, MachineRegs.readReg64, MachineRegs.readGpr])
    ipm intro hreg
    let rbEx1 := { rbEx0 with x8 := SYS_EXIT_GROUP }
    mt_step mainPc + 0x38#64, regsOwn rbEx1, [hreg] with
      step_movz_x (pc := mainPc + 0x34#64) (rb := rbEx0) (rb' := rbEx1) (by decide)
        dec_movzX8ExitGrp (by simp [rbEx1, SYS_EXIT_GROUP, MachineRegs.writeReg64, MachineRegs.writeGpr])
    ipm intro hreg
    ipm goal apply by ipm_mtWp_step_none
    ipm goal apply by WpOneStep.step_exit_group (onExit := demoPost) (E := Mask.top) (pc := mainPc + 0x38#64)
      (rb := rbEx1) (outBytes := []) (errBytes := []) (dq := .full) (entries := spinlockDemoInitState.fs.entries)
      (by decide) rfl (fun _ _ => Or.inl (by dsimp only [rbEx1, rbEx0]; decide))
    ipm frame
  · -- Branch B: `SYS_clone` returned `-EAGAIN` / `-ENOMEM` -> clean `SYS_exit_group(0)`.
    let rbErr := { rb0 with x0 := err }
    have hne0 : (rbErr.x0 == 0#64) = false := by rcases herr with rfl | rfl <;> decide
    have hbit63 : rbErr.x0[63] = true := by rcases herr with rfl | rfl <;> decide
    mt_step mainPc + 8#64, regsOwn rbErr, [hreg] with
      step_evalPure (pc := mainPc + 4#64) (nextPc := mainPc + 8#64) (rb := rbErr) (rb' := rbErr) (by decide)
        dec_cbzX0Worker (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg, MachineRegs.readReg64,
          MachineRegs.readGpr, hne0, mainPc])
    ipm intro hreg
    mt_step oomExitPc, regsOwn rbErr, [hreg] with
      step_evalPure (pc := mainPc + 8#64) (nextPc := oomExitPc) (rb := rbErr) (rb' := rbErr) (by decide)
        dec_tbnzX0Oom (by dsimp only [evalPureInstr?]; simp [MachineRegs.readReg64,
          MachineRegs.readGpr, hbit63, mainPc, oomExitPc])
    ipm intro hreg
    let rbOom0 := { rbErr with x0 := 0#64 }
    mt_step oomExitPc + 4#64, regsOwn rbOom0, [hreg] with
      step_movz_x (pc := oomExitPc) (rb := rbErr) (rb' := rbOom0) (by decide) dec_movzX0Zero
        (by simp [rbOom0, MachineRegs.writeReg64, MachineRegs.writeGpr])
    ipm intro hreg
    let rbOom1 := { rbOom0 with x8 := SYS_EXIT_GROUP }
    mt_step oomExitPc + 8#64, regsOwn rbOom1, [hreg] with
      step_movz_x (pc := oomExitPc + 4#64) (rb := rbOom0) (rb' := rbOom1) (by decide)
        dec_movzX8ExitGrp (by simp [rbOom1, SYS_EXIT_GROUP, MachineRegs.writeReg64, MachineRegs.writeGpr])
    ipm intro hreg
    ipm goal apply by ipm_mtWp_step_none
    ipm goal apply by WpOneStep.step_exit_group (onExit := demoPost) (E := Mask.top) (pc := oomExitPc + 8#64)
      (rb := rbOom1) (outBytes := []) (errBytes := []) (dq := .full) (entries := spinlockDemoInitState.fs.entries)
      (by decide) rfl (fun _ _ => Or.inr (by dsimp only [rbOom1, rbOom0]; decide))
    ipm frame

/-! ## Section 2: V4 Concurrent `wpFnConc` + `arm64V4ConcLogic` & `ProofLib.IPM.Concurrent` -/

/-- Minimal 2-argument V4 function returning `1` when `arg0 == 0` and `arg0 + 1` otherwise. -/
@[expose] public def demoV4Fn : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [.int .w64, .int .w64],
      ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]],
      term := .condBr 0 1 [] 2 [3] },
    { params := [], ops := [.pure (.const .w64 1#64) []], term := .ret [0] },
    { params := [.int .w64],
      ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]],
      term := .ret [0] }
  ]
}

/-- Test 2a: Sequential V4 `wpFnTerm` proof lifted in 1 line to concurrent `wpFnConc` over
    `arm64V4ConcLogic` via `wpFnTerm_to_wpFnConc_arm64`. -/
public theorem v4_wpFnTerm_to_wpFnConc_demo (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (buf : BitVec 64) (bs : List (BitVec 8)) (x : BitVec 64) :
    let args : List Val := [.int .w64 x, .int .w64 buf]
    let post : List Val → SepProp := fun rs =>
      match rs with
      | [.int .w64 r] => ⌜r = if x = 0#64 then 1#64 else x + 1#64⌝ ∗ ptsTo buf .full bs
      | _ => ⌜False⌝
    ptsTo buf .full bs ⊢
      wpFnConc arm64V4Arch arm64V4ConcLogic .erased envCtx cfg demoV4Fn ab post post onExit args := by
  intro args post
  refine Entails.trans ?_ (wpFnTerm_to_wpFnConc_arm64 args)
  have _hAnchor : True := trivial
  wp_erased_steps
  wp_erased_split hZero
  · wp_erased_steps; have hx0 : x = 0#64 := by simpa using hZero
    exact pure_sepConj_intro_left (by simp [hx0]) (Entails.refl _)
  · wp_erased_steps; have hxne : x ≠ 0#64 := by simpa using hZero
    exact pure_sepConj_intro_left (by simp [hxne]) (Entails.refl _)

/-- Test 2b: Combined `arm64V4ConcLogic` timeless invariant open + `ProofLib.IPM.Concurrent`
    (`ipm` invariant allocation, `arm64V4ConcLogic.inv_open_timeless_fupd`, atomic invariant
    opening around `WpOneStep`, and `later` strip). -/
public theorem v4_concLogic_and_ipm_concurrent_demo (onExit : ProcessOutcome → Prop)
    (pc nextPc addr : BitVec 64) (N : Namespace) (γ : GName) (v : Nat) (bs : List (BitVec 8))
    (hstep : (ptsTo addr .full bs ∗ ghostExclAuthNat γ v ∗ ghostExclFragNat γ v) ⊢
      WpOneStep onExit (Mask.diff Mask.top N.mask) pc
        (fun opc => (ptsTo addr .full bs ∗ ghostExclAuthNat γ v) ∗
          (⌜opc = some nextPc⌝ ∗ ghostExclFragNat γ v)))
    (hnext : (inv N.mask (ptsTo addr .full bs ∗ ghostExclAuthNat γ v) ∗ ghostExclFragNat γ v) ⊢
      MtWp onExit Mask.top nextPc) :
    (ptsTo addr .full bs ∗ ghostExclAuthNat γ v ∗ ghostExclFragNat γ v) ⊢
      MtWp onExit Mask.top pc := by
  ipm enter as [hpts, hauth, hfrag]
  ipm have mod pers hInv consuming [hpts, hauth] by
    ipm_inv_alloc_now N (ptsTo addr .full bs ∗ ghostExclAuthNat γ v)
  have hConcAgree :
      (inv N.mask (ptsTo addr .full bs ∗ ghostExclAuthNat γ v) ∗ ghostExclFragNat γ v) ⊢
      |={Mask.top,Mask.top}=> (⌜v = v⌝ ∗ ghostExclFragNat γ v) :=
    arm64V4ConcLogic.inv_open_timeless_fupd N.sub_top
      (inferInstance : Objective _) (inferInstance : SepTimeless _)
      (Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))) (fupd_intro _ _))
  ipm have mod [pure _hv, hfrag] consuming [hInv, hfrag] by hConcAgree
  ipm goal apply by ipm_mtWp_step_some (nextPc := nextPc) (P' := ghostExclFragNat γ v)
  ipm goal split left [hfrag]
  · ipm goal apply by ipm_inv_open_timeless_ns N (ptsTo addr .full bs ∗ ghostExclAuthNat γ v)
    ipm goal split left []; · ipm goal exact hInv
    ipm intro hI
    ipm have [hpts, hauth] from hyp hI
    ipm goal apply by hstep; ipm frame
  refine EnvsEntails.later_intro_env ?_; ipm intro hfrag
  ipm goal apply by hnext; ipm frame

/-! ## Section 3: Whole-Binary Single-Thread-to-MT Lifting (`single_to_mt_elfRunsTo`) -/

/-- Test 3: Any single-threaded whole-binary `SingleElfRunsTo` proof for an LSE-only / non-LL/SC binary
    (`NoLlscStore`) lifts in 1 line to unified `ElfRunsTo ... Program.pureMem`. -/
public theorem single_to_mt_elfRunsTo_demo
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → Arm64.State → Prop}
    (helf : SingleElfRunsTo elfBytes pre post oom Program.pureMem)
    (hnoLlsc : ∀ cpu inputs s0 s, cpu.Valid → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      (∃ img, ElfImage.parse elfBytes = .ok img ∧ img.loadState inputs cpu = .ok s0) →
      Arm64.Steps Program.pureMem s0 s → NoLlscStore s) :
    ElfRunsTo elfBytes pre post (fun inputs => liftOom (oom inputs)) Program.pureMem :=
  single_to_mt_elfRunsTo helf fun cpu inputs s0 s _ hcpu hpre hauxv hload hsteps _ =>
    exclMonReady_of_noLlscStore (hnoLlsc cpu inputs s0 s hcpu hpre hauxv hload hsteps)

end ProofLib.Arm64.Testing.Concurrency
