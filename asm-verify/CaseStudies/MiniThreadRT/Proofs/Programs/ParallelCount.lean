/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.ParallelCountAtoms
import CaseStudies.MiniThreadRT.Generated.ParallelCountPlacement
import CaseStudies.MiniThreadRT.Proofs.Pure.Models
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountHelpers
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
import ProofLib.Core.Process.FastElfCore
import ProofLib.Core.Process.ElfInitCore
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Core.BV.FlagsCore
import Iris.BI.DerivedLaws

/-!
# End-to-End Multi-Threaded Panic-Freedom Proof for `parallel_count`

Verifies the real compiled AArch64 static binary `parallel_count_c.elf` under `Program.pureMem`
(`MtStep` + `Syscall.standard`, zero external hooks):

- Every program-level specification (`worker_fn_spec`, `c_main_after_wg_wait`, `c_main_spawn_loop`,
  `c_main_spec`) is proved **parametrically** over an abstract `rt : MiniThreadRTIface Extra addrs`
  from `CaseStudies.MiniThreadRT.Proofs.Runtime.Interface`.
- Reads up to `65536` bytes from `stdin` into `g_data` (`mt_read_stdin_limit`).
- Spawns `workers = min(len, 4)` concurrent worker threads (`mt_spawn`), each counting newlines
  and byte sums on its disjoint slice of `g_data` (`count_chunk` on half-ownership `.own (1/2)`),
  atomically accumulating byte counts into `g_par_bytes` (`ParAtomInv` over `rt.AtomicI64`),
  adding `(lines, sum)` into `(g_par_lines, g_par_sum)` under `g_mu` (`rt.Mutex` + `ParDoneBoxInv`),
  and signaling completion on `g_wg` (`rt.WaitGroup`).
- After `mt_wg_wait(&g_wg)`, `c_main` reclaims `(g_par_lines, g_par_sum)` from `ParDoneBoxInv`,
  recomputes `(seq_lines, seq_sum)` sequentially on its half-ownership of `g_data`, verifies all
  three assertions (`g_par_lines == seq_lines`, `g_par_sum == seq_sum`,
  `mt_atomic_i64_load(&g_par_bytes) == len`), and exits cleanly with `exitCode = 0`, `stderr = []`.
- Only in the final whole-binary `ElfBridge` link theorem `parallelCount_panicFree` is `rt`
  instantiated to `miniThreadRTImpl parallelCountAddrs`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open AsmCore AsmCore.Process
open Arm64 Arm64.Process
open AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragStdin fragStdout fragStderr
  fragFsEntries fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.ParallelCount
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCountHelpers
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
open Iris Iris.BI

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCount

/-! ## 1. Concrete Addresses, Machine Words, and Static ELF Carving Constants -/

private abbrev readStdinPc      : BitVec 64 := 0x10101d8#64
private abbrev startPc          : BitVec 64 := 0x1010214#64
private abbrev mtMutexInitPc    : BitVec 64 := 0x1010224#64
private abbrev mtMutexLockPc    : BitVec 64 := 0x101022c#64
private abbrev mtMutexUnlockPc  : BitVec 64 := 0x101023c#64
private abbrev mtAtomicInitPc   : BitVec 64 := 0x1010244#64
private abbrev mtAtomicAddPc    : BitVec 64 := 0x101024c#64
private abbrev mtAtomicLoadPc   : BitVec 64 := 0x1010254#64
private abbrev mtWgInitPc       : BitVec 64 := 0x101025c#64
private abbrev mtWgAddPc        : BitVec 64 := 0x1010264#64
private abbrev mtWgDonePc       : BitVec 64 := 0x101026c#64
private abbrev mtWgWaitPc       : BitVec 64 := 0x1010290#64
private abbrev mtSpawnPc        : BitVec 64 := 0x10102bc#64
private abbrev countChunkPc     : BitVec 64 := 0x1010304#64
private abbrev workerFnPc       : BitVec 64 := 0x1010340#64
private abbrev cMainPc          : BitVec 64 := 0x10103c4#64

private abbrev gParBytesAddr    : BitVec 64 := 0x1020540#64
private abbrev gMuAddr          : BitVec 64 := 0x1020548#64
private abbrev gParLinesAddr    : BitVec 64 := 0x1020550#64
private abbrev gParSumAddr      : BitVec 64 := 0x1020558#64
private abbrev gWgAddr          : BitVec 64 := 0x1020560#64
private abbrev gDataAddr        : BitVec 64 := 0x1020564#64
private abbrev gArgsAddr        : BitVec 64 := 0x1030568#64
private abbrev gStacksAddr      : BitVec 64 := 0x10305b0#64

private abbrev parallelCountAddrs : MtRuntimeAddrs :=
  { startAddr := startPc
    cMainAddr := cMainPc
    readStdinLimitAddr := readStdinPc
    spawnAddr := mtSpawnPc
    mutexInitAddr := some mtMutexInitPc
    mutexLockAddr := some mtMutexLockPc
    mutexUnlockAddr := some mtMutexUnlockPc
    atomicI64InitAddr := some mtAtomicInitPc
    atomicI64AddAddr := some mtAtomicAddPc
    atomicI64LoadAddr := some mtAtomicLoadPc
    wgInitAddr := some mtWgInitPc
    wgAddAddr := some mtWgAddPc
    wgDoneAddr := some mtWgDonePc
    wgWaitAddr := some mtWgWaitPc }

private abbrev workerFnWords : List (BitVec 32) :=
  [ 0xd10083ff#32, 0xa9014ffe#32, 0xa9404c08#32, 0x910023e2#32
  , 0x910003e3#32, 0xa9007fff#32, 0xaa0803e0#32, 0xaa1303e1#32
  , 0x97ffffe9#32, 0xd503201f#32, 0x10080ec0#32, 0xaa1303e1#32
  , 0x97ffffb7#32, 0xd503201f#32, 0x10080e93#32, 0xaa1303e0#32
  , 0x97ffffab#32, 0x90000088#32, 0xa94027ec#32, 0x9000008a#32
  , 0xf942a90b#32, 0xaa1303e0#32, 0xf942ad4d#32, 0x8b090169#32
  , 0x8b0c01ab#32, 0xf902a909#32, 0xf902ad4b#32, 0x97ffffa4#32
  , 0xa9414ffe#32, 0xd503201f#32, 0x10080d40#32, 0x910083ff#32
  , 0x17ffffab#32 ]

private abbrev cMainPreWords : List (BitVec 32) :=
  [ 0xd101c3ff#32, 0xa9064ff4#32, 0xd503201f#32, 0x10080cb4#32
  , 0xaa1403e0#32, 0x52a00021#32, 0xa9017bfd#32, 0xa9026ffc#32
  , 0xa90367fa#32, 0xa9045ff8#32, 0xa90557f6#32, 0x97ffff7a#32
  , 0x52800088#32, 0xf100101f#32, 0xaa0003f3#32, 0x9a88301b#32
  , 0xd503201f#32, 0x10080ac0#32, 0x97ffff94#32, 0xd503201f#32
  , 0x100809a0#32, 0x97ffff83#32, 0x9000009a#32, 0x90000099#32
  , 0xd503201f#32, 0x100808c0#32, 0xaa1f03e1#32, 0xf902ab5f#32
  , 0xf902af3f#32, 0x97ffff83#32, 0xb4000393#32, 0xaa1f03fc#32
  , 0xd503201f#32, 0x10100915#32, 0xd0000116#32, 0x9116c2d6#32
  , 0xd503201f#32, 0x10080857#32, 0xd503201f#32, 0x10fff718#32
  , 0xaa1b03fd#32 ]

private abbrev cMainLoopWords : List (BitVec 32) :=
  [ 0x9adb0b88#32, 0x8b1c027c#32, 0xaa1703e0#32, 0x52800021#32
  , 0x9adb0b89#32, 0x8b08028a#32, 0xcb080128#32, 0xa90022aa#32
  , 0x97ffff77#32, 0xaa1803e0#32, 0xaa1503e1#32, 0xaa1603e2#32
  , 0x97ffff89#32, 0xf10007bd#32, 0x910042b5#32, 0x91400ad6#32
  , 0x54fffe01#32 ]

private abbrev cMainWaitWords : List (BitVec 32) :=
  [ 0xd503201f#32, 0x10080580#32, 0x97ffff77#32 ]

private abbrev cMainPostWords : List (BitVec 32) :=
  [ 0xd503201f#32, 0x10080540#32, 0x910023e2#32, 0x910003e3#32
  , 0xaa1303e1#32, 0xa9007fff#32, 0x97ffff8d#32, 0xf942ab48#32
  , 0xf94007e9#32, 0xeb09011f#32, 0x54000241#32, 0xf942af28#32
  , 0xf94003e9#32, 0xeb09011f#32, 0x540001c1#32, 0xd503201f#32
  , 0x10080240#32, 0x97ffff56#32, 0xeb13001f#32, 0x54000121#32
  , 0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32
  , 0xa9426ffc#32, 0xa9417bfd#32, 0x9101c3ff#32, 0xd65f03c0#32
  , 0xd503201f#32, 0x10f7e160#32, 0x97ffff15#32 ]

private abbrev cMainWords : List (BitVec 32) :=
  cMainPreWords ++ cMainLoopWords ++ cMainWaitWords ++ cMainPostWords

/-! ## 2. Parametric Helpers, Algebraic BitVec Lemmas & O(1) Stepping Rules -/

private abbrev ParStop := termStop MtPanicFreeExitPhi

private abbrev N_atom : AtomSep.MtIris.Namespace := nsLeft (nsLeft nsRoot)
private abbrev N_mu   : AtomSep.MtIris.Namespace := nsRight (nsLeft nsRoot)
private abbrev N_done : AtomSep.MtIris.Namespace := nsLeft (nsRight nsRoot)
private abbrev N_wg   : AtomSep.MtIris.Namespace := nsRight (nsRight nsRoot)

private theorem coPset_sub_top (E : CoPset) : E ⊆ (⊤ : CoPset) :=
  CoPset.subseteq_top

private def zeroBytes (n : Nat) : List (BitVec 8) := List.replicate n 0#8

private theorem zeroBytes_length (n : Nat) : (zeroBytes n).length = n := List.length_replicate

private theorem bv64_add_const (x a b c : BitVec 64) (h : a + b = c := by rfl) :
    (x + a) + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_sub_add_const (x a b c : BitVec 64) (h : b + c = a := by rfl) :
    (x - a) + b = x - c := by
  rw [← h, BitVec.add_comm b c, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem bv64_add_mul_step (x : BitVec 64) (k w : Nat) :
    (x + BitVec.ofNat 64 (k * w)) + BitVec.ofNat 64 k =
      x + BitVec.ofNat 64 (k * (w + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem bv64_sub_mul_step (x : BitVec 64) (k w : Nat) :
    (x + BitVec.ofNat 64 (k * (w + 1))) - BitVec.ofNat 64 k =
      x + BitVec.ofNat 64 (k * w) := by
  rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem bv64_add_mul_shift (x : BitVec 64) (k w : Nat) :
    (x + BitVec.ofNat 64 k) + BitVec.ofNat 64 (k * w) =
      x + BitVec.ofNat 64 (k * (w + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm, Nat.mul_succ]

private theorem upd_x0_eq_writeReg64 (rb : MachineRegs) (v : BitVec 64) :
    ({ rb with x0 := v } : MachineRegs) = rb.writeReg64 .x0 v := by cases rb; rfl

private theorem mod16_sub_const {sp : BitVec 64} (h : sp.toNat % 16 = 0)
    (k : BitVec 64) (hk : k.toNat % 16 = 0) : (sp - k).toNat % 16 = 0 := by
  have hsub := BitVec.toNat_sub sp k
  omega

private theorem cal_x23_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x23 = a.x23 := h.2.2.2.2.1
private theorem cal_x24_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x24 = a.x24 := h.2.2.2.2.2.1
private theorem cal_x25_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x25 = a.x25 := h.2.2.2.2.2.2.1
private theorem cal_x26_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x26 = a.x26 := h.2.2.2.2.2.2.2.1
private theorem cal_x27_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x27 = a.x27 := h.2.2.2.2.2.2.2.2.1
private theorem cal_x28_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x28 = a.x28 := h.2.2.2.2.2.2.2.2.2.1
private theorem cal_x29_eq {a b : MachineRegs} (h : PreservesCalleeRegs a b) : b.x29 = a.x29 := h.2.2.2.2.2.2.2.2.2.2.1

private theorem chunkLen_le_len (len workers w : Nat) (hw : w < workers) :
    chunkLen len workers w ≤ len := by
  unfold chunkLen chunkEnd chunkStart
  have h1 : (w + 1) * len ≤ workers * len := Nat.mul_le_mul_right len hw
  have h2 : (w + 1) * len / workers ≤ workers * len / workers := Nat.div_le_div_right h1
  have hpos : 0 < workers := Nat.lt_of_le_of_lt (Nat.zero_le w) hw
  rw [Nat.mul_div_cancel_left len hpos] at h2
  exact Nat.le_trans (Nat.sub_le _ _) h2

private theorem replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs}
    (hdec : Arm64.decode word = some inst) (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc word rb = some (pc', rb') := by
  simp [evalPureWord?, hdec, hpure, heval]

private theorem eval_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) rfl rfl

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.readReg64 .x30, rb) :=
  evalPureWord?_of_dec (inst := .ret .x30) (by decide) rfl rfl

private theorem eval_add_imm64 (pc : BitVec 64) (word : BitVec 32) (rd rn : Reg)
    (imm : BitVec 12) (sh : Bool) (delta : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .ADD rd rn imm sh))
    (hdelta : (if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64) = delta := by rfl) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + delta)) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, hdelta, writeReg_W64, readReg_W64]

private theorem eval_sub_imm64 (pc : BitVec 64) (word : BitVec 32) (rd rn : Reg)
    (imm : BitVec 12) (sh : Bool) (delta : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .SUB rd rn imm sh))
    (hdelta : (if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64) = delta := by rfl) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn - delta)) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, hdelta, writeReg_W64, readReg_W64]

private theorem eval_mov_reg64 (pc : BitVec 64) (word : BitVec 32) (rd rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, shiftVal, shift64, writeReg_W64, readReg_W64, readReg64_xzr,
    Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte]

private theorem eval_movz_w32 (pc : BitVec 64) (word : BitVec 32) (rd : Reg)
    (imm : BitVec 16) (sh : Nat) (v : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.moveWide .W32 .MOVZ rd imm sh))
    (hv : ((imm.zeroExtend 64 <<< sh).truncate 32).zeroExtend 64 = v := by rfl) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd v) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, writeReg_W32, hv]

private theorem eval_add_reg64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .ADD rd rn rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, shiftVal, shift64, writeReg_W64, readReg_W64,
    Nat.zero_mod, BitVec.shiftLeft_zero]

private theorem eval_sub_reg64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .SUB rd rn rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn - rb.readReg64 rm)) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, shiftVal, shift64, writeReg_W64, readReg_W64,
    Nat.zero_mod, BitVec.shiftLeft_zero]

private theorem eval_adr_const (pc : BitVec 64) (word : BitVec 32) (page : Bool) (rd : Reg)
    (off target : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.adr page rd off))
    (htgt : (if page then pc &&& 0xfffffffffffff000#64 else pc) + off = target := by rfl) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, htgt]

private theorem eval_bl_const (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64)
    (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl off))
    (htgt : pc + off = target := by rfl) :
    evalPureWord? pc word rb = some (target, rb.writeReg64 .x30 (pc + 4#64)) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, htgt]

private theorem eval_b_const (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64)
    (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.b off))
    (htgt : pc + off = target := by rfl) :
    evalPureWord? pc word rb = some (target, rb) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, htgt]

private theorem eval_bCond_ne_false (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.bCond .NE off))
    (hz : rb.pstate.z = true) :
    evalPureWord? pc word rb = some (pc + 4#64, rb) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem eval_bCond_ne_branch (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64)
    (rb : MachineRegs) (b : Bool)
    (hdec : Arm64.decode word = some (.bCond .NE off))
    (hz : rb.pstate.z = b) (htgt : pc + off = target := by rfl) :
    evalPureWord? pc word rb = some (if b then pc + 4#64 else target, rb) := by
  refine evalPureWord?_of_dec hdec rfl ?_
  cases b <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, htgt]

private theorem eval_cmp_x0_4 (pc : BitVec 64) (rb : MachineRegs) (len : Nat)
    (hx0 : rb.x0 = BitVec.ofNat 64 len) (hlen : len ≤ 65536) :
    ∃ ps : PState, ps.c = decide (4 ≤ len) ∧
      evalPureWord? pc 0xf100101f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0xf100101f#32 = some (.addSubImm .W64 .SUBS .xzr .x0 4#12 false) := by decide
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 len) 4#64, ?_, ?_⟩
  · rw [AtomSep.subPState_c]
    have hle_iff : ((4#64 : BitVec 64) ≤ BitVec.ofNat 64 len) ↔ 4 ≤ len := by
      rw [BitVec.le_def]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
    exact decide_eq_decide.mpr hle_iff
  · refine evalPureWord?_of_dec hdec rfl ?_
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, readReg_W64, readReg64_x0, hx0, writeReg_W64, writeReg64_xzr]
    rfl

private theorem eval_csel_x27_lo (pc : BitVec 64) (rb : MachineRegs) (len : Nat)
    (hx0 : rb.x0 = BitVec.ofNat 64 len) (hx8 : rb.x8 = 4#64) (hc : rb.pstate.c = decide (4 ≤ len)) :
    evalPureWord? pc 0x9a88301b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x27 (BitVec.ofNat 64 (min len 4))) := by
  have hdec : Arm64.decode 0x9a88301b#32 = some (.condSelect .W64 .CSEL .x27 .x0 .x8 .CC) := by decide
  have hmin : (if len < 4 then BitVec.ofNat 64 len else 4#64) = BitVec.ofNat 64 (min len 4) := by
    by_cases h : len < 4
    · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
    · have hge : 4 ≤ len := by omega
      simp [h, Nat.min_eq_right hge]
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, ConditionHolds, hc,
    readReg_W64, readReg64_x0, readReg64_x8, hx0, hx8, writeReg_W64]
  by_cases h : len < 4
  · have hge : ¬ 4 ≤ len := by omega
    simp only [hge, decide_false, Bool.not_false, ↓reduceIte]
    rw [Nat.min_eq_left (Nat.le_of_lt h)]
  · have hge : 4 ≤ len := by omega
    simp only [hge, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right hge]

private theorem eval_cmp_eq_reg (pc : BitVec 64) (word : BitVec 32) (rn rm : Reg) (v : BitVec 64)
    (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0))
    (hrn : rb.readReg64 rn = v) (hrm : rb.readReg64 rm = v) :
    ∃ ps : PState, ps.z = true ∧
      evalPureWord? pc word rb = some (pc + 4#64, rb.setPState ps) := by
  refine ⟨AtomSep.subPState v v, ?_, ?_⟩
  · rw [AtomSep.subPState_z]; simp
  · refine evalPureWord?_of_dec hdec rfl ?_
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, hrn, hrm, Nat.zero_mod,
      BitVec.shiftLeft_zero, writeReg_W64, writeReg64_xzr]

private theorem eval_subs_x29_1 (pc : BitVec 64) (rb : MachineRegs) (rem : Nat)
    (hx29 : rb.x29 = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc 0xf10007bd#32 rb =
        some (pc + 4#64, (rb.writeReg64 .x29 (BitVec.ofNat 64 rem)).setPState ps) := by
  have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have hz : (BitVec.ofNat 64 (rem + 1) == 1#64) = decide (rem = 0) := by
    by_cases h : rem = 0
    · subst h; rfl
    · have hne : BitVec.ofNat 64 (rem + 1) ≠ 1#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem] at this; omega
      simp [h, beq_false_of_ne hne]
  have hdec : Arm64.decode 0xf10007bd#32 = some (.addSubImm .W64 .SUBS .x29 .x29 1#12 false) := by decide
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 (rem + 1)) 1#64, ?_, ?_⟩
  · rw [AtomSep.subPState_z, hz]
  · refine evalPureWord?_of_dec hdec rfl ?_
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, readReg_W64, readReg64_x29, hx29, writeReg_W64,
      Bool.false_eq_true, ↓reduceIte]
    have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
    simp only [h1, hsub]

private theorem eval_udiv_nat (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg)
    (a b : Nat) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.dataProc2 .W64 .UDIV rd rn rm))
    (hrn : rb.readReg64 rn = BitVec.ofNat 64 a)
    (hrm : rb.readReg64 rm = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (BitVec.ofNat 64 (a / b))) := by
  have hbnz : BitVec.ofNat 64 b ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at this; omega
  have hdiv : BitVec.ofNat 64 a / BitVec.ofNat 64 b = BitVec.ofNat 64 (a / b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  refine evalPureWord?_of_dec hdec rfl ?_
  simp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, readReg_W64, hrn, hrm,
    beq_false_of_ne hbnz, Bool.false_eq_true, ↓reduceIte, hdiv, writeReg_W64]

private theorem eval_cbz_x19 (rb : MachineRegs) (len : Nat)
    (hx19 : rb.x19 = BitVec.ofNat 64 len) (hlen : len < 2 ^ 64) :
    evalPureWord? 0x101043c#64 0xb4000393#32 rb =
      some (if len = 0 then 0x10104ac#64 else 0x1010440#64, rb) := by
  have hdec : Arm64.decode 0xb4000393#32 = some (.cbz .W64 false .x19 0x70#64) := by decide
  refine evalPureWord?_of_dec hdec rfl ?_
  by_cases h0 : len = 0
  · subst h0
    simp only [↓reduceIte, AtomSep.evalPureInstr?, readReg_W64, readReg64_x19, hx19]; rfl
  · have hne : BitVec.ofNat 64 len ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at this
      exact h0 this
    simp only [h0, ↓reduceIte, AtomSep.evalPureInstr?, readReg_W64, readReg64_x19, hx19,
      beq_false_of_ne hne, Bool.false_eq_true]; rfl

/-! ### O(1) Direct `codeWords` Stepping Wrappers & Macros -/

section DirectSteps
variable {Extra : Nat → Iris.GFunctor}

private theorem wpStop_cw_pure
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' pcNext : BitVec 64}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    {word : BitVec 32} {rb rb' : MachineRegs}
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hw : ws[idx]? = some word := by rfl)
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc' = pcNext := by rfl) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hnext
  refine wpStop_step_run_lc (wpOneStep_evalPureWord (Extra := Extra) halign heval)
    (R := iprop(regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc'))
    (by
      mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩
      mt_apply (entails_cut (codeWords_lookup idx hw hpc.symm))
      mt_splitl []; · mt_exact hC
      mt_intro #hW
      mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK

private theorem wpStop_cw_pure_lc
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' pcNext : BitVec 64}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    {word : BitVec 32} {rb rb' : MachineRegs}
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hw : ws[idx]? = some word := by rfl)
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc' = pcNext := by rfl) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hnext
  refine wpStop_step_run_lc (wpOneStep_evalPureWord (Extra := Extra) halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc'))
    (by
      mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩
      mt_apply (entails_cut (codeWords_lookup idx hw hpc.symm))
      mt_splitl []; · mt_exact hC
      mt_intro #hW
      mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩; mt_specialize hK with hLc hR; mt_exact hK

private theorem wpStop_cw_stp64_off
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {ea ea2 : BitVec 64}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    (pc pcNext : BitVec 64) (word : BitVec 32) (rn rt1 rt2 : Reg) (off : BitVec 64)
    {old1 old2 v1 v2 : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea)
    (hea2 : ea + 8#64 = ea2)
    (hv1 : rb.readReg64 rt1 = v1) (hv2 : rb.readReg64 rt2 = v2)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hw : ws[idx]? = some word := by rfl)
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc + 4#64 = pcNext := by rfl) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 ea2 (.own 1) old2 ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) v1 -∗ ptsTo64 ea2 (.own 1) v2 -∗
            wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hea2; subst hv1; subst hv2; subst hnext
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_stp64_off (Extra := Extra) (pc := pc) (ea := ea) (off := off)
    (word := word) (old1 := old1) (old2 := old2) (rn := rn) (rt1 := rt1) (rt2 := rt2)
    (rb := rb) (r := r) halign hdec hsp hea)
  mt_splitl []; · mt_apply (codeWords_lookup idx hw hpc.symm); mt_exact hC
  mt_splitl []; · mt_exact hE
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_exact hK

private theorem wpStop_cw_ldp64_off
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {ea ea2 : BitVec 64}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    (pc pcNext : BitVec 64) (word : BitVec 32) (rn rt1 rt2 : Reg) (off : BitVec 64)
    {v1 v2 : BitVec 64} {dq : DFrac} {rb : MachineRegs}
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea)
    (hea2 : ea + 8#64 = ea2)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hw : ws[idx]? = some word := by rfl)
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc + 4#64 = pcNext := by rfl) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 ea2 dq v2 ∗
          (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 ea2 dq v2 -∗
            wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hea2; subst hnext
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩
  mt_apply (wpStop_ldp64_off (Extra := Extra) (pc := pc) (ea := ea) (off := off)
    (word := word) (v1 := v1) (v2 := v2) (rn := rn) (rt1 := rt1) (rt2 := rt2)
    (dq := dq) (rb := rb) halign hdec hsp hea)
  mt_splitl []; · mt_apply (codeWords_lookup idx hw hpc.symm); mt_exact hC
  mt_splitl []; · mt_exact hE
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_exact hK

private theorem wpStop_cw_ldr64_any
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {ea : BitVec 64}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    (pc pcNext : BitVec 64) (word : BitVec 32) (rn rt : Reg) (off : BitVec 64)
    {v : BitVec 64} {dq : DFrac} {rb : MachineRegs}
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hw : ws[idx]? = some word := by rfl)
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc + 4#64 = pcNext := by rfl) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hnext
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩
  mt_apply (wpStop_ldr64_any (Extra := Extra) (pc := pc) (ea := ea) (off := off)
    (word := word) (v := v) (rn := rn) (rt := rt) (dq := dq) (rb := rb) halign hdec hsp hea)
  mt_splitl []; · mt_apply (codeWords_lookup idx hw hpc.symm); mt_exact hC
  mt_splitl []; · mt_exact hE
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hPt]; · mt_exact hPt
  mt_exact hK

private theorem wpStop_cw_str64_off
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {ea : BitVec 64}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    (pc pcNext : BitVec 64) (word : BitVec 32) (rn rt : Reg) (off : BitVec 64)
    {old v : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + off = ea)
    (hv : rb.readReg64 rt = v)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hw : ws[idx]? = some word := by rfl)
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc + 4#64 = pcNext := by rfl) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) v -∗
            wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hv; subst hnext
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩
  mt_apply (wpStop_str64_off (Extra := Extra) (pc := pc) (ea := ea) (off := off)
    (word := word) (old := old) (rn := rn) (rt := rt) (rb := rb) (r := r) halign hdec hrn hea)
  mt_splitl []; · mt_apply (codeWords_lookup idx hw hpc.symm); mt_exact hC
  mt_splitl []; · mt_exact hE
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hPt]; · mt_exact hPt
  mt_exact hK

end DirectSteps

local macro "pc_pure" hC:ident hEr:ident hR:ident base:term:max ws:term:max idx:term:max pcNext:term:max hev:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_cw_pure (pcNext := $pcNext) $base $ws $idx $hev)
    mt_splitl []; · mt_exact $hC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

local macro "pc_pure_lc" hC:ident hEr:ident hR:ident hLc:ident base:term:max ws:term:max idx:term:max pcNext:term:max hev:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  let hLcPat ← `(mtPat| $hLc:ident)
  `(tactic| (
    mt_apply (wpStop_cw_pure_lc (pcNext := $pcNext) $base $ws $idx $hev)
    mt_splitl []; · mt_exact $hC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hLcPat $hRPat))

local macro "pc_stp64" hC:ident hEr:ident hR:ident hEx:ident h1:ident h2:ident base:term:max ws:term:max idx:term:max pc:term:max pcNext:term:max word:term:max rn:term:max rt1:term:max rt2:term:max off:term:max rb:term:max r:term:max old1:term:max old2:term:max hsp:term:max hea:term:max hea2:term:max hv1:term:max hv2:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  let hExPat ← `(mtPat| $hEx:ident)
  let h1Pat ← `(mtPat| $h1:ident)
  let h2Pat ← `(mtPat| $h2:ident)
  `(tactic| (
    mt_apply (wpStop_cw_stp64_off (rb := $rb) (r := $r) (old1 := $old1) (old2 := $old2) $base $ws $idx $pc $pcNext $word $rn $rt1 $rt2 $off $hsp $hea $hea2 $hv1 $hv2 (by decide))
    mt_splitl []; · mt_exact $hC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_splitl [$hEx]; · mt_exact $hEx
    mt_splitl [$h1]; · mt_exact $h1
    mt_splitl [$h2]; · mt_exact $h2
    mt_intro $hRPat $hExPat $h1Pat $h2Pat))

local macro "pc_ldp64" hC:ident hEr:ident hR:ident h1:ident h2:ident base:term:max ws:term:max idx:term:max pc:term:max pcNext:term:max word:term:max rn:term:max rt1:term:max rt2:term:max off:term:max rb:term:max v1:term:max v2:term:max hsp:term:max hea:term:max hea2:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  let h1Pat ← `(mtPat| $h1:ident)
  let h2Pat ← `(mtPat| $h2:ident)
  `(tactic| (
    mt_apply (wpStop_cw_ldp64_off (rb := $rb) (dq := .own 1) (v1 := $v1) (v2 := $v2) $base $ws $idx $pc $pcNext $word $rn $rt1 $rt2 $off $hsp $hea $hea2 (by decide))
    mt_splitl []; · mt_exact $hC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_splitl [$h1]; · mt_exact $h1
    mt_splitl [$h2]; · mt_exact $h2
    mt_intro $hRPat $h1Pat $h2Pat))

local macro "pc_ldr64" hC:ident hEr:ident hR:ident hPt:ident base:term:max ws:term:max idx:term:max pc:term:max pcNext:term:max word:term:max rn:term:max rt:term:max off:term:max rb:term:max v:term:max hsp:term:max hea:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  let hPtPat ← `(mtPat| $hPt:ident)
  `(tactic| (
    mt_apply (wpStop_cw_ldr64_any (rb := $rb) (dq := .own 1) (v := $v) $base $ws $idx $pc $pcNext $word $rn $rt $off $hsp $hea (by decide))
    mt_splitl []; · mt_exact $hC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_splitl [$hPt]; · mt_exact $hPt
    mt_intro $hRPat $hPtPat))

local macro "pc_str64" hC:ident hEr:ident hR:ident hEx:ident hPt:ident base:term:max ws:term:max idx:term:max pc:term:max pcNext:term:max word:term:max rn:term:max rt:term:max off:term:max rb:term:max r:term:max old:term:max hrn:term:max hea:term:max hv:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  let hExPat ← `(mtPat| $hEx:ident)
  let hPtPat ← `(mtPat| $hPt:ident)
  `(tactic| (
    mt_apply (wpStop_cw_str64_off (rb := $rb) (r := $r) (old := $old) $base $ws $idx $pc $pcNext $word $rn $rt $off $hrn $hea $hv (by decide))
    mt_splitl []; · mt_exact $hC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_splitl [$hEx]; · mt_exact $hEx
    mt_splitl [$hPt]; · mt_exact $hPt
    mt_intro $hRPat $hExPat $hPtPat))

/-! ## 3. Parametric Program Specifications over `MiniThreadRTIface` -/

section ParametricHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem pure_emp {φ : Prop} (h : φ) :
    iprop(emp : MtIPropFor Extra) ⊢ iprop(⌜φ⌝) :=
  BI.pure_intro h

private theorem ptsToBytes_rep4_to_ptsTo32 (addr : BitVec 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (List.replicate 4 0#8) ⊢
      ptsTo32 addr (.own 1) 0#32 := by
  have h : List.replicate 4 (0#8 : BitVec 8) = leBytes32 0#32 := rfl
  rw [h, ptsToBytes_leBytes32_eq]

private theorem ptsToBytes_rep8_to_ptsTo64 (addr : BitVec 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (List.replicate 8 0#8) ⊢
      ptsTo64 addr (.own 1) 0#64 := by
  have h : List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 := rfl
  rw [h, ptsToBytes_leBytes64_eq]

private theorem split_worker_stack32 (stackTop : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 8192) :
    ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 : BitVec 64,
        ptsTo64 (stackTop - 32#64) (.own 1) v0 ∗ ptsTo64 (stackTop - 24#64) (.own 1) v1 ∗
        ptsTo64 (stackTop - 16#64) (.own 1) v2 ∗ ptsTo64 (stackTop - 8#64) (.own 1) v3) := by
  have hbase : (stackTop - 8192#64) + BitVec.ofNat 64 8160 = stackTop - 32#64 :=
    bv64_sub_add_const stackTop 8192#64 (BitVec.ofNat 64 8160) 32#64 rfl
  have ha1 : (stackTop - 32#64) + 8#64 = stackTop - 24#64 := bv64_sub_add_const stackTop 32#64 8#64 24#64 rfl
  have ha2 : (stackTop - 24#64) + 8#64 = stackTop - 16#64 := bv64_sub_add_const stackTop 24#64 8#64 16#64 rfl
  have ha3 : (stackTop - 16#64) + 8#64 = stackTop - 8#64 := bv64_sub_add_const stackTop 16#64 8#64 8#64 rfl
  rw [ptsToBytes_split_at (stackTop - 8192#64) (.own 1) bs 8160 (by omega) (by omega), hbase]
  refine sep_elim_right.trans ?_
  let tail := bs.drop 8160
  have htlen : tail.length = 32 := by simp [tail, List.length_drop, hlen]
  rw [ptsToBytes_split_ptsTo64 (stackTop - 32#64) (.own 1) tail (by omega) (by omega), ha1]
  rw [ptsToBytes_split_ptsTo64 (stackTop - 24#64) (.own 1) (tail.drop 8) (by simp [List.length_drop, htlen]) (by simp only [List.length_drop, htlen]; omega), ha2]
  rw [ptsToBytes_split_ptsTo64 (stackTop - 16#64) (.own 1) ((tail.drop 8).drop 8) (by simp [List.length_drop, htlen]) (by simp only [List.length_drop, htlen]; omega), ha3]
  rw [ptsToBytes_split_ptsTo64 (stackTop - 8#64) (.own 1) (((tail.drop 8).drop 8).drop 8) (by simp [List.length_drop, htlen]) (by simp only [List.length_drop, htlen]; omega)]
  mt_start as ⟨h0, ⟨h1, ⟨h2, ⟨h3, _⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE tail 0),
    (Arm64.word64OfBytesLE (tail.drop 8) 0),
    (Arm64.word64OfBytesLE ((tail.drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE (((tail.drop 8).drop 8).drop 8) 0)
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_exact h3

private theorem split_gArgs_pairs (workers : Nat) (hw : workers ≤ 4) :
    ptsToBytes (Extra := Extra) gArgsAddr (.own 1) (zeroBytes 64) ⊢
      bigSepFin workers (fun i =>
        iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val)) (.own 1) 0#64 ∗
              ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val) + 8#64) (.own 1) 0#64)) := by
  dsimp only [zeroBytes]
  have haux : ∀ (n : Nat) (base : BitVec 64) (rem : Nat), 16 * n ≤ rem → rem ≤ 64 →
      ptsToBytes (Extra := Extra) base (.own 1) (List.replicate rem 0#8) ⊢
        bigSepFin n (fun i =>
          iprop(ptsTo64 (base + BitVec.ofNat 64 (16 * i.val)) (.own 1) 0#64 ∗
                ptsTo64 (base + BitVec.ofNat 64 (16 * i.val) + 8#64) (.own 1) 0#64)) := by
    intro n; induction n with
    | zero => intro _ _ _ _; simp only [bigSepFin_zero]; exact affine
    | succ k ih =>
      intro base rem hle hrem
      have hrep : List.replicate rem (0#8 : BitVec 8) =
          List.replicate 8 0#8 ++ List.replicate 8 0#8 ++ List.replicate (rem - 16) 0#8 := by
        rw [← replicate_add, ← replicate_add]; congr 1; omega
      rw [hrep, List.append_assoc,
          ptsToBytes_append base (.own 1) _ _ (by simp [List.length_replicate]; omega),
          List.length_replicate,
          ptsToBytes_append (base + 8#64) (.own 1) _ _ (by simp [List.length_replicate]; omega),
          List.length_replicate,
          bv64_add_const base 8#64 8#64 16#64 rfl,
          bigSepFin_succ]
      mt_start as ⟨h0, ⟨h1, hRest⟩⟩
      mt_splitl [h0, h1]
      · simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero]
        mt_splitl [h0]
        · mt_apply (ptsToBytes_rep8_to_ptsTo64 base); mt_exact h0
        · mt_apply (ptsToBytes_rep8_to_ptsTo64 (base + 8#64)); mt_exact h1
      · have heq : bigSepFin (Extra := Extra) k (fun i =>
            iprop(ptsTo64 ((base + 16#64) + BitVec.ofNat 64 (16 * i.val)) (.own 1) 0#64 ∗
                  ptsTo64 ((base + 16#64) + BitVec.ofNat 64 (16 * i.val) + 8#64) (.own 1) 0#64)) =
          bigSepFin k (fun i =>
            iprop(ptsTo64 (base + BitVec.ofNat 64 (16 * (i.succ).val)) (.own 1) 0#64 ∗
                  ptsTo64 (base + BitVec.ofNat 64 (16 * (i.succ).val) + 8#64) (.own 1) 0#64)) := by
          congr 1; funext i
          simp only [Fin.val_succ, bv64_add_mul_shift base 16 i.val]
        rw [← heq]
        mt_apply (ih (base + 16#64) (rem - 16) (by omega) (by omega)); mt_exact hRest
  exact haux workers gArgsAddr 64 (by omega) (Nat.le_refl 64)

private theorem split_gStacks (workers : Nat) (hw : workers ≤ 4) :
    ptsToBytes (Extra := Extra) gStacksAddr (.own 1) (zeroBytes 32768) ⊢
      bigSepFin workers (fun i =>
        ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) (zeroBytes 8192)) := by
  dsimp only [zeroBytes]
  have haux : ∀ (chunk n : Nat) (base : BitVec 64) (rem : Nat), chunk * n ≤ rem → rem ≤ 32768 →
      ptsToBytes (Extra := Extra) base (.own 1) (List.replicate rem 0#8) ⊢
        bigSepFin n (fun i =>
          ptsToBytes (base + BitVec.ofNat 64 (chunk * i.val)) (.own 1) (List.replicate chunk 0#8)) := by
    intro chunk n; induction n with
    | zero => intro _ _ _ _; simp only [bigSepFin_zero]; exact affine
    | succ k ih =>
      intro base rem hle hrem
      have hle1 : chunk ≤ chunk * (k + 1) := Nat.le_mul_of_pos_right chunk (Nat.succ_pos k)
      have hrep : List.replicate rem (0#8 : BitVec 8) =
          List.replicate chunk 0#8 ++ List.replicate (rem - chunk) 0#8 := by
        rw [← replicate_add]; congr 1; omega
      rw [hrep, ptsToBytes_append base (.own 1) _ _ (by simp only [List.length_replicate]; omega),
          List.length_replicate, bigSepFin_succ]
      mt_start as ⟨h0, hRest⟩
      mt_splitl [h0]
      · simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero]; mt_exact h0
      · have heq : bigSepFin (Extra := Extra) k (fun i =>
            ptsToBytes ((base + BitVec.ofNat 64 chunk) + BitVec.ofNat 64 (chunk * i.val)) (.own 1) (List.replicate chunk 0#8)) =
          bigSepFin k (fun i =>
            ptsToBytes (base + BitVec.ofNat 64 (chunk * (i.succ).val)) (.own 1) (List.replicate chunk 0#8)) := by
          congr 1; funext i
          simp only [Fin.val_succ, bv64_add_mul_shift base chunk i.val]
        rw [← heq]
        have hck : chunk * k ≤ rem - chunk := by
          have : chunk * (k + 1) = chunk * k + chunk := by rw [Nat.mul_add, Nat.mul_one]
          omega
        mt_apply (ih (base + BitVec.ofNat 64 chunk) (rem - chunk) hck (by omega)); mt_exact hRest
  exact haux 8192 workers gStacksAddr 32768 (by omega) (Nat.le_refl 32768)

private theorem bigSepFin_zip {n : Nat} (P Q : Fin n → MtIPropFor Extra) :
    iprop(bigSepFin n P ∗ bigSepFin n Q) ⊢ bigSepFin n (fun i => iprop(P i ∗ Q i)) := by
  induction n with
  | zero => simp only [bigSepFin_zero]; exact sep_elim_left
  | succ k ih =>
    simp only [bigSepFin_succ]
    mt_start as ⟨⟨hP0, hPR⟩, ⟨hQ0, hQR⟩⟩
    mt_splitl [hP0, hQ0]
    · mt_splitl [hP0]; · mt_exact hP0
      mt_exact hQ0
    mt_apply (ih (fun i => P i.succ) (fun i => Q i.succ))
    mt_splitl [hPR]; · mt_exact hPR
    mt_exact hQR

private theorem bigSepFin_unzip {n : Nat} (P Q : Fin n → MtIPropFor Extra) :
    bigSepFin n (fun i => iprop(P i ∗ Q i)) ⊢ iprop(bigSepFin n P ∗ bigSepFin n Q) := by
  induction n with
  | zero => simp only [bigSepFin_zero]; exact BI.sep_emp.mpr
  | succ k ih =>
    simp only [bigSepFin_succ]
    mt_start as ⟨⟨hP0, hQ0⟩, hR⟩
    mt_apply (entails_cut (ih (fun i => P i.succ) (fun i => Q i.succ)))
    mt_splitl [hR]; · mt_exact hR
    mt_intro ⟨hPR, hQR⟩
    mt_splitl [hP0, hPR]
    · mt_splitl [hP0]; · mt_exact hP0
      mt_exact hPR
    mt_splitl [hQ0]; · mt_exact hQ0
    mt_exact hQR

private theorem codeWords_split_cMain :
    codeWords (Extra := Extra) cMainPc cMainWords ⊢
      iprop(codeWords cMainPc cMainPreWords ∗ codeWords 0x1010468#64 cMainLoopWords ∗
            codeWords 0x10104ac#64 cMainWaitWords ∗ codeWords 0x10104b8#64 cMainPostWords) := by
  dsimp only [cMainWords]
  rw [List.append_assoc, List.append_assoc, codeWords_append,
      show cMainPc + BitVec.ofNat 64 (4 * cMainPreWords.length) = 0x1010468#64 from rfl,
      codeWords_append,
      show 0x1010468#64 + BitVec.ofNat 64 (4 * cMainLoopWords.length) = 0x10104ac#64 from rfl,
      codeWords_append,
      show 0x10104ac#64 + BitVec.ofNat 64 (4 * cMainWaitWords.length) = 0x10104b8#64 from rfl]

private theorem split_main_stack112 (sp1 : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 112) :
    ptsToBytes (Extra := Extra) sp1 (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : BitVec 64,
        ptsTo64 sp1 (.own 1) v0 ∗ ptsTo64 (sp1 + 8#64) (.own 1) v1 ∗
        ptsTo64 (sp1 + 0x10#64) (.own 1) v2 ∗ ptsTo64 (sp1 + 0x18#64) (.own 1) v3 ∗
        ptsTo64 (sp1 + 0x20#64) (.own 1) v4 ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) v5 ∗
        ptsTo64 (sp1 + 0x30#64) (.own 1) v6 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) v7 ∗
        ptsTo64 (sp1 + 0x40#64) (.own 1) v8 ∗ ptsTo64 (sp1 + 0x48#64) (.own 1) v9 ∗
        ptsTo64 (sp1 + 0x50#64) (.own 1) v10 ∗ ptsTo64 (sp1 + 0x58#64) (.own 1) v11 ∗
        ptsTo64 (sp1 + 0x60#64) (.own 1) v12 ∗ ptsTo64 (sp1 + 0x68#64) (.own 1) v13) := by
  have hstep : ∀ (off : Nat), off + 8 ≤ 112 →
      ptsToBytes (Extra := Extra) (sp1 + BitVec.ofNat 64 off) (.own 1) (bs.drop off) ⊢
        iprop(∃ v : BitVec 64, ptsTo64 (sp1 + BitVec.ofNat 64 off) (.own 1) v ∗
              ptsToBytes (sp1 + BitVec.ofNat 64 (off + 8)) (.own 1) (bs.drop (off + 8))) := by
    intro off hoff
    have hdl : (bs.drop off).length = 112 - off := by simp [List.length_drop, hlen]
    rw [ptsToBytes_split_ptsTo64 (sp1 + BitVec.ofNat 64 off) (.own 1) (bs.drop off) (by omega) (by omega),
        List.drop_drop, show off + 8 = 8 + off by omega,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm off 8]
    mt_start as ⟨h0, h1⟩; mt_exists (Arm64.word64OfBytesLE (bs.drop off) 0)
    mt_splitl [h0]; · mt_exact h0
    mt_exact h1
  have h0_eq : ptsToBytes (Extra := Extra) sp1 (.own 1) bs =
      ptsToBytes (sp1 + BitVec.ofNat 64 0) (.own 1) (bs.drop 0) := by
    simp only [List.drop_zero, BitVec.add_zero]
  rw [h0_eq]
  mt_start as hB
  mt_apply (entails_cut (hstep 0 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v0, ⟨h0, hB⟩⟩
  mt_apply (entails_cut (hstep 8 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v1, ⟨h1, hB⟩⟩
  mt_apply (entails_cut (hstep 16 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v2, ⟨h2, hB⟩⟩
  mt_apply (entails_cut (hstep 24 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v3, ⟨h3, hB⟩⟩
  mt_apply (entails_cut (hstep 32 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v4, ⟨h4, hB⟩⟩
  mt_apply (entails_cut (hstep 40 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v5, ⟨h5, hB⟩⟩
  mt_apply (entails_cut (hstep 48 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v6, ⟨h6, hB⟩⟩
  mt_apply (entails_cut (hstep 56 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v7, ⟨h7, hB⟩⟩
  mt_apply (entails_cut (hstep 64 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v8, ⟨h8, hB⟩⟩
  mt_apply (entails_cut (hstep 72 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v9, ⟨h9, hB⟩⟩
  mt_apply (entails_cut (hstep 80 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v10, ⟨h10, hB⟩⟩
  mt_apply (entails_cut (hstep 88 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v11, ⟨h11, hB⟩⟩
  mt_apply (entails_cut (hstep 96 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v12, ⟨h12, hB⟩⟩
  mt_apply (entails_cut (hstep 104 (by omega))); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v13, ⟨h13, _⟩⟩
  mt_exists v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13
  mt_splitl [h0]; · rw [BitVec.add_zero]; mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_splitl [h3]; · mt_exact h3
  mt_splitl [h4]; · mt_exact h4
  mt_splitl [h5]; · mt_exact h5
  mt_splitl [h6]; · mt_exact h6
  mt_splitl [h7]; · mt_exact h7
  mt_splitl [h8]; · mt_exact h8
  mt_splitl [h9]; · mt_exact h9
  mt_splitl [h10]; · mt_exact h10
  mt_splitl [h11]; · mt_exact h11
  mt_splitl [h12]; · mt_exact h12
  mt_exact h13

private def mainSavedStack (sp1 retPc s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 : BitVec 64) :
    MtIPropFor Extra :=
  iprop(ptsTo64 (sp1 + 0x10#64) (.own 1) s29 ∗ ptsTo64 (sp1 + 0x18#64) (.own 1) retPc ∗
        ptsTo64 (sp1 + 0x20#64) (.own 1) s28 ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s27 ∗
        ptsTo64 (sp1 + 0x30#64) (.own 1) s26 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s25 ∗
        ptsTo64 (sp1 + 0x40#64) (.own 1) s24 ∗ ptsTo64 (sp1 + 0x48#64) (.own 1) s23 ∗
        ptsTo64 (sp1 + 0x50#64) (.own 1) s22 ∗ ptsTo64 (sp1 + 0x58#64) (.own 1) s21 ∗
        ptsTo64 (sp1 + 0x60#64) (.own 1) s20 ∗ ptsTo64 (sp1 + 0x68#64) (.own 1) s19)

end ParametricHelpers

section ParametricProgram

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR Nat)]
variable [InConstG Extra (AuthSetUR Nat)]
variable [InConstG Extra ExclTokUR]
variable [InConstG Extra AuthNatUR]

private abbrev parWgPost (γAtom : AtomicSumHandle) (γMu : ParCountMuHandle)
    (len workers : Nat) : Fin workers → MtIPropFor Extra :=
  fun i => iprop(natFrag γAtom.done (chunkLen len workers i.val) ∗ natFrag γMu.cnt 1)

/-! ### 3a. Worker Thread Specification (`worker_fn`) -/

private theorem worker_fn_spec (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {childTid : Tid} {bs : List (BitVec 8)} {workers : Nat} (w : Fin workers)
    {γAtom : AtomicSumHandle} {γMu : ParCountMuHandle} {γWg : rt.WgHandle}
    {stackTop : BitVec 64} {stackBytes : List (BitVec 8)} {childRb : MachineRegs}
    (hbs_len : bs.length ≤ 65536) (hsp16 : stackTop.toNat % 16 = 0)
    (hstk_len : stackBytes.length = 8192)
    (hx0 : childRb.x0 = gArgsAddr + BitVec.ofNat 64 (16 * w.val))
    (hsp : childRb.sp = stackTop) :
    iprop(rt.RuntimeCode ∗
          codeWords workerFnPc workerFnWords ∗
          codeWords countChunkPc countChunkWords ∗
          ParAtomInv rt N_atom gParBytesAddr γAtom bs.length ∗
          rt.Mutex N_mu gMuAddr (parMuBody gParLinesAddr gParSumAddr γMu bs workers) ∗
          ParDoneBoxInv N_done gParLinesAddr gParSumAddr γMu bs workers ∗
          rt.WaitGroup N_wg gWgAddr γWg workers (parWgPost γAtom γMu bs.length workers) ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt childTid rb' ∗ erasedTrace) -∗
                wpStop Program.pureMem ParStop childTid ⊤ childRb.x30)) ∗
          regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w.val)) (.own 1)
            (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val)) ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w.val) + 8#64) (.own 1)
            (BitVec.ofNat 64 (chunkLen bs.length workers w.val)) ∗
          ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))
            (.own (Qp.half 1)) (chunkSlice bs workers w.val) ∗
          natFrag γAtom.rem (chunkLen bs.length workers w.val) ∗
          setElem γMu.remSet w.val ∗ rt.WgWorkerTok γWg w.val) ⊢
      wpStop Program.pureMem ParStop childTid ⊤ workerFnPc := by
  mt_start as ⟨#hRT, ⟨#hCW, ⟨#hCC, ⟨#hAtom, ⟨#hMu, ⟨#hBox, ⟨#hWg,
    ⟨#hEr, ⟨#hRet, ⟨hR, ⟨hEx, ⟨hStk, ⟨hA0, ⟨hA1, ⟨hChunk, ⟨hAtomRem, ⟨hSetElem, hWgTok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let sp1 : BitVec 64 := stackTop - 32#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub_const hsp16 32#64 rfl
  mt_apply (entails_cut (split_worker_stack32 stackTop stackBytes hstk_len))
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨hS0, ⟨hS1, ⟨hS2, hS3⟩⟩⟩⟩⟩⟩⟩
  -- +0x00: sub sp, sp, #0x20
  pc_pure hCW hEr hR workerFnPc workerFnWords 0 0x1010344#64 (eval_sub_imm64 0x1010340#64 0xd10083ff#32 .sp .sp 32#12 false 32#64 childRb (by decide))
  let rb0 := childRb.writeReg64 .sp (childRb.readReg64 .sp - 32#64)
  have hsp_rb0 : rb0.sp = sp1 := by reg_proj [rb0, hsp, sp1]
  -- +0x04: stp x30, x19, [sp, #0x10]
  pc_stp64 hCW hEr hR hEx hS2 hS3 workerFnPc workerFnWords 1 0x1010344#64 0x1010348#64 0xa9014ffe#32 .sp .x30 .x19 0x10#64 rb0 none v2 v3
    (fun _ => by rw [hsp_rb0]; exact hsp1_16)
    (by reg_proj [hsp_rb0, sp1]; exact bv64_sub_add_const stackTop 32#64 0x10#64 16#64 rfl)
    (bv64_sub_add_const stackTop 16#64 8#64 8#64 rfl)
    (by reg_proj [rb0]; try rfl) (by reg_proj [rb0]; try rfl)
  -- +0x08: ldp x8, x19, [x0]
  pc_ldp64 hCW hEr hR hA0 hA1 workerFnPc workerFnWords 2 0x1010348#64 0x101034c#64 0xa9404c08#32 .x0 .x8 .x19 0#64 rb0
    (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))
    (BitVec.ofNat 64 (chunkLen bs.length workers w.val))
    (fun h => by cases h)
    (by reg_proj [rb0, hx0]; exact BitVec.add_zero _) rfl
  let rb2 := (rb0.writeReg64 .x8 (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))).writeReg64
    .x19 (BitVec.ofNat 64 (chunkLen bs.length workers w.val))
  -- +0x0c: add x2, sp, #0x8 ; +0x10: mov x3, sp
  pc_pure hCW hEr hR workerFnPc workerFnWords 3 0x1010350#64 (eval_add_imm64 0x101034c#64 0x910023e2#32 .x2 .sp 8#12 false 8#64 rb2 (by decide))
  let rb3 := rb2.writeReg64 .x2 (rb2.readReg64 .sp + 8#64)
  pc_pure hCW hEr hR workerFnPc workerFnWords 4 0x1010354#64 (eval_add_imm64 0x1010350#64 0x910003e3#32 .x3 .sp 0#12 false 0#64 rb3 (by decide))
  let rb4 := rb3.writeReg64 .x3 (rb3.readReg64 .sp + 0#64)
  -- +0x14: stp xzr, xzr, [sp]
  pc_stp64 hCW hEr hR hEx hS0 hS1 workerFnPc workerFnWords 5 0x1010354#64 0x1010358#64 0xa9007fff#32 .sp .xzr .xzr 0#64 rb4 none v0 v1
    (fun _ => by have h : rb4.sp = sp1 := (by reg_proj [rb4, rb3, rb2, hsp_rb0]); rw [h]; exact hsp1_16)
    (by reg_proj [rb4, rb3, rb2, hsp_rb0, sp1]; exact BitVec.add_zero _)
    (bv64_sub_add_const stackTop 32#64 8#64 24#64 rfl)
    (by reg_proj []; try rfl) (by reg_proj []; try rfl)
  -- +0x18: mov x0, x8 ; +0x1c: mov x1, x19 ; +0x20: bl count_chunk
  pc_pure hCW hEr hR workerFnPc workerFnWords 6 0x101035c#64 (eval_mov_reg64 0x1010358#64 0xaa0803e0#32 .x0 .x8 rb4 (by decide))
  let rb6 := rb4.writeReg64 .x0 (rb4.readReg64 .x8)
  pc_pure hCW hEr hR workerFnPc workerFnWords 7 0x1010360#64 (eval_mov_reg64 0x101035c#64 0xaa1303e1#32 .x1 .x19 rb6 (by decide))
  let rb7 := rb6.writeReg64 .x1 (rb6.readReg64 .x19)
  pc_pure hCW hEr hR workerFnPc workerFnWords 8 countChunkPc (eval_bl_const 0x1010360#64 0x97ffffe9#32 (countChunkPc - 0x1010360#64) countChunkPc rb7 (by decide))
  let rb8 := rb7.writeReg64 .x30 0x1010364#64
  have hclen_eq : (chunkSlice bs workers w.val).length = chunkLen bs.length workers w.val :=
    chunkSlice_length bs w.isLt
  have hclen_lt : (chunkSlice bs workers w.val).length < 2 ^ 64 := by
    rw [hclen_eq]; have := chunkLen_le_len bs.length workers w.val w.isLt; omega
  mt_apply (count_chunk_spec (Extra := Extra) (pc := countChunkPc)
    (ptr := gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w.val))
    (outLines := stackTop - 24#64) (outSum := stackTop - 32#64)
    (oldL := 0#64) (oldS := 0#64) (dq := .own (Qp.half 1)) (bs := chunkSlice bs workers w.val)
    (rb := rb8) (r := none) rfl hclen_lt
    (by reg_proj [rb8, rb7, rb6, rb4, rb3, rb2])
    (by rw [hclen_eq]; reg_proj [rb8, rb7, rb6, rb4, rb3, rb2])
    (by reg_proj [rb8, rb7, rb6, rb4, rb3, rb2, hsp_rb0, sp1]; exact bv64_sub_add_const stackTop 32#64 8#64 24#64 rfl)
    (by reg_proj [rb8, rb7, rb6, rb4, rb3, rb2, hsp_rb0, sp1]; exact BitVec.add_zero _))
  mt_splitl []; · mt_exact hCC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hChunk]; · mt_exact hChunk
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS0]; · mt_exact hS0
  mt_intro %rb1 %hcal1 hR hEx hChunk hS1 hS0
  rw [show rb8.x30 = 0x1010364#64 by reg_proj [rb8]]
  have hsp_rb1 : rb1.sp = sp1 := by rw [hcal1.sp_eq]; reg_proj [rb8, rb7, rb6, rb4, rb3, rb2, hsp_rb0]
  have hx19_rb1 : rb1.x19 = BitVec.ofNat 64 (chunkLen bs.length workers w.val) := by
    rw [hcal1.x19_eq]; reg_proj [rb8, rb7, rb6, rb4, rb3, rb2]
  -- +0x24: nop ; +0x28: adr x0, g_par_bytes ; +0x2c: mov x1, x19 ; +0x30: bl mt_atomic_i64_add
  pc_pure hCW hEr hR workerFnPc workerFnWords 9 0x1010368#64 (eval_nop 0x1010364#64 rb1)
  pc_pure hCW hEr hR workerFnPc workerFnWords 10 0x101036c#64 (eval_adr_const 0x1010368#64 0x10080ec0#32 false .x0 (gParBytesAddr - 0x1010368#64) gParBytesAddr rb1 (by decide))
  let rb10 := rb1.writeReg64 .x0 gParBytesAddr
  pc_pure hCW hEr hR workerFnPc workerFnWords 11 0x1010370#64 (eval_mov_reg64 0x101036c#64 0xaa1303e1#32 .x1 .x19 rb10 (by decide))
  let rb11 := rb10.writeReg64 .x1 (rb10.readReg64 .x19)
  pc_pure hCW hEr hR workerFnPc workerFnWords 12 mtAtomicAddPc (eval_bl_const 0x1010370#64 0x97ffffb7#32 (mtAtomicAddPc - 0x1010370#64) mtAtomicAddPc rb11 (by decide))
  let rb12 := rb11.writeReg64 .x30 0x1010374#64
  have hx1_rb12 : rb12.x1 = BitVec.ofNat 64 (chunkLen bs.length workers w.val) := by
    reg_proj [rb12, rb11, rb10, hx19_rb1]
  mt_apply (rt.atomic_i64_add_spec (N := N_atom) (E := ⊤)
    (pc := mtAtomicAddPc) (a := gParBytesAddr) (J := parAtomPred γAtom bs.length)
    (P_in := natFrag γAtom.rem (chunkLen bs.length workers w.val))
    (P_out := fun _ => natFrag γAtom.done (chunkLen bs.length workers w.val))
    (rb := rb12) (r := none) rfl (coPset_sub_top _) (by reg_proj [rb12, rb11, rb10])
    (fun v => by rw [hx1_rb12]; exact parAtom_add_shift (⊤ \ N_atom.mask) γAtom bs.length (chunkLen bs.length workers w.val) v))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hAtom
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hAtomRem]; · mt_exact hAtomRem
  mt_intro %vOld hR hEx hAtomDone
  rw [upd_x0_eq_writeReg64, show rb12.x30 = 0x1010374#64 by reg_proj [rb12]]
  let rb12' := rb12.writeReg64 .x0 vOld
  -- +0x34: nop ; +0x38: adr x19, g_mu ; +0x3c: mov x0, x19 ; +0x40: bl mt_mutex_lock
  pc_pure hCW hEr hR workerFnPc workerFnWords 13 0x1010378#64 (eval_nop 0x1010374#64 rb12')
  pc_pure hCW hEr hR workerFnPc workerFnWords 14 0x101037c#64 (eval_adr_const 0x1010378#64 0x10080e93#32 false .x19 (gMuAddr - 0x1010378#64) gMuAddr rb12' (by decide))
  let rb14 := rb12'.writeReg64 .x19 gMuAddr
  pc_pure hCW hEr hR workerFnPc workerFnWords 15 0x1010380#64 (eval_mov_reg64 0x101037c#64 0xaa1303e0#32 .x0 .x19 rb14 (by decide))
  let rb15 := rb14.writeReg64 .x0 (rb14.readReg64 .x19)
  pc_pure hCW hEr hR workerFnPc workerFnWords 16 mtMutexLockPc (eval_bl_const 0x1010380#64 0x97ffffab#32 (mtMutexLockPc - 0x1010380#64) mtMutexLockPc rb15 (by decide))
  let rb16 := rb15.writeReg64 .x30 0x1010384#64
  mt_apply (rt.mutex_lock_spec (N := N_mu) (E := ⊤)
    (pc := mtMutexLockPc) (m := gMuAddr)
    (R := parMuBody gParLinesAddr gParSumAddr γMu bs workers)
    (rb := rb16) (r := none) rfl (coPset_sub_top _) (by reg_proj [rb16, rb15, rb14]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hMu
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb2_m %hcal2 hR hEx hMuBody
  rw [show rb16.x30 = 0x1010384#64 by reg_proj [rb16]]
  have hsp_rb2 : rb2_m.sp = sp1 := by rw [hcal2.sp_eq]; reg_proj [rb16, rb15, rb14, rb12', rb12, rb11, rb10, hsp_rb1]
  have hx19_rb2 : rb2_m.x19 = gMuAddr := by rw [hcal2.x19_eq]; reg_proj [rb16, rb15, rb14]
  mt_apply (entails_cut (parMuBody_extract (Extra := Extra)
    (gLines := gParLinesAddr) (gSum := gParSumAddr) (γ := γMu) (bs := bs) (workers := workers) w))
  mt_splitl [hMuBody, hSetElem]
  · mt_splitl [hMuBody]; · mt_exact hMuBody
    mt_exact hSetElem
  mt_intro ⟨%rem, ⟨%hwt, ⟨hSetAuth, ⟨hSetElem, ⟨hStep, ⟨hPtL, hPtS⟩⟩⟩⟩⟩⟩
  -- +0x44: adrp x8, 0x1020000
  pc_pure hCW hEr hR workerFnPc workerFnWords 17 0x1010388#64 (eval_adr_const 0x1010384#64 0x90000088#32 true .x8 0x10000#64 0x1020000#64 rb2_m (by decide))
  let rb17 := rb2_m.writeReg64 .x8 0x1020000#64
  -- +0x48: ldp x12, x9, [sp]
  pc_ldp64 hCW hEr hR hS0 hS1 workerFnPc workerFnWords 18 0x1010388#64 0x101038c#64 0xa94027ec#32 .sp .x12 .x9 0#64 rb17
    (sumBytes (chunkSlice bs workers w.val)) (countLines (chunkSlice bs workers w.val))
    (fun _ => by have h : rb17.sp = sp1 := (by reg_proj [rb17, hsp_rb2]); rw [h]; exact hsp1_16)
    (by reg_proj [rb17, hsp_rb2, sp1]; exact BitVec.add_zero _)
    (bv64_sub_add_const stackTop 32#64 8#64 24#64 rfl)
  let rb18 := (rb17.writeReg64 .x12 (sumBytes (chunkSlice bs workers w.val))).writeReg64
    .x9 (countLines (chunkSlice bs workers w.val))
  -- +0x4c: adrp x10, 0x1020000
  pc_pure hCW hEr hR workerFnPc workerFnWords 19 0x1010390#64 (eval_adr_const 0x101038c#64 0x9000008a#32 true .x10 0x10000#64 0x1020000#64 rb18 (by decide))
  let rb19 := rb18.writeReg64 .x10 0x1020000#64
  -- +0x50: ldr x11, [x8, #0x550]
  pc_ldr64 hCW hEr hR hPtL workerFnPc workerFnWords 20 0x1010390#64 0x1010394#64 0xf942a90b#32 .x8 .x11 0x550#64 rb19
    (maskDoneLines bs workers rem)
    (fun h => by cases h) (by reg_proj [rb19, rb18, rb17]; try rfl)
  let rb20 := rb19.writeReg64 .x11 (maskDoneLines bs workers rem)
  -- +0x54: mov x0, x19
  pc_pure hCW hEr hR workerFnPc workerFnWords 21 0x1010398#64 (eval_mov_reg64 0x1010394#64 0xaa1303e0#32 .x0 .x19 rb20 (by decide))
  let rb21 := rb20.writeReg64 .x0 (rb20.readReg64 .x19)
  -- +0x58: ldr x13, [x10, #0x558]
  pc_ldr64 hCW hEr hR hPtS workerFnPc workerFnWords 22 0x1010398#64 0x101039c#64 0xf942ad4d#32 .x10 .x13 0x558#64 rb21
    (maskDoneSum bs workers rem)
    (fun h => by cases h) (by reg_proj [rb21, rb20, rb19]; try rfl)
  let rb22 := rb21.writeReg64 .x13 (maskDoneSum bs workers rem)
  -- +0x5c: add x9, x11, x9 ; +0x60: add x11, x13, x12
  pc_pure hCW hEr hR workerFnPc workerFnWords 23 0x10103a0#64 (eval_add_reg64 0x101039c#64 0x8b090169#32 .x9 .x11 .x9 rb22 (by decide))
  let rb23 := rb22.writeReg64 .x9 (rb22.readReg64 .x11 + rb22.readReg64 .x9)
  pc_pure hCW hEr hR workerFnPc workerFnWords 24 0x10103a4#64 (eval_add_reg64 0x10103a0#64 0x8b0c01ab#32 .x11 .x13 .x12 rb23 (by decide))
  let rb24 := rb23.writeReg64 .x11 (rb23.readReg64 .x13 + rb23.readReg64 .x12)
  -- +0x64: str x9, [x8, #0x550] ; +0x68: str x11, [x10, #0x558]
  pc_str64 hCW hEr hR hEx hPtL workerFnPc workerFnWords 25 0x10103a4#64 0x10103a8#64 0xf902a909#32 .x8 .x9 0x550#64 rb24 none
    (maskDoneLines bs workers rem)
    (fun h => by cases h) (by reg_proj [rb24, rb23, rb22, rb21, rb20, rb19, rb18, rb17]; try rfl)
    (by reg_proj [rb24, rb23, rb22, rb21, rb20, rb19, rb18]; try rfl)
  pc_str64 hCW hEr hR hEx hPtS workerFnPc workerFnWords 26 0x10103a8#64 0x10103ac#64 0xf902ad4b#32 .x10 .x11 0x558#64 rb24 none
    (maskDoneSum bs workers rem)
    (fun h => by cases h) (by reg_proj [rb24, rb23, rb22, rb21, rb20, rb19]; try rfl)
    (by reg_proj [rb24, rb23, rb22, rb21, rb20, rb19, rb18]; try rfl)
  -- Commit update to `ParDoneBoxInv` before unlocking `g_mu`
  mt_apply (entails_cut (parMuBody_commit (Extra := Extra) (N_done := N_done) (E := ⊤)
    (gLines := gParLinesAddr) (gSum := gParSumAddr) (γ := γMu) (bs := bs) (workers := workers) (rem := rem)
    (coPset_sub_top _) w hwt))
  mt_splitl [hSetAuth, hSetElem, hStep, hPtL, hPtS]
  · mt_splitl []; · mt_exact hBox
    mt_splitl [hSetAuth]; · mt_exact hSetAuth
    mt_splitl [hSetElem]; · mt_exact hSetElem
    mt_splitl [hStep]; · mt_exact hStep
    mt_splitl [hPtL]; · mt_exact hPtL
    mt_exact hPtS
  mt_intro hCom; mt_mod hCom as hCom'; mt_cases hCom' as ⟨hMuBody', hCntFrag⟩
  -- +0x6c: bl mt_mutex_unlock
  pc_pure hCW hEr hR workerFnPc workerFnWords 27 mtMutexUnlockPc (eval_bl_const 0x10103ac#64 0x97ffffa4#32 (mtMutexUnlockPc - 0x10103ac#64) mtMutexUnlockPc rb24 (by decide))
  let rb27 := rb24.writeReg64 .x30 0x10103b0#64
  mt_apply (rt.mutex_unlock_spec (N := N_mu) (E := ⊤)
    (pc := mtMutexUnlockPc) (m := gMuAddr)
    (R := parMuBody gParLinesAddr gParSumAddr γMu bs workers)
    (rb := rb27) (r := none) rfl (coPset_sub_top _)
    (by reg_proj [rb27, rb24, rb23, rb22, rb21, rb20, rb19, rb18, rb17, hx19_rb2]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hMu
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hMuBody']; · mt_exact hMuBody'
  mt_intro hR hEx
  rw [show rb27.x30 = 0x10103b0#64 by reg_proj [rb27]]
  -- +0x70: ldp x30, x19, [sp, #0x10]
  pc_ldp64 hCW hEr hR hS2 hS3 workerFnPc workerFnWords 28 0x10103b0#64 0x10103b4#64 0xa9414ffe#32 .sp .x30 .x19 0x10#64 rb27 childRb.x30 childRb.x19
    (fun _ => by have h : rb27.sp = sp1 := (by reg_proj [rb27, rb24, rb23, rb22, rb21, rb20, rb19, rb18, rb17, hsp_rb2]); rw [h]; exact hsp1_16)
    (by reg_proj [rb27, rb24, rb23, rb22, rb21, rb20, rb19, rb18, rb17, hsp_rb2, sp1]; exact bv64_sub_add_const stackTop 32#64 0x10#64 16#64 rfl)
    (bv64_sub_add_const stackTop 16#64 8#64 8#64 rfl)
  let rb28 := (rb27.writeReg64 .x30 childRb.x30).writeReg64 .x19 childRb.x19
  -- +0x74: nop ; +0x78: adr x0, g_wg ; +0x7c: add sp, sp, #0x20 ; +0x80: b mt_wg_done
  pc_pure hCW hEr hR workerFnPc workerFnWords 29 0x10103b8#64 (eval_nop 0x10103b4#64 rb28)
  pc_pure hCW hEr hR workerFnPc workerFnWords 30 0x10103bc#64 (eval_adr_const 0x10103b8#64 0x10080d40#32 false .x0 (gWgAddr - 0x10103b8#64) gWgAddr rb28 (by decide))
  let rb30 := rb28.writeReg64 .x0 gWgAddr
  pc_pure hCW hEr hR workerFnPc workerFnWords 31 0x10103c0#64 (eval_add_imm64 0x10103bc#64 0x910083ff#32 .sp .sp 32#12 false 32#64 rb30 (by decide))
  let rb31 := rb30.writeReg64 .sp (rb30.readReg64 .sp + 32#64)
  pc_pure hCW hEr hR workerFnPc workerFnWords 32 mtWgDonePc (eval_b_const 0x10103c0#64 0x17ffffab#32 (mtWgDonePc - 0x10103c0#64) mtWgDonePc rb31 (by decide))
  mt_apply (rt.wg_done_spec (N := N_wg) (E := ⊤)
    (pc := mtWgDonePc) (wg := gWgAddr) (γ := γWg) (M := workers) (i := w)
    (Q := parWgPost γAtom γMu bs.length workers)
    (rb := rb31) (r := none) rfl (coPset_sub_top _) (by reg_proj [rb31, rb30]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hWgTok]; · mt_exact hWgTok
  mt_splitl [hAtomDone, hCntFrag]
  · dsimp only [parWgPost]
    mt_splitl [hAtomDone]; · mt_exact hAtomDone
    mt_exact hCntFrag
  mt_intro %rb3_end %hcal3 hR _
  rw [show rb31.x30 = childRb.x30 by reg_proj [rb31, rb30, rb28]]
  mt_specialize hRet with %rb3_end
  mt_apply hRet
  mt_splitl [hR]; · mt_exact hR
  mt_exact hEr

/-! ### 3b. Main Thread Epilogue (`0x1010508`..`0x1010524`) & Post-Wait Verification (`0x10104b8`..`0x1010508`) -/

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] [InConstG Extra AuthNatUR] in
private theorem c_main_epilogue
    {sp0 retPc : BitVec 64} {s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 : BitVec 64}
    {rb : MachineRegs}
    (hsp0_16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0 - 0x70#64) :
    iprop(codeWords (Extra := Extra) 0x10104b8#64 cMainPostWords ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          mainSavedStack (sp0 - 0x70#64) retPc s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem ParStop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ 0x1010508#64 := by
  let sp1 : BitVec 64 := sp0 - 0x70#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub_const hsp0_16 0x70#64 rfl
  mt_start as ⟨#hCM, ⟨#hEr, ⟨hR, ⟨hSaved, hRet⟩⟩⟩⟩
  unfold mainSavedStack
  mt_cases hSaved as ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, ⟨hS9, ⟨hS10, ⟨hS11, ⟨hS12, hS13⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  pc_ldp64 hCM hEr hR hS12 hS13 0x10104b8#64 cMainPostWords 20 0x1010508#64 0x101050c#64 0xa9464ff4#32 .sp .x20 .x19 0x60#64 rb s20 s19
    (fun _ => by rw [hsp]; exact hsp1_16) (by reg_proj [hsp, sp1]; try rfl) (bv64_add_const sp1 0x60#64 8#64 0x68#64 rfl)
  let rb1 := (rb.writeReg64 .x20 s20).writeReg64 .x19 s19
  pc_ldp64 hCM hEr hR hS10 hS11 0x10104b8#64 cMainPostWords 21 0x101050c#64 0x1010510#64 0xa94557f6#32 .sp .x22 .x21 0x50#64 rb1 s22 s21
    (fun _ => by have h : rb1.sp = sp1 := (by reg_proj [rb1, hsp, sp1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb1, hsp, sp1]; try rfl) (bv64_add_const sp1 0x50#64 8#64 0x58#64 rfl)
  let rb2 := (rb1.writeReg64 .x22 s22).writeReg64 .x21 s21
  pc_ldp64 hCM hEr hR hS8 hS9 0x10104b8#64 cMainPostWords 22 0x1010510#64 0x1010514#64 0xa9445ff8#32 .sp .x24 .x23 0x40#64 rb2 s24 s23
    (fun _ => by have h : rb2.sp = sp1 := (by reg_proj [rb2, rb1, hsp, sp1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb2, rb1, hsp, sp1]; try rfl) (bv64_add_const sp1 0x40#64 8#64 0x48#64 rfl)
  let rb3 := (rb2.writeReg64 .x24 s24).writeReg64 .x23 s23
  pc_ldp64 hCM hEr hR hS6 hS7 0x10104b8#64 cMainPostWords 23 0x1010514#64 0x1010518#64 0xa94367fa#32 .sp .x26 .x25 0x30#64 rb3 s26 s25
    (fun _ => by have h : rb3.sp = sp1 := (by reg_proj [rb3, rb2, rb1, hsp, sp1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb3, rb2, rb1, hsp, sp1]; try rfl) (bv64_add_const sp1 0x30#64 8#64 0x38#64 rfl)
  let rb4 := (rb3.writeReg64 .x26 s26).writeReg64 .x25 s25
  pc_ldp64 hCM hEr hR hS4 hS5 0x10104b8#64 cMainPostWords 24 0x1010518#64 0x101051c#64 0xa9426ffc#32 .sp .x28 .x27 0x20#64 rb4 s28 s27
    (fun _ => by have h : rb4.sp = sp1 := (by reg_proj [rb4, rb3, rb2, rb1, hsp, sp1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb4, rb3, rb2, rb1, hsp, sp1]; try rfl) (bv64_add_const sp1 0x20#64 8#64 0x28#64 rfl)
  let rb5 := (rb4.writeReg64 .x28 s28).writeReg64 .x27 s27
  pc_ldp64 hCM hEr hR hS2 hS3 0x10104b8#64 cMainPostWords 25 0x101051c#64 0x1010520#64 0xa9417bfd#32 .sp .x29 .x30 0x10#64 rb5 s29 retPc
    (fun _ => by have h : rb5.sp = sp1 := (by reg_proj [rb5, rb4, rb3, rb2, rb1, hsp, sp1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb5, rb4, rb3, rb2, rb1, hsp, sp1]; try rfl) (bv64_add_const sp1 0x10#64 8#64 0x18#64 rfl)
  let rb6 := (rb5.writeReg64 .x29 s29).writeReg64 .x30 retPc
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 26 0x1010524#64 (eval_add_imm64 0x1010520#64 0x9101c3ff#32 .sp .sp 0x70#12 false 0x70#64 rb6 (by decide))
  let rb7 := rb6.writeReg64 .sp (rb6.readReg64 .sp + 0x70#64)
  have hret_eq : rb7.readReg64 .x30 = retPc := by reg_proj [rb7, rb6]
  mt_apply (wpStop_cw_pure (pcNext := retPc) 0x10104b8#64 cMainPostWords 27 (eval_ret 0x1010524#64 rb7) (hnext := hret_eq))
  mt_splitl []; · mt_exact hCM
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_specialize hRet with %rb7 hR
  mt_exact hRet

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem c_main_after_wg_wait (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {bs : List (BitVec 8)} {dq : DFrac} {γAtom : AtomicSumHandle}
    {sp0 : BitVec 64} {oldS0 oldS1 : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hbs_len : bs.length ≤ 65536) (hsp0_16 : sp0.toNat % 16 = 0)
    (hsp : rb.sp = sp0 - 0x70#64) (hx19 : rb.x19 = BitVec.ofNat 64 bs.length)
    (hx25 : rb.x25 = 0x1020000#64) (hx26 : rb.x26 = 0x1020000#64) :
    iprop(rt.RuntimeCode ∗
          codeWords 0x10104b8#64 cMainPostWords ∗
          codeWords countChunkPc countChunkWords ∗
          ParAtomInv rt N_atom gParBytesAddr γAtom bs.length ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          ptsToBytes gDataAddr dq bs ∗
          ptsTo64 gParLinesAddr (.own 1) (countLines bs) ∗
          ptsTo64 gParSumAddr (.own 1) (sumBytes bs) ∗
          natFrag γAtom.done bs.length ∗
          ptsTo64 (sp0 - 0x70#64) (.own 1) oldS0 ∗ ptsTo64 ((sp0 - 0x70#64) + 8#64) (.own 1) oldS1 ∗
          (∀ rb' : MachineRegs, ⌜rb'.sp = sp0 - 0x70#64⌝ -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem ParStop mainTid ⊤ 0x1010508#64)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ 0x10104b8#64 := by
  mt_start as ⟨#hRT, ⟨#hCM, ⟨#hCC, ⟨#hAtom, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hData, ⟨hPtL, ⟨hPtS, ⟨hAtomDone,
    ⟨hS0, ⟨hS1, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let sp1 : BitVec 64 := sp0 - 0x70#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub_const hsp0_16 0x70#64 rfl
  -- 0x10104b8..0x10104c8: nop; adr x0, g_data; add x2, sp, #8; mov x3, sp; mov x1, x19
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 0 0x10104bc#64 (eval_nop 0x10104b8#64 rb)
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 1 0x10104c0#64 (eval_adr_const 0x10104bc#64 0x10080540#32 false .x0 (gDataAddr - 0x10104bc#64) gDataAddr rb (by decide))
  let rb1p := rb.writeReg64 .x0 gDataAddr
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 2 0x10104c4#64 (eval_add_imm64 0x10104c0#64 0x910023e2#32 .x2 .sp 8#12 false 8#64 rb1p (by decide))
  let rb2p := rb1p.writeReg64 .x2 (rb1p.readReg64 .sp + 8#64)
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 3 0x10104c8#64 (eval_add_imm64 0x10104c4#64 0x910003e3#32 .x3 .sp 0#12 false 0#64 rb2p (by decide))
  let rb3p := rb2p.writeReg64 .x3 (rb2p.readReg64 .sp + 0#64)
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 4 0x10104cc#64 (eval_mov_reg64 0x10104c8#64 0xaa1303e1#32 .x1 .x19 rb3p (by decide))
  let rb4p := rb3p.writeReg64 .x1 (rb3p.readReg64 .x19)
  -- 0x10104cc: stp xzr, xzr, [sp]
  pc_stp64 hCM hEr hR hEx hS0 hS1 0x10104b8#64 cMainPostWords 5 0x10104cc#64 0x10104d0#64 0xa9007fff#32 .sp .xzr .xzr 0#64 rb4p r oldS0 oldS1
    (fun _ => by have h : rb4p.sp = sp1 := (by reg_proj [rb4p, rb3p, rb2p, rb1p, hsp, sp1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb4p, rb3p, rb2p, rb1p, hsp, sp1]; exact BitVec.add_zero _) rfl
    (by reg_proj []; try rfl) (by reg_proj []; try rfl)
  -- 0x10104d0: bl count_chunk
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 6 countChunkPc (eval_bl_const 0x10104d0#64 0x97ffff8d#32 (countChunkPc - 0x10104d0#64) countChunkPc rb4p (by decide))
  let rb6p := rb4p.writeReg64 .x30 0x10104d4#64
  mt_apply (count_chunk_spec (Extra := Extra) (pc := countChunkPc)
    (ptr := gDataAddr) (outLines := sp1 + 8#64) (outSum := sp1)
    (oldL := 0#64) (oldS := 0#64) (dq := dq) (bs := bs)
    (rb := rb6p) (r := none) rfl (by omega)
    (by reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p])
    (by reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hx19])
    (by reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hsp, sp1])
    (by reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hsp, sp1]; exact BitVec.add_zero _))
  mt_splitl []; · mt_exact hCC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS0]; · mt_exact hS0
  mt_intro %rb1 %hcal1 hR _ _ hS1 hS0
  rw [show rb6p.x30 = 0x10104d4#64 by reg_proj [rb6p]]
  have hsp_rb1 : rb1.sp = sp1 := by rw [hcal1.sp_eq]; reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hsp, sp1]
  have hx19_rb1 : rb1.x19 = BitVec.ofNat 64 bs.length := by rw [hcal1.x19_eq]; reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hx19]
  have hx25_rb1 : rb1.x25 = 0x1020000#64 := by rw [cal_x25_eq hcal1]; reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hx25]
  have hx26_rb1 : rb1.x26 = 0x1020000#64 := by rw [cal_x26_eq hcal1]; reg_proj [rb6p, rb4p, rb3p, rb2p, rb1p, hx26]
  -- 0x10104d4: ldr x8, [x26, #0x550] ; 0x10104d8: ldr x9, [sp, #0x8]
  pc_ldr64 hCM hEr hR hPtL 0x10104b8#64 cMainPostWords 7 0x10104d4#64 0x10104d8#64 0xf942ab48#32 .x26 .x8 0x550#64 rb1 (countLines bs)
    (fun h => by cases h) (by reg_proj [hx26_rb1]; try rfl)
  let rb7p := rb1.writeReg64 .x8 (countLines bs)
  pc_ldr64 hCM hEr hR hS1 0x10104b8#64 cMainPostWords 8 0x10104d8#64 0x10104dc#64 0xf94007e9#32 .sp .x9 8#64 rb7p (countLines bs)
    (fun _ => by have h : rb7p.sp = sp1 := (by reg_proj [rb7p, hsp_rb1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb7p, hsp_rb1]; try rfl)
  let rb8p := rb7p.writeReg64 .x9 (countLines bs)
  -- 0x10104dc: cmp x8, x9 ; 0x10104e0: b.ne 0x1010528 (not taken)
  obtain ⟨psL, hpsL, hevCmpL⟩ := eval_cmp_eq_reg 0x10104dc#64 0xeb09011f#32 .x8 .x9 (countLines bs) rb8p
    (by decide) (by reg_proj [rb8p, rb7p]) (by reg_proj [rb8p])
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 9 0x10104e0#64 hevCmpL
  let rb9p := rb8p.setPState psL
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 10 0x10104e4#64 (eval_bCond_ne_false 0x10104e0#64 0x54000241#32 0x48#64 rb9p (by decide) (by reg_proj [rb9p, hpsL]))
  -- 0x10104e4: ldr x8, [x25, #0x558] ; 0x10104e8: ldr x9, [sp]
  pc_ldr64 hCM hEr hR hPtS 0x10104b8#64 cMainPostWords 11 0x10104e4#64 0x10104e8#64 0xf942af28#32 .x25 .x8 0x558#64 rb9p (sumBytes bs)
    (fun h => by cases h) (by reg_proj [rb9p, rb8p, rb7p, hx25_rb1]; try rfl)
  let rb11p := rb9p.writeReg64 .x8 (sumBytes bs)
  pc_ldr64 hCM hEr hR hS0 0x10104b8#64 cMainPostWords 12 0x10104e8#64 0x10104ec#64 0xf94003e9#32 .sp .x9 0#64 rb11p (sumBytes bs)
    (fun _ => by have h : rb11p.sp = sp1 := (by reg_proj [rb11p, rb9p, rb8p, rb7p, hsp_rb1]); rw [h]; exact hsp1_16)
    (by reg_proj [rb11p, rb9p, rb8p, rb7p, hsp_rb1]; exact BitVec.add_zero _)
  let rb12p := rb11p.writeReg64 .x9 (sumBytes bs)
  -- 0x10104ec: cmp x8, x9 ; 0x10104f0: b.ne 0x1010528 (not taken)
  obtain ⟨psS, hpsS, hevCmpS⟩ := eval_cmp_eq_reg 0x10104ec#64 0xeb09011f#32 .x8 .x9 (sumBytes bs) rb12p
    (by decide) (by reg_proj [rb12p, rb11p]) (by reg_proj [rb12p])
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 13 0x10104f0#64 hevCmpS
  let rb13p := rb12p.setPState psS
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 14 0x10104f4#64 (eval_bCond_ne_false 0x10104f0#64 0x540001c1#32 0x38#64 rb13p (by decide) (by reg_proj [rb13p, hpsS]))
  -- 0x10104f4: nop ; 0x10104f8: adr x0, g_par_bytes ; 0x10104fc: bl mt_atomic_i64_load
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 15 0x10104f8#64 (eval_nop 0x10104f4#64 rb13p)
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 16 0x10104fc#64 (eval_adr_const 0x10104f8#64 0x10080240#32 false .x0 (gParBytesAddr - 0x10104f8#64) gParBytesAddr rb13p (by decide))
  let rb16p := rb13p.writeReg64 .x0 gParBytesAddr
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 17 mtAtomicLoadPc (eval_bl_const 0x10104fc#64 0x97ffff56#32 (mtAtomicLoadPc - 0x10104fc#64) mtAtomicLoadPc rb16p (by decide))
  let rb17p := rb16p.writeReg64 .x30 0x1010500#64
  mt_apply (rt.atomic_i64_load_spec (N := N_atom) (E := ⊤)
    (pc := mtAtomicLoadPc) (a := gParBytesAddr) (J := parAtomPred γAtom bs.length)
    (P_in := natFrag γAtom.done bs.length)
    (P_out := fun v => iprop(⌜v = BitVec.ofNat 64 bs.length⌝ ∗ natFrag γAtom.done bs.length))
    (rb := rb17p) rfl (coPset_sub_top _) (by reg_proj [rb17p, rb16p])
    (fun v => parAtom_load_exact_shift (⊤ \ N_atom.mask) γAtom bs.length v))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hAtom
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hAtomDone]; · mt_exact hAtomDone
  mt_intro %vBytes hR hOutBytes
  rw [upd_x0_eq_writeReg64, show rb17p.x30 = 0x1010500#64 by reg_proj [rb17p]]
  mt_cases hOutBytes as ⟨%hvBytes, _⟩
  let rb17p' := rb17p.writeReg64 .x0 vBytes
  -- 0x1010500: cmp x0, x19 ; 0x1010504: b.ne 0x1010528 (not taken)
  obtain ⟨psB, hpsB, hevCmpB⟩ := eval_cmp_eq_reg 0x1010500#64 0xeb13001f#32 .x0 .x19
    (BitVec.ofNat 64 bs.length) rb17p' (by decide)
    (by reg_proj [rb17p', hvBytes])
    (by reg_proj [rb17p', rb17p, rb16p, rb13p, rb12p, rb11p, rb9p, rb8p, rb7p, hx19_rb1])
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 18 0x1010504#64 hevCmpB
  let rb18p := rb17p'.setPState psB
  pc_pure hCM hEr hR 0x10104b8#64 cMainPostWords 19 0x1010508#64 (eval_bCond_ne_false 0x1010504#64 0x54000121#32 0x24#64 rb18p (by decide) (by reg_proj [rb18p, hpsB]))
  have hsp_end : rb18p.sp = sp0 - 0x70#64 := by
    reg_proj [rb18p, rb17p', rb17p, rb16p, rb13p, rb12p, rb11p, rb9p, rb8p, rb7p, hsp_rb1, sp1]
  mt_apply (entails_cut (pure_emp (Extra := Extra) hsp_end))
  mt_splitl []; · mt_frame
  mt_intro hSpPure
  mt_specialize hK with %rb18p hSpPure hR
  mt_exact hK

/-! ### 3c. Worker Spawn Loop (`0x1010468`..`0x10104a8`) -/

private def workerBundle (bs : List (BitVec 8)) (workers : Nat)
    (γAtom : AtomicSumHandle) (γMu : ParCountMuHandle) (i : Fin workers) :
    MtIPropFor Extra :=
  iprop(ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers i.val))
          (.own (Qp.half 1)) (chunkSlice bs workers i.val) ∗
        (ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val)) (.own 1) 0#64 ∗
         ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val) + 8#64) (.own 1) 0#64) ∗
        ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) (zeroBytes 8192) ∗
        natFrag γAtom.rem (chunkLen bs.length workers i.val) ∗
        setElem γMu.remSet i.val)

private theorem c_main_spawn_loop (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {bs : List (BitVec 8)} {workers : Nat}
    {γAtom : AtomicSumHandle} {γMu : ParCountMuHandle} {γWg : rt.WgHandle}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hbs_len : bs.length ≤ 65536) (hw_pos : 0 < workers) (hw_le : workers ≤ 4)
    (rem : Nat) (hrem_pos : 0 < rem) :
    ∀ (w : Nat) (hsum : w + rem = workers) (rb : MachineRegs) (r : ExclRes),
      rb.x19 = BitVec.ofNat 64 bs.length →
      rb.x20 = gDataAddr →
      rb.x21 = gArgsAddr + BitVec.ofNat 64 (16 * w) →
      rb.x22 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) →
      rb.x23 = gWgAddr →
      rb.x24 = workerFnPc →
      rb.x27 = BitVec.ofNat 64 workers →
      rb.x28 = BitVec.ofNat 64 (w * bs.length) →
      rb.x29 = BitVec.ofNat 64 rem →
      iprop(rt.RuntimeCode ∗
            codeWords 0x1010468#64 cMainLoopWords ∗
            codeWords workerFnPc workerFnWords ∗
            codeWords countChunkPc countChunkWords ∗
            ParAtomInv rt N_atom gParBytesAddr γAtom bs.length ∗
            rt.Mutex N_mu gMuAddr (parMuBody gParLinesAddr gParSumAddr γMu bs workers) ∗
            ParDoneBoxInv N_done gParLinesAddr gParSumAddr γMu bs workers ∗
            rt.WaitGroup N_wg gWgAddr γWg workers (parWgPost γAtom γMu bs.length workers) ∗
            erasedTrace ∗ (singleThread (.own 1) ∨ multiThreaded) ∗
            regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
            tpidrOwnAt mainTid dqTp tp ∗
            ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
            rt.WgAdder γWg w ∗
            bigSepFin rem (fun j => workerBundle (Extra := Extra) bs workers γAtom γMu ⟨w + j.val, by omega⟩) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26⌝ -∗
              regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗ rt.WgAdder γWg workers -∗
              wpStop Program.pureMem ParStop mainTid ⊤ 0x10104ac#64)) ⊢
        wpStop Program.pureMem ParStop mainTid ⊤ 0x1010468#64 := by
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro w hsum rb r hx19 hx20 hx21 hx22 hx23 hx24 hx27 hx28 hx29
    mt_start as ⟨#hRT, ⟨#hCM, ⟨#hCW, ⟨#hCC,
      ⟨#hAtom, ⟨#hMu, ⟨#hBox, ⟨#hWg, ⟨#hEr, ⟨hSp, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm,
      ⟨hAdder, ⟨hBundles, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rw [bigSepFin_succ]
    mt_cases hBundles as ⟨hHead, hTail⟩
    have hUnfHead : workerBundle (Extra := Extra) bs workers γAtom γMu ⟨w + 0, by omega⟩ ⊢
        iprop(ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w))
                (.own (Qp.half 1)) (chunkSlice bs workers w) ∗
              (ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w)) (.own 1) 0#64 ∗
               ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w) + 8#64) (.own 1) 0#64) ∗
              ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * w)) (.own 1) (zeroBytes 8192) ∗
              natFrag γAtom.rem (chunkLen bs.length workers w) ∗
              setElem γMu.remSet w) := .rfl
    mt_apply (entails_cut hUnfHead); mt_splitl [hHead]; · mt_exact hHead
    mt_intro ⟨hChunk, ⟨⟨hA0, hA1⟩, ⟨hWStk, ⟨hAtomRem, hSetElem⟩⟩⟩⟩
    have hw_lt : w < workers := by omega
    have hwb : w * bs.length ≤ 4 * 65536 := Nat.mul_le_mul (by omega) hbs_len
    have hwb1 : (w + 1) * bs.length ≤ 4 * 65536 := Nat.mul_le_mul (by omega) hbs_len
    let wi : Fin workers := ⟨w, hw_lt⟩
    -- 0x1010468..0x1010480: chunk bounds & arg prep
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 0 0x101046c#64
      (eval_udiv_nat 0x1010468#64 0x9adb0b88#32 .x8 .x28 .x27 (w * bs.length) workers rb
        (by decide) (by reg_proj [hx28]) (by reg_proj [hx27]) (by omega) hw_pos (by omega))
    let rb0 := rb.writeReg64 .x8 (BitVec.ofNat 64 (w * bs.length / workers))
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 1 0x1010470#64 (eval_add_reg64 0x101046c#64 0x8b1c027c#32 .x28 .x19 .x28 rb0 (by decide))
    let rb1l := rb0.writeReg64 .x28 (rb0.readReg64 .x19 + rb0.readReg64 .x28)
    have hx28_next : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (w * bs.length) =
        BitVec.ofNat 64 ((w + 1) * bs.length) := by
      rw [← BitVec.ofNat_add]; congr 1; rw [Nat.succ_mul, Nat.add_comm]
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 2 0x1010474#64 (eval_mov_reg64 0x1010470#64 0xaa1703e0#32 .x0 .x23 rb1l (by decide))
    let rb2l := rb1l.writeReg64 .x0 (rb1l.readReg64 .x23)
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 3 0x1010478#64 (eval_movz_w32 0x1010474#64 0x52800021#32 .x1 1#16 0 1#64 rb2l (by decide))
    let rb3l := rb2l.writeReg64 .x1 1#64
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 4 0x101047c#64
      (eval_udiv_nat 0x1010478#64 0x9adb0b89#32 .x9 .x28 .x27 ((w + 1) * bs.length) workers rb3l
        (by decide) (by reg_proj [rb3l, rb2l, rb1l, rb0, hx19, hx28, hx28_next])
        (by reg_proj [rb3l, rb2l, rb1l, rb0, hx27]) (by omega) hw_pos (by omega))
    let rb4l := rb3l.writeReg64 .x9 (BitVec.ofNat 64 (((w + 1) * bs.length) / workers))
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 5 0x1010480#64 (eval_add_reg64 0x101047c#64 0x8b08028a#32 .x10 .x20 .x8 rb4l (by decide))
    let rb5l := rb4l.writeReg64 .x10 (rb4l.readReg64 .x20 + rb4l.readReg64 .x8)
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 6 0x1010484#64 (eval_sub_reg64 0x1010480#64 0xcb080128#32 .x8 .x9 .x8 rb5l (by decide))
    let rb6l := rb5l.writeReg64 .x8 (rb5l.readReg64 .x9 - rb5l.readReg64 .x8)
    have hclen_sub : BitVec.ofNat 64 (((w + 1) * bs.length) / workers) -
        BitVec.ofNat 64 ((w * bs.length) / workers) =
        BitVec.ofNat 64 (chunkLen bs.length workers w) := by
      have hle : (w * bs.length) / workers ≤ ((w + 1) * bs.length) / workers :=
        Nat.div_le_div_right (Nat.mul_le_mul_right bs.length (Nat.le_succ w))
      apply BitVec.eq_of_toNat_eq
      have h1 : ((w + 1) * bs.length) / workers < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have h2 : (w * bs.length) / workers < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2, chunkLen, chunkEnd, chunkStart]
      omega
    -- 0x1010484: stp x10, x8, [x21]
    pc_stp64 hCM hEr hR hEx hA0 hA1 0x1010468#64 cMainLoopWords 7 0x1010484#64 0x1010488#64 0xa90022aa#32 .x21 .x10 .x8 0#64 rb6l r 0#64 0#64
      (fun h => by cases h)
      (by reg_proj [rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0, hx21]; exact BitVec.add_zero _) rfl
      (by reg_proj [rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0, hx20]; try rfl)
      (by reg_proj [rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0, hclen_sub]; try rfl)
    -- 0x1010488: bl mt_wg_add
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 8 mtWgAddPc (eval_bl_const 0x1010488#64 0x97ffff77#32 (mtWgAddPc - 0x1010488#64) mtWgAddPc rb6l (by decide))
    let rb8l := rb6l.writeReg64 .x30 0x101048c#64
    mt_apply (rt.wg_add_one_spec (N := N_wg) (E := ⊤)
      (pc := mtWgAddPc) (wg := gWgAddr) (γ := γWg) (M := workers) (k := w)
      (Q := parWgPost γAtom γMu bs.length workers)
      (rb := rb8l) (r := none)
      rfl (coPset_sub_top _)
      (by reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0, hx23])
      (by reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l]; rfl) hw_lt)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hWg
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hAdder]; · mt_exact hAdder
    mt_intro %rb1 %hcal1 hR hEx hAdder hWgTok
    rw [show rb8l.x30 = 0x101048c#64 by reg_proj [rb8l]]
    -- 0x101048c: mov x0, x24 ; 0x1010490: mov x1, x21 ; 0x1010494: mov x2, x22 ; 0x1010498: bl mt_spawn
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 9 0x1010490#64 (eval_mov_reg64 0x101048c#64 0xaa1803e0#32 .x0 .x24 rb1 (by decide))
    let rb9l := rb1.writeReg64 .x0 (rb1.readReg64 .x24)
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 10 0x1010494#64 (eval_mov_reg64 0x1010490#64 0xaa1503e1#32 .x1 .x21 rb9l (by decide))
    let rb10l := rb9l.writeReg64 .x1 (rb9l.readReg64 .x21)
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 11 0x1010498#64 (eval_mov_reg64 0x1010494#64 0xaa1603e2#32 .x2 .x22 rb10l (by decide))
    let rb11l := rb10l.writeReg64 .x2 (rb10l.readReg64 .x22)
    pc_pure hCM hEr hR 0x1010468#64 cMainLoopWords 12 mtSpawnPc (eval_bl_const 0x1010498#64 0x97ffff89#32 (mtSpawnPc - 0x1010498#64) mtSpawnPc rb11l (by decide))
    let rb12l := rb11l.writeReg64 .x30 0x101049c#64
    let stackTop : BitVec 64 := gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))
    have hstkTop_sub : stackTop - BitVec.ofNat 64 8192 = gStacksAddr + BitVec.ofNat 64 (8192 * w) :=
      bv64_sub_mul_step gStacksAddr 8192 w
    have hstkTop_16 : stackTop.toNat % 16 = 0 := by
      have h1 : (8192 * (w + 1)) < 2 ^ 64 := by omega
      simp only [stackTop, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
      have : gStacksAddr.toNat = 0x10305b0 := rfl; omega
    have hstkTop_nz : stackTop ≠ 16#64 := fun heq => by
      have h1 : (8192 * (w + 1)) < 2 ^ 64 := by omega
      have := congrArg BitVec.toNat heq
      simp only [stackTop, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at this
      have : gStacksAddr.toNat = 0x10305b0 := rfl
      have : (16#64 : BitVec 64).toNat = 16 := rfl
      omega
    have h1_sp : rb1.sp = rb.sp := by rw [hcal1.sp_eq]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x19 : rb1.x19 = rb.x19 := by rw [hcal1.x19_eq]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x20 : rb1.x20 = rb.x20 := by rw [hcal1.x20_eq]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x21 : rb1.x21 = rb.x21 := by rw [hcal1.x21_eq]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x22 : rb1.x22 = rb.x22 := by rw [hcal1.x22_eq]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x23 : rb1.x23 = rb.x23 := by rw [cal_x23_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x24 : rb1.x24 = rb.x24 := by rw [cal_x24_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x25 : rb1.x25 = rb.x25 := by rw [cal_x25_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x26 : rb1.x26 = rb.x26 := by rw [cal_x26_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x27 : rb1.x27 = rb.x27 := by rw [cal_x27_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    have h1_x28 : rb1.x28 = BitVec.ofNat 64 ((w + 1) * bs.length) := by
      rw [cal_x28_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0, hx19, hx28, hx28_next]
    have h1_x29 : rb1.x29 = rb.x29 := by rw [cal_x29_eq hcal1]; reg_proj [rb8l, rb6l, rb5l, rb4l, rb3l, rb2l, rb1l, rb0]
    let P_child : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords workerFnPc workerFnWords ∗
        codeWords countChunkPc countChunkWords ∗
        ParAtomInv rt N_atom gParBytesAddr γAtom bs.length ∗
        rt.Mutex N_mu gMuAddr (parMuBody gParLinesAddr gParSumAddr γMu bs workers) ∗
        ParDoneBoxInv N_done gParLinesAddr gParSumAddr γMu bs workers ∗
        rt.WaitGroup N_wg gWgAddr γWg workers (parWgPost γAtom γMu bs.length workers) ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w)) (.own 1)
          (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w)) ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w) + 8#64) (.own 1)
          (BitVec.ofNat 64 (chunkLen bs.length workers w)) ∗
        ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers w)) (.own (Qp.half 1))
          (chunkSlice bs workers w) ∗
        natFrag γAtom.rem (chunkLen bs.length workers w) ∗
        setElem γMu.remSet w ∗ rt.WgWorkerTok γWg w)
    let F_parent : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords 0x1010468#64 cMainLoopWords ∗
        codeWords workerFnPc workerFnWords ∗ codeWords countChunkPc countChunkWords ∗
        ParAtomInv rt N_atom gParBytesAddr γAtom bs.length ∗
        rt.Mutex N_mu gMuAddr (parMuBody gParLinesAddr gParSumAddr γMu bs workers) ∗
        ParDoneBoxInv N_done gParLinesAddr gParSumAddr γMu bs workers ∗
        rt.WaitGroup N_wg gWgAddr γWg workers (parWgPost γAtom γMu bs.length workers) ∗
        rt.WgAdder γWg (w + 1) ∗
        bigSepFin rem' (fun j => workerBundle (Extra := Extra) bs workers γAtom γMu ⟨w + (j.val + 1), by omega⟩) ∗
        (∀ rb' : MachineRegs,
          ⌜rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26⌝ -∗
          regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗ rt.WgAdder γWg workers -∗
          wpStop Program.pureMem ParStop mainTid ⊤ 0x10104ac#64))
    mt_apply (rt.spawn_spec_ret (stop := ParStop) (tid := mainTid) (E := ⊤)
      (fn := workerFnPc) (arg := gArgsAddr + BitVec.ofNat 64 (16 * w))
      (stackTop := stackTop) (stackSize := 8192) (stackBytes := zeroBytes 8192)
      (r := none) (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
      (P_child := P_child) (F := F_parent)
      (rb := rb12l)
      hstkTop_16 (by omega) (by decide) (zeroBytes_length 8192)
      (by reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x24, hx24])
      (by reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x21, hx21])
      (by reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x22, hx22, stackTop])
      hstkTop_nz
      (fun rb2 hcal2 => by
        rw [show rb12l.x30 = 0x101049c#64 by reg_proj [rb12l]]
        dsimp only [F_parent]
        mt_start as ⟨#hM, ⟨hR2, ⟨hEx2, ⟨hTp2, ⟨hSas2, ⟨hSm2, ⟨#hEr2,
          ⟨#hRT2, ⟨#hCM2, ⟨#hCW2, ⟨#hCC2,
          ⟨#hAtom2, ⟨#hMu2, ⟨#hBox2, ⟨#hWg2, ⟨hAdder2, ⟨hTail2, hK2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        have hsp12 : rb2.sp = rb.sp := by rw [hcal2.sp_eq]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_sp]
        have hx19_12 : rb2.x19 = rb.x19 := by rw [hcal2.x19_eq]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x19]
        have hx20_12 : rb2.x20 = rb.x20 := by rw [hcal2.x20_eq]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x20]
        have hx21_12 : rb2.x21 = rb.x21 := by rw [hcal2.x21_eq]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x21]
        have hx22_12 : rb2.x22 = rb.x22 := by rw [hcal2.x22_eq]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x22]
        have hx23_12 : rb2.x23 = rb.x23 := by rw [cal_x23_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x23]
        have hx24_12 : rb2.x24 = rb.x24 := by rw [cal_x24_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x24]
        have hx25_12 : rb2.x25 = rb.x25 := by rw [cal_x25_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x25]
        have hx26_12 : rb2.x26 = rb.x26 := by rw [cal_x26_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x26]
        have hx27_12 : rb2.x27 = rb.x27 := by rw [cal_x27_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x27]
        have hx28_12 : rb2.x28 = BitVec.ofNat 64 ((w + 1) * bs.length) := by
          rw [cal_x28_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x28]
        have hx29_2 : rb2.x29 = BitVec.ofNat 64 (rem' + 1) := by
          rw [cal_x29_eq hcal2]; reg_proj [rb12l, rb11l, rb10l, rb9l, h1_x29, hx29]
        -- 0x101049c: subs x29, x29, #1
        obtain ⟨psSub, hpsSub, hevSub⟩ := eval_subs_x29_1 0x101049c#64 rb2 rem' hx29_2 (by omega)
        pc_pure hCM2 hEr2 hR2 0x1010468#64 cMainLoopWords 13 0x10104a0#64 hevSub
        let rb13 := (rb2.writeReg64 .x29 (BitVec.ofNat 64 rem')).setPState psSub
        -- 0x10104a0: add x21, x21, #0x10
        pc_pure hCM2 hEr2 hR2 0x1010468#64 cMainLoopWords 14 0x10104a4#64 (eval_add_imm64 0x10104a0#64 0x910042b5#32 .x21 .x21 0x10#12 false 0x10#64 rb13 (by decide))
        let rb14 := rb13.writeReg64 .x21 (rb13.readReg64 .x21 + 0x10#64)
        -- 0x10104a4: add x22, x22, #0x2, lsl #12
        pc_pure hCM2 hEr2 hR2 0x1010468#64 cMainLoopWords 15 0x10104a8#64 (eval_add_imm64 0x10104a4#64 0x91400ad6#32 .x22 .x22 2#12 true 0x2000#64 rb14 (by decide))
        let rbEnd := rb14.writeReg64 .x22 (rb14.readReg64 .x22 + 0x2000#64)
        -- 0x10104a8: b.ne 0x1010468
        have hevBne := eval_bCond_ne_branch 0x10104a8#64 0x54fffe01#32 0xffffffffffffffc0#64 0x1010468#64
          rbEnd (decide (rem' = 0)) (by decide) (by reg_proj [rbEnd, rb14, rb13, hpsSub]) rfl
        mt_apply (wpStop_cw_pure (pcNext := if decide (rem' = 0) then 0x10104ac#64 else 0x1010468#64) 0x1010468#64 cMainLoopWords 16 hevBne)
        mt_splitl []; · mt_exact hCM2
        mt_splitl []; · mt_exact hEr2
        mt_splitl [hR2]; · mt_exact hR2
        mt_intro hR2
        cases rem' with
        | zero =>
          simp only [decide_true, ↓reduceIte]
          have hw1 : w + 1 = workers := by omega
          rw [hw1]
          have hpres : rbEnd.sp = rb.sp ∧ rbEnd.x19 = rb.x19 ∧ rbEnd.x25 = rb.x25 ∧ rbEnd.x26 = rb.x26 :=
            ⟨by reg_proj [rbEnd, rb14, rb13, hsp12],
             by reg_proj [rbEnd, rb14, rb13, hx19_12],
             by reg_proj [rbEnd, rb14, rb13, hx25_12],
             by reg_proj [rbEnd, rb14, rb13, hx26_12]⟩
          mt_apply (entails_cut (pure_emp (Extra := Extra) hpres)); mt_splitl []; (focus mt_frame); mt_intro hPres
          mt_specialize hK2 with %rbEnd hPres hR2 hEx2 hAdder2; mt_exact hK2
        | succ rem'' =>
          simp only [show ¬(rem'' + 1 = 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hTailEq : bigSepFin (Extra := Extra) (rem'' + 1)
              (fun j => workerBundle bs workers γAtom γMu ⟨w + (j.val + 1), by omega⟩) =
            bigSepFin (Extra := Extra) (rem'' + 1)
              (fun j => workerBundle bs workers γAtom γMu ⟨(w + 1) + j.val, by omega⟩) :=
            congrArg (bigSepFin (rem'' + 1)) (funext fun j =>
              congrArg (workerBundle bs workers γAtom γMu) (Fin.ext (by dsimp; omega)))
          mt_apply (entails_cut (entails_of_eq hTailEq)); mt_splitl [hTail2]; (focus mt_exact hTail2); mt_intro hTail2
          mt_apply (ih (by omega) (w + 1) (by omega) rbEnd none
            (by reg_proj [rbEnd, rb14, rb13, hx19_12, hx19])
            (by reg_proj [rbEnd, rb14, rb13, hx20_12, hx20])
            (by reg_proj [rbEnd, rb14, rb13, hx21_12, hx21]; exact bv64_add_mul_step gArgsAddr 16 w)
            (by reg_proj [rbEnd, rb14, rb13, hx22_12, hx22]; exact bv64_add_mul_step gStacksAddr 8192 (w + 1))
            (by reg_proj [rbEnd, rb14, rb13, hx23_12, hx23])
            (by reg_proj [rbEnd, rb14, rb13, hx24_12, hx24])
            (by reg_proj [rbEnd, rb14, rb13, hx27_12, hx27])
            (by reg_proj [rbEnd, rb14, rb13, hx28_12])
            (by reg_proj [rbEnd, rb14, rb13]))
          mt_splitl []; · mt_exact hRT2
          mt_splitl []; · mt_exact hCM2
          mt_splitl []; · mt_exact hCW2
          mt_splitl []; · mt_exact hCC2
          mt_splitl []; · mt_exact hAtom2
          mt_splitl []; · mt_exact hMu2
          mt_splitl []; · mt_exact hBox2
          mt_splitl []; · mt_exact hWg2
          mt_splitl []; · mt_exact hEr2
          mt_splitl []; · mt_apply BI.or_intro_r; mt_exact hM
          mt_splitl [hR2]; · mt_exact hR2
          mt_splitl [hEx2]; · mt_exact hEx2
          mt_splitl [hTp2]; · mt_exact hTp2
          mt_splitl [hSas2]; · mt_exact hSas2
          mt_splitl [hSm2]; · mt_exact hSm2
          mt_splitl [hAdder2]; · mt_exact hAdder2
          mt_splitl [hTail2]; · mt_exact hTail2
          mt_intro %rb3 %hpres3 hR3 hEx3 hAdder3
          have hpresFinal : rb3.sp = rb.sp ∧ rb3.x19 = rb.x19 ∧ rb3.x25 = rb.x25 ∧ rb3.x26 = rb.x26 :=
            ⟨hpres3.1.trans (by reg_proj [rbEnd, rb14, rb13, hsp12]),
             hpres3.2.1.trans (by reg_proj [rbEnd, rb14, rb13, hx19_12]),
             hpres3.2.2.1.trans (by reg_proj [rbEnd, rb14, rb13, hx25_12]),
             hpres3.2.2.2.trans (by reg_proj [rbEnd, rb14, rb13, hx26_12])⟩
          mt_apply (entails_cut (pure_emp (Extra := Extra) hpresFinal)); mt_splitl []; (focus mt_frame); mt_intro hPF
          mt_specialize hK2 with %rb3 hPF hR3 hEx3 hAdder3; mt_exact hK2)
      (fun childTid childRb stackBytes' _ hx0' hsp' _ hlen' => by
        dsimp only [P_child]
        mt_start as ⟨hRet', ⟨⟨#hRT', ⟨#hCW', ⟨#hCC', ⟨#hAtom', ⟨#hMu', ⟨#hBox', ⟨#hWg',
          ⟨hA0', ⟨hA1', ⟨hChunk', ⟨hARem', ⟨hSE', hWT'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
          ⟨_, ⟨hStk', ⟨hCR', ⟨hCEx', ⟨_, ⟨_, ⟨_, #hEr'⟩⟩⟩⟩⟩⟩⟩⟩⟩
        mt_apply (worker_fn_spec rt (childTid := childTid) (γAtom := γAtom) (γMu := γMu) (γWg := γWg) wi hbs_len hstkTop_16 hlen' hx0' hsp')
        mt_splitl []; · mt_exact hRT'
        mt_splitl []; · mt_exact hCW'
        mt_splitl []; · mt_exact hCC'
        mt_splitl []; · mt_exact hAtom'
        mt_splitl []; · mt_exact hMu'
        mt_splitl []; · mt_exact hBox'
        mt_splitl []; · mt_exact hWg'
        mt_splitl []; · mt_exact hEr'
        mt_splitl [hRet']; · mt_exact hRet'
        mt_splitl [hCR']; · mt_exact hCR'
        mt_splitl [hCEx']; · mt_exact hCEx'
        mt_splitl [hStk']; · mt_exact hStk'
        mt_splitl [hA0']; · mt_exact hA0'
        mt_splitl [hA1']; · mt_exact hA1'
        mt_splitl [hChunk']; · mt_exact hChunk'
        mt_splitl [hARem']; · mt_exact hARem'
        mt_splitl [hSE']; · mt_exact hSE'
        mt_exact hWT'))
    -- Discharge `rt.spawn_spec_ret` preconditions with O(1) splits
    dsimp only [P_child, F_parent]
    rw [hstkTop_sub]
    mt_splitl []; · mt_exact hRT
    mt_splitl [hSp]; · mt_exact hSp
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hTp]; · mt_exact hTp
    mt_splitl [hSas]; · mt_exact hSas
    mt_splitl [hSm]; · mt_exact hSm
    mt_splitl []; · mt_exact hEr
    mt_splitl [hWStk]; · mt_exact hWStk
    mt_splitl [hA0, hA1, hChunk, hAtomRem, hSetElem, hWgTok]
    · mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hCW
      mt_splitl []; · mt_exact hCC
      mt_splitl []; · mt_exact hAtom
      mt_splitl []; · mt_exact hMu
      mt_splitl []; · mt_exact hBox
      mt_splitl []; · mt_exact hWg
      mt_splitl [hA0]; · mt_exact hA0
      mt_splitl [hA1]; · mt_exact hA1
      mt_splitl [hChunk]; · mt_exact hChunk
      mt_splitl [hAtomRem]; · mt_exact hAtomRem
      mt_splitl [hSetElem]; · mt_exact hSetElem
      mt_exact hWgTok
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCM
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hCC
    mt_splitl []; · mt_exact hAtom
    mt_splitl []; · mt_exact hMu
    mt_splitl []; · mt_exact hBox
    mt_splitl []; · mt_exact hWg
    mt_splitl [hAdder]; · mt_exact hAdder
    mt_splitl [hTail]; · mt_exact hTail
    mt_exact hK

/-! ### 3d. Staged `c_main` Proofs (`0x10103c4`..`ret`) -/

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem c_main_empty_branch (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {γAtom : AtomicSumHandle} {sp0 oldS0 oldS1 : BitVec 64} {rb : MachineRegs}
    (hsp0_16 : sp0.toNat % 16 = 0)
    (hsp : rb.sp = sp0 - 0x70#64) (hx19 : rb.x19 = 0#64)
    (hx25 : rb.x25 = 0x1020000#64) (hx26 : rb.x26 = 0x1020000#64) :
    iprop(rt.RuntimeCode ∗
          codeWords 0x10104ac#64 cMainWaitWords ∗
          codeWords 0x10104b8#64 cMainPostWords ∗
          codeWords countChunkPc countChunkWords ∗
          ParAtomInv rt N_atom gParBytesAddr γAtom 0 ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          ptsToBytes gDataAddr (.own 1) [] ∗
          ptsTo64 gParLinesAddr (.own 1) 0#64 ∗
          ptsTo64 gParSumAddr (.own 1) 0#64 ∗
          ptsTo32 gWgAddr (.own 1) 0#32 ∗
          ptsTo64 (sp0 - 0x70#64) (.own 1) oldS0 ∗ ptsTo64 ((sp0 - 0x70#64) + 8#64) (.own 1) oldS1 ∗
          (∀ rb' : MachineRegs, ⌜rb'.sp = sp0 - 0x70#64⌝ -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem ParStop mainTid ⊤ 0x1010508#64)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ 0x10104ac#64 := by
  mt_start as ⟨#hRT, ⟨#hCMWait, ⟨#hCMPost, ⟨#hCC, ⟨#hAtomInv, ⟨#hEr, ⟨hR, ⟨hEx,
    ⟨hData, ⟨hParL, ⟨hParS, ⟨hWgPt, ⟨hS0, ⟨hS1, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (rt.wg_alloc N_wg ⊤ (wg := gWgAddr) 0
    (fun i => Fin.elim0 i) rfl (by decide) (by decide)))
  mt_splitl [hWgPt]; · mt_exact hWgPt
  mt_intro hWA; mt_mod hWA as hWA'; mt_cases hWA' as ⟨%γWg, ⟨#hWgInv, ⟨hAdder, hWaiter⟩⟩⟩
  -- 0x10104ac: nop ; 0x10104b0: adr x0, g_wg (harvest £ 1!) ; 0x10104b4: bl mt_wg_wait
  pc_pure hCMWait hEr hR 0x10104ac#64 cMainWaitWords 0 0x10104b0#64 (eval_nop 0x10104ac#64 rb)
  pc_pure_lc hCMWait hEr hR hLc 0x10104ac#64 cMainWaitWords 1 0x10104b4#64
    (eval_adr_const 0x10104b0#64 0x10080580#32 false .x0 (gWgAddr - 0x10104b0#64) gWgAddr rb (by decide))
  let rb1 := rb.writeReg64 .x0 gWgAddr
  pc_pure hCMWait hEr hR 0x10104ac#64 cMainWaitWords 2 mtWgWaitPc
    (eval_bl_const 0x10104b4#64 0x97ffff77#32 (mtWgWaitPc - 0x10104b4#64) mtWgWaitPc rb1 (by decide))
  let rb2 := rb1.writeReg64 .x30 0x10104b8#64
  mt_apply (rt.wg_wait_spec (N := N_wg) (E := ⊤)
    (pc := mtWgWaitPc) (wg := gWgAddr) (γ := γWg) (M := 0) (Q := fun i => Fin.elim0 i)
    (rb := rb2) rfl (coPset_sub_top _) (by reg_proj [rb2, rb1]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWgInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hLc]; · mt_exact hLc
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hAdder]; · mt_exact hAdder
  mt_splitl [hWaiter]; · mt_exact hWaiter
  mt_intro %rbW %hcalW hR _ _
  rw [show rb2.x30 = 0x10104b8#64 by reg_proj [rb2]]
  have hAtomDone0 : iprop(emp : MtIPropFor Extra) ⊢ natFrag γAtom.done 0 := by rw [natFrag_zero]
  mt_apply (entails_cut hAtomDone0); mt_splitl []; (focus mt_frame); mt_intro hAtomDone
  mt_apply (c_main_after_wg_wait rt (bs := []) (dq := .own 1) (γAtom := γAtom)
    (sp0 := sp0) (oldS0 := oldS0) (oldS1 := oldS1) (rb := rbW) (r := none)
    (by decide) hsp0_16
    (by rw [hcalW.sp_eq]; reg_proj [rb2, rb1, hsp])
    (by rw [hcalW.x19_eq]; reg_proj [rb2, rb1, hx19]; rfl)
    (by rw [cal_x25_eq hcalW]; reg_proj [rb2, rb1, hx25])
    (by rw [cal_x26_eq hcalW]; reg_proj [rb2, rb1, hx26]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hCMPost
  mt_splitl []; · mt_exact hCC
  mt_splitl []; · mt_exact hAtomInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hParL]; · mt_exact hParL
  mt_splitl [hParS]; · mt_exact hParS
  mt_splitl [hAtomDone]; · mt_exact hAtomDone
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_exact hK

private theorem c_main_nonempty_branch (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {bs : List (BitVec 8)} {γAtom : AtomicSumHandle}
    {sp0 oldS0 oldS1 tp sm : BitVec 64} {sas : SigAltStack} {rb : MachineRegs}
    (hbs_pos : 0 < bs.length) (hbs_len : bs.length ≤ 65536) (hsp0_16 : sp0.toNat % 16 = 0)
    (hsp : rb.sp = sp0 - 0x70#64) (hx19 : rb.x19 = BitVec.ofNat 64 bs.length)
    (hx20 : rb.x20 = gDataAddr) (hx25 : rb.x25 = 0x1020000#64) (hx26 : rb.x26 = 0x1020000#64)
    (hx27 : rb.x27 = BitVec.ofNat 64 (min bs.length 4)) :
    iprop(rt.RuntimeCode ∗
          codeWords cMainPc cMainPreWords ∗
          codeWords 0x1010468#64 cMainLoopWords ∗
          codeWords 0x10104ac#64 cMainWaitWords ∗
          codeWords 0x10104b8#64 cMainPostWords ∗
          codeWords workerFnPc workerFnWords ∗
          codeWords countChunkPc countChunkWords ∗
          ParAtomInv rt N_atom gParBytesAddr γAtom bs.length ∗
          erasedTrace ∗ singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ptsToBytes gDataAddr (.own 1) bs ∗
          natFrag γAtom.rem bs.length ∗
          ptsTo32 gMuAddr (.own 1) 0#32 ∗
          ptsTo64 gParLinesAddr (.own 1) 0#64 ∗
          ptsTo64 gParSumAddr (.own 1) 0#64 ∗
          ptsTo32 gWgAddr (.own 1) 0#32 ∗
          ptsToBytes gArgsAddr (.own 1) (zeroBytes 64) ∗
          ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
          ptsTo64 (sp0 - 0x70#64) (.own 1) oldS0 ∗ ptsTo64 ((sp0 - 0x70#64) + 8#64) (.own 1) oldS1 ∗
          (∀ rb' : MachineRegs, ⌜rb'.sp = sp0 - 0x70#64⌝ -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem ParStop mainTid ⊤ 0x1010508#64)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ 0x1010440#64 := by
  mt_start as ⟨#hRT, ⟨#hCMPre, ⟨#hCMLoop, ⟨#hCMWait, ⟨#hCMPost, ⟨#hCW, ⟨#hCC, ⟨#hAtomInv,
    ⟨#hEr, ⟨hSingle, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hData, ⟨hAtomRem, ⟨hMuPt, ⟨hParL, ⟨hParS,
    ⟨hWgPt, ⟨hArgs, ⟨hStacks, ⟨hS0, ⟨hS1, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let workers : Nat := min bs.length 4
  have hw_pos : 0 < workers := by dsimp only [workers]; omega
  have hw_le : workers ≤ 4 := Nat.min_le_right bs.length 4
  -- Split `g_data` into two halves: sequential check + worker chunks
  have hDataHalf : ptsToBytes (Extra := Extra) gDataAddr (.own 1) bs ⊢
      iprop(ptsToBytes gDataAddr (.own (Qp.half 1)) bs ∗
            bigSepFin workers (fun i =>
              ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers i.val))
                (.own (Qp.half 1)) (chunkSlice bs workers i.val))) := by
    have hsp' := ptsToBytes_op (Extra := Extra) gDataAddr (.own (Qp.half 1)) (.own (Qp.half 1)) bs
    have hhalf : (DFrac.own (Qp.half 1) • DFrac.own (Qp.half 1) : DFrac) = DFrac.own 1 := by
      change DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1; rw [Qp.half_add_half]
    rw [hhalf] at hsp'; rw [hsp']
    exact BI.sep_mono_right (ptsToBytes_split_chunks gDataAddr (.own (Qp.half 1)) bs hw_pos (by omega))
  mt_apply (entails_cut hDataHalf); mt_splitl [hData]; · mt_exact hData
  mt_intro ⟨hDataMain, hDataWorkers⟩
  -- Split `natFrag γAtom.rem bs.length` across workers
  have hAtomSplit : natFrag (Extra := Extra) γAtom.rem bs.length ⊢
      bigSepFin workers (fun i => natFrag γAtom.rem (chunkLen bs.length workers i.val)) := by
    have hEq := sumFinNat_chunkLen bs hw_pos
    conv => lhs; rw [← hEq]
    exact bigSepFin_natFrag_split γAtom.rem workers (fun i => chunkLen bs.length workers i.val)
  mt_apply (entails_cut hAtomSplit); mt_splitl [hAtomRem]; · mt_exact hAtomRem
  mt_intro hAtomRems
  -- Allocate `rt.Mutex`, `ParDoneBoxInv`, `rt.WaitGroup`
  mt_apply (entails_cut (parCount_protocol_alloc rt N_mu N_done ⊤
    (gMu := gMuAddr) (gLines := gParLinesAddr) (gSum := gParSumAddr) bs rfl hw_pos))
  mt_splitl [hMuPt, hParL, hParS]
  · mt_splitl [hMuPt]; · mt_exact hMuPt
    mt_splitl [hParL]; · mt_exact hParL
    mt_exact hParS
  mt_intro hPA; mt_mod hPA as hPA'; mt_cases hPA' as ⟨%γMu, ⟨#hMuInv, ⟨#hBoxInv, ⟨hClaim, hSetElems⟩⟩⟩⟩
  mt_apply (entails_cut (rt.wg_alloc N_wg ⊤ (wg := gWgAddr) workers
    (parWgPost γAtom γMu bs.length workers) rfl (by decide) (by omega)))
  mt_splitl [hWgPt]; · mt_exact hWgPt
  mt_intro hWA; mt_mod hWA as hWA'; mt_cases hWA' as ⟨%γWg, ⟨#hWgInv, ⟨hAdder, hWaiter⟩⟩⟩
  -- Split `g_args` and `g_stacks` and zip into `workerBundle`
  mt_apply (entails_cut (split_gArgs_pairs workers hw_le)); mt_splitl [hArgs]; (focus mt_exact hArgs); mt_intro hArgPairs
  mt_apply (entails_cut (split_gStacks workers hw_le)); mt_splitl [hStacks]; (focus mt_exact hStacks); mt_intro hWStacks
  let fData : Fin workers → MtIPropFor Extra := fun i =>
    ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers i.val))
      (.own (Qp.half 1)) (chunkSlice bs workers i.val)
  let fArgs : Fin workers → MtIPropFor Extra := fun i =>
    iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val)) (.own 1) 0#64 ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val) + 8#64) (.own 1) 0#64)
  let fStks : Fin workers → MtIPropFor Extra := fun i =>
    ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) (zeroBytes 8192)
  let fAtom : Fin workers → MtIPropFor Extra := fun i => natFrag γAtom.rem (chunkLen bs.length workers i.val)
  let fSet : Fin workers → MtIPropFor Extra := fun i => setElem γMu.remSet i.val
  let fB45 : Fin workers → MtIPropFor Extra := fun i => iprop(fAtom i ∗ fSet i)
  let fB345 : Fin workers → MtIPropFor Extra := fun i => iprop(fStks i ∗ fB45 i)
  let fB2345 : Fin workers → MtIPropFor Extra := fun i => iprop(fArgs i ∗ fB345 i)
  mt_apply (entails_cut (bigSepFin_zip fAtom fSet))
  mt_splitl [hAtomRems, hSetElems]
  · mt_splitl [hAtomRems]; · mt_exact hAtomRems
    mt_exact hSetElems
  mt_intro hB45
  mt_apply (entails_cut (bigSepFin_zip fStks fB45))
  mt_splitl [hWStacks, hB45]
  · mt_splitl [hWStacks]; · mt_exact hWStacks
    mt_exact hB45
  mt_intro hB345
  mt_apply (entails_cut (bigSepFin_zip fArgs fB345))
  mt_splitl [hArgPairs, hB345]
  · mt_splitl [hArgPairs]; · mt_exact hArgPairs
    mt_exact hB345
  mt_intro hB2345
  mt_apply (entails_cut (bigSepFin_zip fData fB2345))
  mt_splitl [hDataWorkers, hB2345]
  · mt_splitl [hDataWorkers]; · mt_exact hDataWorkers
    mt_exact hB2345
  mt_intro hBundles
  have hBundlesEq : bigSepFin (Extra := Extra) workers (fun i =>
      iprop(ptsToBytes (gDataAddr + BitVec.ofNat 64 (chunkStart bs.length workers i.val))
              (.own (Qp.half 1)) (chunkSlice bs workers i.val) ∗
            (ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val)) (.own 1) 0#64 ∗
             ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * i.val) + 8#64) (.own 1) 0#64) ∗
            ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) (zeroBytes 8192) ∗
            natFrag γAtom.rem (chunkLen bs.length workers i.val) ∗
            setElem γMu.remSet i.val)) =
    bigSepFin workers (fun j => workerBundle bs workers γAtom γMu ⟨0 + j.val, by omega⟩) := by
    congr 1; funext j; unfold workerBundle; simp only [Nat.zero_add]
  mt_apply (entails_cut (entails_of_eq hBundlesEq)); mt_splitl [hBundles]; (focus mt_exact hBundles); mt_intro hBundles
  -- 0x1010440..0x1010464: setup loop registers x28, x21, x22, x23, x24, x29
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 31 0x1010444#64 (eval_mov_reg64 0x1010440#64 0xaa1f03fc#32 .x28 .xzr rb (by decide))
  let rb31 := rb.writeReg64 .x28 (rb.readReg64 .xzr)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 32 0x1010448#64 (eval_nop 0x1010444#64 rb31)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 33 0x101044c#64 (eval_adr_const 0x1010448#64 0x10100915#32 false .x21 (gArgsAddr - 0x1010448#64) gArgsAddr rb31 (by decide))
  let rb33 := rb31.writeReg64 .x21 gArgsAddr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 34 0x1010450#64 (eval_adr_const 0x101044c#64 0xd0000116#32 true .x22 0x22000#64 0x1032000#64 rb33 (by decide))
  let rb34 := rb33.writeReg64 .x22 0x1032000#64
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 35 0x1010454#64 (eval_add_imm64 0x1010450#64 0x9116c2d6#32 .x22 .x22 0x5b0#12 false 0x5b0#64 rb34 (by decide))
  let rb35 := rb34.writeReg64 .x22 (rb34.readReg64 .x22 + 0x5b0#64)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 36 0x1010458#64 (eval_nop 0x1010454#64 rb35)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 37 0x101045c#64 (eval_adr_const 0x1010458#64 0x10080857#32 false .x23 (gWgAddr - 0x1010458#64) gWgAddr rb35 (by decide))
  let rb37 := rb35.writeReg64 .x23 gWgAddr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 38 0x1010460#64 (eval_nop 0x101045c#64 rb37)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 39 0x1010464#64 (eval_adr_const 0x1010460#64 0x10fff718#32 false .x24 (workerFnPc - 0x1010460#64) workerFnPc rb37 (by decide))
  let rb39 := rb37.writeReg64 .x24 workerFnPc
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 40 0x1010468#64 (eval_mov_reg64 0x1010464#64 0xaa1b03fd#32 .x29 .x27 rb39 (by decide))
  let rb40 := rb39.writeReg64 .x29 (rb39.readReg64 .x27)
  -- Run spawn loop (`0x1010468`)
  mt_apply (c_main_spawn_loop rt (bs := bs) (workers := workers) (γAtom := γAtom) (γMu := γMu) (γWg := γWg)
    (dqTp := .discard) (tp := tp) (sas := sas) (sm := sm) hbs_len hw_pos hw_le workers hw_pos 0 (by omega) rb40 none
    (by reg_proj [rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx19])
    (by reg_proj [rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx20])
    (by reg_proj [rb40, rb39, rb37, rb35, rb34, rb33]; rfl)
    (by reg_proj [rb40, rb39, rb37, rb35, rb34]; rfl)
    (by reg_proj [rb40, rb39, rb37])
    (by reg_proj [rb40, rb39])
    (by reg_proj [rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx27]; rfl)
    (by reg_proj [rb40, rb39, rb37, rb35, rb34, rb33, rb31]; rw [Nat.zero_mul])
    (by reg_proj [rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx27]; rfl))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hCMLoop
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact hCC
  mt_splitl []; · mt_exact hAtomInv
  mt_splitl []; · mt_exact hMuInv
  mt_splitl []; · mt_exact hBoxInv
  mt_splitl []; · mt_exact hWgInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_apply BI.or_intro_l; mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hAdder]; · mt_exact hAdder
  mt_splitl [hBundles]; · mt_exact hBundles
  mt_intro %rbL %hpresL hR hEx hAdder
  -- 0x10104ac: nop ; 0x10104b0: adr x0, g_wg (harvest £ 1!) ; 0x10104b4: bl mt_wg_wait
  pc_pure hCMWait hEr hR 0x10104ac#64 cMainWaitWords 0 0x10104b0#64 (eval_nop 0x10104ac#64 rbL)
  pc_pure_lc hCMWait hEr hR hLc 0x10104ac#64 cMainWaitWords 1 0x10104b4#64
    (eval_adr_const 0x10104b0#64 0x10080580#32 false .x0 (gWgAddr - 0x10104b0#64) gWgAddr rbL (by decide))
  let rbW1 := rbL.writeReg64 .x0 gWgAddr
  pc_pure hCMWait hEr hR 0x10104ac#64 cMainWaitWords 2 mtWgWaitPc
    (eval_bl_const 0x10104b4#64 0x97ffff77#32 (mtWgWaitPc - 0x10104b4#64) mtWgWaitPc rbW1 (by decide))
  let rbW2 := rbW1.writeReg64 .x30 0x10104b8#64
  mt_apply (rt.wg_wait_spec (N := N_wg) (E := ⊤)
    (pc := mtWgWaitPc) (wg := gWgAddr) (γ := γWg) (M := workers)
    (Q := parWgPost γAtom γMu bs.length workers)
    (rb := rbW2) rfl (coPset_sub_top _) (by reg_proj [rbW2, rbW1]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWgInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hLc]; · mt_exact hLc
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hAdder]; · mt_exact hAdder
  mt_splitl [hWaiter]; · mt_exact hWaiter
  mt_intro %rbW %hcalW hR _ hQAll
  rw [show rbW2.x30 = 0x10104b8#64 by reg_proj [rbW2]]
  -- Unzip `parWgPost`, recombine `natFrag γAtom.done`, reclaim `(g_par_lines, g_par_sum)`
  mt_apply (entails_cut (bigSepFin_unzip
    (fun i : Fin workers => natFrag (Extra := Extra) γAtom.done (chunkLen bs.length workers i.val))
    (fun _ : Fin workers => natFrag (Extra := Extra) γMu.cnt 1)))
  mt_splitl [hQAll]; · mt_exact hQAll
  mt_intro ⟨hAtomDones, hMuCnts⟩
  have hAtomComb : bigSepFin (Extra := Extra) workers
      (fun i => natFrag γAtom.done (chunkLen bs.length workers i.val)) ⊢ natFrag γAtom.done bs.length := by
    have hEq := sumFinNat_chunkLen bs hw_pos
    conv => rhs; rw [← hEq]
    exact bigSepFin_natFrag_combine γAtom.done workers (fun i => chunkLen bs.length workers i.val)
  mt_apply (entails_cut hAtomComb); mt_splitl [hAtomDones]; (focus mt_exact hAtomDones); mt_intro hAtomDone
  mt_apply (entails_cut (parCount_main_reclaim (Extra := Extra) (N_done := N_done) (E := ⊤)
    (coPset_sub_top _) (gLines := gParLinesAddr) (gSum := gParSumAddr) (γ := γMu) (bs := bs) (workers := workers)))
  mt_splitl [hClaim, hMuCnts]
  · mt_splitl []; · mt_exact hBoxInv
    mt_splitl [hClaim]; · mt_exact hClaim
    mt_exact hMuCnts
  mt_intro hRec; mt_mod hRec as hRec'; mt_cases hRec' as ⟨hParL, hParS⟩
  mt_apply (c_main_after_wg_wait rt (bs := bs) (dq := .own (Qp.half 1)) (γAtom := γAtom)
    (sp0 := sp0) (oldS0 := oldS0) (oldS1 := oldS1) (rb := rbW) (r := none)
    hbs_len hsp0_16
    (by rw [hcalW.sp_eq]; reg_proj [rbW2, rbW1, hpresL.1, rb40, rb39, rb37, rb35, rb34, rb33, rb31, hsp])
    (by rw [hcalW.x19_eq]; reg_proj [rbW2, rbW1, hpresL.2.1, rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx19])
    (by rw [cal_x25_eq hcalW]; reg_proj [rbW2, rbW1, hpresL.2.2.1, rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx25])
    (by rw [cal_x26_eq hcalW]; reg_proj [rbW2, rbW1, hpresL.2.2.2, rb40, rb39, rb37, rb35, rb34, rb33, rb31, hx26]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hCMPost
  mt_splitl []; · mt_exact hCC
  mt_splitl []; · mt_exact hAtomInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hDataMain]; · mt_exact hDataMain
  mt_splitl [hParL]; · mt_exact hParL
  mt_splitl [hParS]; · mt_exact hParS
  mt_splitl [hAtomDone]; · mt_exact hAtomDone
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_exact hK

private theorem c_main_init_sync (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {bs : List (BitVec 8)} {sp0 oldS0 oldS1 tp sm : BitVec 64} {sas : SigAltStack}
    {rb1 : MachineRegs}
    (hbs_len : bs.length ≤ 65536) (hsp0_16 : sp0.toNat % 16 = 0)
    (hsp : rb1.sp = sp0 - 0x70#64) (hx0 : rb1.x0 = BitVec.ofNat 64 bs.length)
    (hx20 : rb1.x20 = gDataAddr) :
    iprop(rt.RuntimeCode ∗
          codeWords cMainPc cMainPreWords ∗
          codeWords 0x1010468#64 cMainLoopWords ∗
          codeWords 0x10104ac#64 cMainWaitWords ∗
          codeWords 0x10104b8#64 cMainPostWords ∗
          codeWords workerFnPc workerFnWords ∗
          codeWords countChunkPc countChunkWords ∗
          erasedTrace ∗ singleThread (.own 1) ∗
          regsOwnAt mainTid rb1 ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ptsToBytes gDataAddr (.own 1) bs ∗
          ptsTo64 gParBytesAddr (.own 1) 0#64 ∗
          ptsTo32 gMuAddr (.own 1) 0#32 ∗
          ptsTo64 gParLinesAddr (.own 1) 0#64 ∗
          ptsTo64 gParSumAddr (.own 1) 0#64 ∗
          ptsTo32 gWgAddr (.own 1) 0#32 ∗
          ptsToBytes gArgsAddr (.own 1) (zeroBytes 64) ∗
          ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
          ptsTo64 (sp0 - 0x70#64) (.own 1) oldS0 ∗ ptsTo64 ((sp0 - 0x70#64) + 8#64) (.own 1) oldS1 ∗
          (∀ rb' : MachineRegs, ⌜rb'.sp = sp0 - 0x70#64⌝ -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem ParStop mainTid ⊤ 0x1010508#64)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ 0x10103f4#64 := by
  mt_start as ⟨#hRT, ⟨#hCMPre, ⟨#hCMLoop, ⟨#hCMWait, ⟨#hCMPost, ⟨#hCW, ⟨#hCC,
    ⟨#hEr, ⟨hSingle, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hData, ⟨hParB, ⟨hMuPt, ⟨hParL, ⟨hParS,
    ⟨hWgPt, ⟨hArgs, ⟨hStacks, ⟨hS0, ⟨hS1, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10103f4..0x1010400: mov w8, #4; cmp x0, #4; mov x19, x0; csel x27, x0, x8, lo
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 12 0x10103f8#64 (eval_movz_w32 0x10103f4#64 0x52800088#32 .x8 4#16 0 4#64 rb1 (by decide))
  let rb12 := rb1.writeReg64 .x8 4#64
  obtain ⟨ps4, hps4, hev4⟩ := eval_cmp_x0_4 0x10103f8#64 rb12 bs.length (by reg_proj [rb12, hx0]) hbs_len
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 13 0x10103fc#64 hev4
  let rb13 := rb12.setPState ps4
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 14 0x1010400#64 (eval_mov_reg64 0x10103fc#64 0xaa0003f3#32 .x19 .x0 rb13 (by decide))
  let rb14 := rb13.writeReg64 .x19 (rb13.readReg64 .x0)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 15 0x1010404#64
    (eval_csel_x27_lo 0x1010400#64 rb14 bs.length (by reg_proj [rb14, rb13, rb12, hx0])
      (by reg_proj [rb14, rb13, rb12]) (by reg_proj [rb14, rb13, hps4]))
  let rb15 := rb14.writeReg64 .x27 (BitVec.ofNat 64 (min bs.length 4))
  -- 0x1010404..0x101040c: nop; adr x0, g_wg; bl mt_wg_init
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 16 0x1010408#64 (eval_nop 0x1010404#64 rb15)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 17 0x101040c#64 (eval_adr_const 0x1010408#64 0x10080ac0#32 false .x0 (gWgAddr - 0x1010408#64) gWgAddr rb15 (by decide))
  let rb17 := rb15.writeReg64 .x0 gWgAddr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 18 mtWgInitPc (eval_bl_const 0x101040c#64 0x97ffff94#32 (mtWgInitPc - 0x101040c#64) mtWgInitPc rb17 (by decide))
  let rb18 := rb17.writeReg64 .x30 0x1010410#64
  mt_apply (rt.wg_init_spec (pc := mtWgInitPc) (wg := gWgAddr)
    (old := 0#32) (rb := rb18) (r := none) rfl (by reg_proj [rb18, rb17]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hWgPt]; · mt_exact hWgPt
  mt_intro hR hEx hWgPt
  rw [show rb18.x30 = 0x1010410#64 by reg_proj [rb18]]
  -- 0x1010410..0x1010418: nop; adr x0, g_mu; bl mt_mutex_init
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 19 0x1010414#64 (eval_nop 0x1010410#64 rb18)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 20 0x1010418#64 (eval_adr_const 0x1010414#64 0x100809a0#32 false .x0 (gMuAddr - 0x1010414#64) gMuAddr rb18 (by decide))
  let rb20 := rb18.writeReg64 .x0 gMuAddr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 21 mtMutexInitPc (eval_bl_const 0x1010418#64 0x97ffff83#32 (mtMutexInitPc - 0x1010418#64) mtMutexInitPc rb20 (by decide))
  let rb21 := rb20.writeReg64 .x30 0x101041c#64
  mt_apply (rt.mutex_init_spec (pc := mtMutexInitPc) (m := gMuAddr)
    (old := 0#32) (rb := rb21) (r := none) rfl (by reg_proj [rb21, rb20]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hMuPt]; · mt_exact hMuPt
  mt_intro hR hEx hMuPt
  rw [show rb21.x30 = 0x101041c#64 by reg_proj [rb21]]
  -- 0x101041c..0x101042c: adrp x26; adrp x25; nop; adr x0, g_par_bytes; mov x1, xzr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 22 0x1010420#64 (eval_adr_const 0x101041c#64 0x9000009a#32 true .x26 0x10000#64 0x1020000#64 rb21 (by decide))
  let rb22 := rb21.writeReg64 .x26 0x1020000#64
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 23 0x1010424#64 (eval_adr_const 0x1010420#64 0x90000099#32 true .x25 0x10000#64 0x1020000#64 rb22 (by decide))
  let rb23 := rb22.writeReg64 .x25 0x1020000#64
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 24 0x1010428#64 (eval_nop 0x1010424#64 rb23)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 25 0x101042c#64 (eval_adr_const 0x1010428#64 0x100808c0#32 false .x0 (gParBytesAddr - 0x1010428#64) gParBytesAddr rb23 (by decide))
  let rb25 := rb23.writeReg64 .x0 gParBytesAddr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 26 0x1010430#64 (eval_mov_reg64 0x101042c#64 0xaa1f03e1#32 .x1 .xzr rb25 (by decide))
  let rb26 := rb25.writeReg64 .x1 (rb25.readReg64 .xzr)
  -- 0x1010430: str xzr, [x26, #0x550] ; 0x1010434: str xzr, [x25, #0x558]
  pc_str64 hCMPre hEr hR hEx hParL cMainPc cMainPreWords 27 0x1010430#64 0x1010434#64 0xf902ab5f#32 .x26 .xzr 0x550#64 rb26 none 0#64
    (fun h => by cases h) (by reg_proj [rb26, rb25, rb23, rb22]; try rfl) (by reg_proj []; try rfl)
  pc_str64 hCMPre hEr hR hEx hParS cMainPc cMainPreWords 28 0x1010434#64 0x1010438#64 0xf902af3f#32 .x25 .xzr 0x558#64 rb26 none 0#64
    (fun h => by cases h) (by reg_proj [rb26, rb25, rb23]; try rfl) (by reg_proj []; try rfl)
  -- 0x1010438: bl mt_atomic_i64_init
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 29 mtAtomicInitPc (eval_bl_const 0x1010438#64 0x97ffff83#32 (mtAtomicInitPc - 0x1010438#64) mtAtomicInitPc rb26 (by decide))
  let rb29 := rb26.writeReg64 .x30 0x101043c#64
  mt_apply (rt.atomic_i64_init_spec (pc := mtAtomicInitPc)
    (a := gParBytesAddr) (old := 0#64) (rb := rb29) (r := none) rfl (by reg_proj [rb29, rb26, rb25]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hParB]; · mt_exact hParB
  mt_intro hR hEx hParB
  rw [show rb29.x30 = 0x101043c#64 by reg_proj [rb29], show rb29.x1 = 0#64 by reg_proj [rb29, rb26]]
  -- 0x101043c: cbz x19, 0x10104ac
  have hx19_29 : rb29.x19 = BitVec.ofNat 64 bs.length := by
    reg_proj [rb29, rb26, rb25, rb23, rb22, rb21, rb20, rb18, rb17, rb15, rb14, rb13, rb12, hx0]
  mt_apply (wpStop_cw_pure (pcNext := if bs.length = 0 then 0x10104ac#64 else 0x1010440#64) cMainPc cMainPreWords 30
    (eval_cbz_x19 rb29 bs.length hx19_29 (by omega)))
  mt_splitl []; · mt_exact hCMPre
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Allocate `ParAtomInv`
  mt_apply (entails_cut (parAtom_alloc rt N_atom ⊤ (a := gParBytesAddr) bs.length rfl))
  mt_splitl [hParB]; · mt_exact hParB
  mt_intro hAA; mt_mod hAA as hAA'; mt_cases hAA' as ⟨%γAtom, ⟨#hAtomInv, hAtomRem⟩⟩
  have hsp_29 : rb29.sp = sp0 - 0x70#64 := by
    reg_proj [rb29, rb26, rb25, rb23, rb22, rb21, rb20, rb18, rb17, rb15, rb14, rb13, rb12, hsp]
  have hx25_29 : rb29.x25 = 0x1020000#64 := by reg_proj [rb29, rb26, rb25, rb23]
  have hx26_29 : rb29.x26 = 0x1020000#64 := by reg_proj [rb29, rb26, rb25, rb23, rb22]
  by_cases hlen0 : bs.length = 0
  · simp only [hlen0, ↓reduceIte]
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hbs_nil
    mt_apply (c_main_empty_branch rt (γAtom := γAtom) (oldS0 := oldS0) (oldS1 := oldS1)
      hsp0_16 hsp_29 hx19_29 hx25_29 hx26_29)
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCMWait
    mt_splitl []; · mt_exact hCMPost
    mt_splitl []; · mt_exact hCC
    mt_splitl []; · mt_exact hAtomInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hData]; · mt_exact hData
    mt_splitl [hParL]; · mt_exact hParL
    mt_splitl [hParS]; · mt_exact hParS
    mt_splitl [hWgPt]; · mt_exact hWgPt
    mt_splitl [hS0]; · mt_exact hS0
    mt_splitl [hS1]; · mt_exact hS1
    mt_exact hK
  · simp only [hlen0, ↓reduceIte]
    mt_apply (c_main_nonempty_branch rt (bs := bs) (γAtom := γAtom)
      (oldS0 := oldS0) (oldS1 := oldS1) (tp := tp) (sas := sas) (sm := sm)
      (by omega) hbs_len hsp0_16
      hsp_29 hx19_29
      (by reg_proj [rb29, rb26, rb25, rb23, rb22, rb21, rb20, rb18, rb17, rb15, rb14, rb13, rb12, hx20])
      hx25_29 hx26_29
      (by reg_proj [rb29, rb26, rb25, rb23, rb22, rb21, rb20, rb18, rb17, rb15]))
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hCMPre
    mt_splitl []; · mt_exact hCMLoop
    mt_splitl []; · mt_exact hCMWait
    mt_splitl []; · mt_exact hCMPost
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hCC
    mt_splitl []; · mt_exact hAtomInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hSingle]; · mt_exact hSingle
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hTp]; · mt_exact hTp
    mt_splitl [hSas]; · mt_exact hSas
    mt_splitl [hSm]; · mt_exact hSm
    mt_splitl [hData]; · mt_exact hData
    mt_splitl [hAtomRem]; · mt_exact hAtomRem
    mt_splitl [hMuPt]; · mt_exact hMuPt
    mt_splitl [hParL]; · mt_exact hParL
    mt_splitl [hParS]; · mt_exact hParS
    mt_splitl [hWgPt]; · mt_exact hWgPt
    mt_splitl [hArgs]; · mt_exact hArgs
    mt_splitl [hStacks]; · mt_exact hStacks
    mt_splitl [hS0]; · mt_exact hS0
    mt_splitl [hS1]; · mt_exact hS1
    mt_exact hK

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] [InConstG Extra AuthNatUR] in
private theorem c_main_prologue_and_read (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {stdinBs : List (BitVec 8)} {sp0 : BitVec 64} {mainStkBytes : List (BitVec 8)}
    {rb : MachineRegs}
    (hsp0_16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0) (hstk_len : mainStkBytes.length = 112) :
    iprop(rt.RuntimeCode ∗
          codeWords cMainPc cMainPreWords ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (sp0 - 0x70#64) (.own 1) mainStkBytes ∗
          ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) ∗
          (∀ (rb1 : MachineRegs) (bs : List (BitVec 8)) (v0 v1 : BitVec 64),
            ⌜bs.length ≤ 65536 ∧ rb1.sp = sp0 - 0x70#64 ∧
              rb1.x0 = BitVec.ofNat 64 bs.length ∧ rb1.x20 = gDataAddr⌝ -∗
            regsOwnAt mainTid rb1 -∗ exclMonAt mainTid none -∗
            ptsToBytes gDataAddr (.own 1) bs -∗
            ptsTo64 (sp0 - 0x70#64) (.own 1) v0 -∗ ptsTo64 ((sp0 - 0x70#64) + 8#64) (.own 1) v1 -∗
            mainSavedStack (sp0 - 0x70#64) rb.x30 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23
              rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 -∗
            wpStop Program.pureMem ParStop mainTid ⊤ 0x10103f4#64)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ cMainPc := by
  mt_start as ⟨#hRT, ⟨#hCMPre, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hIn, ⟨hMStk, ⟨hData, hK⟩⟩⟩⟩⟩⟩⟩⟩
  let sp1 : BitVec 64 := sp0 - 0x70#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub_const hsp0_16 0x70#64 rfl
  mt_apply (entails_cut (split_main_stack112 sp1 mainStkBytes hstk_len))
  mt_splitl [hMStk]; · mt_exact hMStk
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9, ⟨%v10, ⟨%v11, ⟨%v12, ⟨%v13,
    ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, ⟨hS9, ⟨hS10, ⟨hS11, ⟨hS12, hS13⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10103c4: sub sp, sp, #0x70
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 0 0x10103c8#64 (eval_sub_imm64 0x10103c4#64 0xd101c3ff#32 .sp .sp 0x70#12 false 0x70#64 rb (by decide))
  let rb0 := rb.writeReg64 .sp (rb.readReg64 .sp - 0x70#64)
  have hsp_rb0 : rb0.sp = sp1 := by reg_proj [rb0, hsp, sp1]
  -- 0x10103c8: stp x20, x19, [sp, #0x60]
  pc_stp64 hCMPre hEr hR hEx hS12 hS13 cMainPc cMainPreWords 1 0x10103c8#64 0x10103cc#64 0xa9064ff4#32 .sp .x20 .x19 0x60#64 rb0 none v12 v13
    (fun _ => by rw [hsp_rb0]; exact hsp1_16)
    (by reg_proj [hsp_rb0]; try rfl) (bv64_add_const sp1 0x60#64 8#64 0x68#64 rfl)
    (by reg_proj [rb0]; try rfl) (by reg_proj [rb0]; try rfl)
  -- 0x10103cc..0x10103d8: nop; adr x20, g_data; mov x0, x20; mov w1, #0x10000
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 2 0x10103d0#64 (eval_nop 0x10103cc#64 rb0)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 3 0x10103d4#64 (eval_adr_const 0x10103d0#64 0x10080cb4#32 false .x20 (gDataAddr - 0x10103d0#64) gDataAddr rb0 (by decide))
  let rb3 := rb0.writeReg64 .x20 gDataAddr
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 4 0x10103d8#64 (eval_mov_reg64 0x10103d4#64 0xaa1403e0#32 .x0 .x20 rb3 (by decide))
  let rb4 := rb3.writeReg64 .x0 (rb3.readReg64 .x20)
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 5 0x10103dc#64 (eval_movz_w32 0x10103d8#64 0x52a00021#32 .x1 1#16 16 0x10000#64 rb4 (by decide))
  let rb5 := rb4.writeReg64 .x1 0x10000#64
  have hsp_rb5 : rb5.sp = sp1 := by reg_proj [rb5, rb4, rb3, hsp_rb0]
  -- 0x10103dc..0x10103ec: 5 stp saves of x29,x30 .. x22,x21
  pc_stp64 hCMPre hEr hR hEx hS2 hS3 cMainPc cMainPreWords 6 0x10103dc#64 0x10103e0#64 0xa9017bfd#32 .sp .x29 .x30 0x10#64 rb5 none v2 v3
    (fun _ => by rw [hsp_rb5]; exact hsp1_16) (by reg_proj [hsp_rb5]; try rfl) (bv64_add_const sp1 0x10#64 8#64 0x18#64 rfl)
    (by reg_proj [rb5, rb4, rb3, rb0]; try rfl) (by reg_proj [rb5, rb4, rb3, rb0]; try rfl)
  pc_stp64 hCMPre hEr hR hEx hS4 hS5 cMainPc cMainPreWords 7 0x10103e0#64 0x10103e4#64 0xa9026ffc#32 .sp .x28 .x27 0x20#64 rb5 none v4 v5
    (fun _ => by rw [hsp_rb5]; exact hsp1_16) (by reg_proj [hsp_rb5]; try rfl) (bv64_add_const sp1 0x20#64 8#64 0x28#64 rfl)
    (by reg_proj [rb5, rb4, rb3, rb0]; try rfl) (by reg_proj [rb5, rb4, rb3, rb0]; try rfl)
  pc_stp64 hCMPre hEr hR hEx hS6 hS7 cMainPc cMainPreWords 8 0x10103e4#64 0x10103e8#64 0xa90367fa#32 .sp .x26 .x25 0x30#64 rb5 none v6 v7
    (fun _ => by rw [hsp_rb5]; exact hsp1_16) (by reg_proj [hsp_rb5]; try rfl) (bv64_add_const sp1 0x30#64 8#64 0x38#64 rfl)
    (by reg_proj [rb5, rb4, rb3, rb0]; try rfl) (by reg_proj [rb5, rb4, rb3, rb0]; try rfl)
  pc_stp64 hCMPre hEr hR hEx hS8 hS9 cMainPc cMainPreWords 9 0x10103e8#64 0x10103ec#64 0xa9045ff8#32 .sp .x24 .x23 0x40#64 rb5 none v8 v9
    (fun _ => by rw [hsp_rb5]; exact hsp1_16) (by reg_proj [hsp_rb5]; try rfl) (bv64_add_const sp1 0x40#64 8#64 0x48#64 rfl)
    (by reg_proj [rb5, rb4, rb3, rb0]; try rfl) (by reg_proj [rb5, rb4, rb3, rb0]; try rfl)
  pc_stp64 hCMPre hEr hR hEx hS10 hS11 cMainPc cMainPreWords 10 0x10103ec#64 0x10103f0#64 0xa90557f6#32 .sp .x22 .x21 0x50#64 rb5 none v10 v11
    (fun _ => by rw [hsp_rb5]; exact hsp1_16) (by reg_proj [hsp_rb5]; try rfl) (bv64_add_const sp1 0x50#64 8#64 0x58#64 rfl)
    (by reg_proj [rb5, rb4, rb3, rb0]; try rfl) (by reg_proj [rb5, rb4, rb3, rb0]; try rfl)
  -- 0x10103f0: bl mt_read_stdin_limit
  pc_pure hCMPre hEr hR cMainPc cMainPreWords 11 readStdinPc (eval_bl_const 0x10103f0#64 0x97ffff7a#32 (readStdinPc - 0x10103f0#64) readStdinPc rb5 (by decide))
  let rb11 := rb5.writeReg64 .x30 0x10103f4#64
  have hReadSpec := rt.read_stdin_limit_spec (stop := ParStop) (tid := mainTid) (E := ⊤)
    (buf := gDataAddr) (rem := stdinBs) (oldBuf := zeroBytes 65536)
    (rb := rb11) (limit := 65536) (r := none)
    (by reg_proj [rb11, rb5, rb4, rb3])
    (by reg_proj [rb11, rb5])
    (by rw [zeroBytes_length]) (by decide) (by rw [zeroBytes_length]; omega)
  dsimp only at hReadSpec
  mt_apply hReadSpec
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb1 %hread1 hR _ hData hEx
  rw [show rb11.x30 = 0x10103f4#64 by reg_proj [rb11]]
  generalize hbs_def : stdinBs.take 65536 = bs at hread1 ⊢
  have hbs_len : bs.length ≤ 65536 := by rw [← hbs_def, List.length_take]; omega
  rcases hread1 with ⟨hcal1, hx0_1⟩
  have hDataSplit : ptsToBytes (Extra := Extra) gDataAddr (.own 1)
      (bs ++ (zeroBytes 65536).drop bs.length) ⊢ ptsToBytes gDataAddr (.own 1) bs := by
    rw [ptsToBytes_append gDataAddr (.own 1) _ _ (by rw [List.length_drop, zeroBytes_length]; omega)]
    exact sep_elim_left
  mt_apply (entails_cut hDataSplit); mt_splitl [hData]; (focus mt_exact hData); mt_intro hData
  have hProps : bs.length ≤ 65536 ∧ rb1.sp = sp0 - 0x70#64 ∧
      rb1.x0 = BitVec.ofNat 64 bs.length ∧ rb1.x20 = gDataAddr :=
    ⟨hbs_len, by rw [hcal1.sp_eq]; reg_proj [rb11, hsp_rb5, sp1], hx0_1,
     by rw [hcal1.x20_eq]; reg_proj [rb11, rb5, rb4, rb3]⟩
  mt_apply (entails_cut (pure_emp (Extra := Extra) hProps)); mt_splitl []; (focus mt_frame); mt_intro hPropsP
  mt_specialize hK with %rb1 %bs %v0 %v1 hPropsP hR hEx hData hS0 hS1
  mt_apply hK
  unfold mainSavedStack
  mt_splitl [hS2]; · mt_exact hS2
  mt_splitl [hS3]; · mt_exact hS3
  mt_splitl [hS4]; · mt_exact hS4
  mt_splitl [hS5]; · mt_exact hS5
  mt_splitl [hS6]; · mt_exact hS6
  mt_splitl [hS7]; · mt_exact hS7
  mt_splitl [hS8]; · mt_exact hS8
  mt_splitl [hS9]; · mt_exact hS9
  mt_splitl [hS10]; · mt_exact hS10
  mt_splitl [hS11]; · mt_exact hS11
  mt_splitl [hS12]; · mt_exact hS12
  mt_exact hS13

private theorem c_main_spec (rt : MiniThreadRTIface Extra parallelCountAddrs)
    {stdinBs : List (BitVec 8)} {sp0 retPc : BitVec 64} {mainStkBytes : List (BitVec 8)}
    {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64} {rb : MachineRegs}
    (hsp0_16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0) (hx30 : rb.x30 = retPc)
    (hstk_len : mainStkBytes.length = 112) :
    iprop(rt.RuntimeCode ∗
          codeWords countChunkPc countChunkWords ∗
          codeWords workerFnPc workerFnWords ∗
          codeWords cMainPc cMainWords ∗
          erasedTrace ∗ singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (sp0 - 0x70#64) (.own 1) mainStkBytes ∗
          ptsTo64 gParBytesAddr (.own 1) 0#64 ∗
          ptsTo32 gMuAddr (.own 1) 0#32 ∗
          ptsTo64 gParLinesAddr (.own 1) 0#64 ∗
          ptsTo64 gParSumAddr (.own 1) 0#64 ∗
          ptsTo32 gWgAddr (.own 1) 0#32 ∗
          ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) ∗
          ptsToBytes gArgsAddr (.own 1) (zeroBytes 64) ∗
          ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem ParStop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem ParStop mainTid ⊤ cMainPc := by
  subst hx30
  mt_start as ⟨#hRT, ⟨#hCC, ⟨#hCW, ⟨#hCM, ⟨#hEr, ⟨hSingle, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨hMStk,
    ⟨hParB, ⟨hMuPt, ⟨hParL, ⟨hParS, ⟨hWgPt, ⟨hData, ⟨hArgs, ⟨hStacks, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (codeWords_split_cMain (Extra := Extra))); mt_splitl []; (focus mt_exact hCM)
  mt_intro ⟨#hCMPre, ⟨#hCMLoop, ⟨#hCMWait, #hCMPost⟩⟩⟩
  mt_apply (c_main_prologue_and_read rt (stdinBs := stdinBs) hsp0_16 hsp hstk_len)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hCMPre
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hMStk]; · mt_exact hMStk
  mt_splitl [hData]; · mt_exact hData
  mt_intro %rb1 %bs %v0 %v1 %hProps hR hEx hData hS0 hS1 hSaved
  rcases hProps with ⟨hbs_len, hsp_1, hx0_1, hx20_1⟩
  mt_apply (c_main_init_sync rt (oldS0 := v0) (oldS1 := v1) (tp := tp) (sas := sas) (sm := sm)
    hbs_len hsp0_16 hsp_1 hx0_1 hx20_1)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hCMPre
  mt_splitl []; · mt_exact hCMLoop
  mt_splitl []; · mt_exact hCMWait
  mt_splitl []; · mt_exact hCMPost
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact hCC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hParB]; · mt_exact hParB
  mt_splitl [hMuPt]; · mt_exact hMuPt
  mt_splitl [hParL]; · mt_exact hParL
  mt_splitl [hParS]; · mt_exact hParS
  mt_splitl [hWgPt]; · mt_exact hWgPt
  mt_splitl [hArgs]; · mt_exact hArgs
  mt_splitl [hStacks]; · mt_exact hStacks
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_intro %rbE %hspE hR
  mt_apply (c_main_epilogue (retPc := rb.x30) (s19 := rb.x19) (s20 := rb.x20) (s21 := rb.x21)
    (s22 := rb.x22) (s23 := rb.x23) (s24 := rb.x24) (s25 := rb.x25) (s26 := rb.x26)
    (s27 := rb.x27) (s28 := rb.x28) (s29 := rb.x29) hsp0_16 hspE)
  mt_splitl []; · mt_exact hCMPost
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hSaved]; · mt_exact hSaved
  mt_exact hRet

end ParametricProgram

/-! ## 4. Concrete ELF Carving, Runtime Instantiation & Whole-Binary Adequacy -/

private abbrev ParCountExtra : Nat → Iris.GFunctor :=
  consExtra AuthNatUR MtStdExtra

private def parallelCountFastDesc : FastElfCore.FastElfDesc :=
  { entry     := startPc
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3688
          padLen     := 408
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3688
          padLen     := 408
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0x19000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x19000
          nonAnonLen := 0 } ]
    brkStart  := 0x1039000#64 }

private theorem parallelCount_parse_ok :
    ∃ img, ElfImage.parse parallelCountBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := parallelCountBytes) (desc := parallelCountFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable abbrev parallelCountAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0, parallelCountHdrBytes)
  , (0x1d8, parallelCountMtReadStdinLimitSlice)
  , (0x214, parallelCountStartSlice)
  , (0x224, parallelCountMtMutexInitSlice)
  , (0x22c, parallelCountMtMutexLockSlice)
  , (0x23c, parallelCountMtMutexUnlockSlice)
  , (0x244, parallelCountMtAtomicI64InitSlice)
  , (0x24c, parallelCountMtAtomicI64AddSlice)
  , (0x254, parallelCountMtAtomicI64LoadSlice)
  , (0x25c, parallelCountMtWgInitSlice)
  , (0x264, parallelCountMtWgAddSlice)
  , (0x26c, parallelCountMtWgDoneSlice)
  , (0x290, parallelCountMtWgWaitSlice)
  , (0x2bc, parallelCountMtSpawnSlice)
  , (0x304, parallelCountCountChunkSlice)
  , (0x340, parallelCountWorkerFnSlice)
  , (0x3c4, parallelCountCMainSlice) ]

private theorem parallelCount_allSlices_ok :
    FastElfCore.checkSortedSubslices parallelCountBytes parallelCountAllSlices = true := by
  exact_refl_true

private theorem parallelCount_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ parallelCountAllSlices) (hlen : sl.length = len) :
    sl = (parallelCountBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound parallelCount_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem parallelCount_hdr_eq :
    parallelCountHdrBytes = parallelCountBytes.take (64 + 56 * 5) := by
  have hlen : parallelCountHdrBytes.length = 344 :=
    beq_iff_eq.mp (by exact_refl_true : (parallelCountHdrBytes.length == 344) = true)
  simpa using parallelCount_slice_eq (off := 0) (sl := parallelCountHdrBytes) (len := 344) (by simp) hlen

private theorem parallelCount_countChunk_words_eq :
    bytesToWords32 parallelCountCountChunkSlice = countChunkWords := by
  have h : (bytesToWords32 parallelCountCountChunkSlice == countChunkWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem parallelCount_workerFn_words_eq :
    bytesToWords32 parallelCountWorkerFnSlice = workerFnWords := by
  have h : (bytesToWords32 parallelCountWorkerFnSlice == workerFnWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem parallelCount_cMain_words_eq :
    bytesToWords32 parallelCountCMainSlice = cMainWords := by
  have h : (bytesToWords32 parallelCountCMainSlice == cMainWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private abbrev parallelCountCarveIvs : List (BitVec 64 × Nat) :=
  [ (readStdinPc, 60)
  , (startPc, 16)
  , (mtMutexInitPc, 8)
  , (mtMutexLockPc, 16)
  , (mtMutexUnlockPc, 8)
  , (mtAtomicInitPc, 8)
  , (mtAtomicAddPc, 8)
  , (mtAtomicLoadPc, 8)
  , (mtWgInitPc, 8)
  , (mtWgAddPc, 8)
  , (mtWgDonePc, 36)
  , (mtWgWaitPc, 44)
  , (mtSpawnPc, 72)
  , (countChunkPc, 60)
  , (workerFnPc, 132)
  , (cMainPc, 368)
  , (gParBytesAddr, 8)
  , (gMuAddr, 4)
  , (gParLinesAddr, 8)
  , (gParSumAddr, 8)
  , (gWgAddr, 4)
  , (gDataAddr, 65536)
  , (gArgsAddr, 64)
  , (gStacksAddr, 32768) ]

private theorem parallelCount_carveIvs_disjoint :
    rangesDisjointIn parallelCountCarveIvs STACK_BASE_MIN = true := by decide

private theorem parallelCount_carve_initial {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hparse : ElfImage.parse parallelCountBytes = .ok img)
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    iprop(ownMtFrag (Extra := ParCountExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ∗ mtCpuLse) ⊢
      iprop(regsOwnAt mainTid (MachineRegs.ofState s0) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdin inputs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            (miniThreadRTImpl parallelCountAddrs).RuntimeCode ∗
            codeWords countChunkPc countChunkWords ∗
            codeWords workerFnPc workerFnWords ∗
            codeWords cMainPc cMainWords ∗
            ptsTo64 gParBytesAddr (.own 1) 0#64 ∗
            ptsTo32 gMuAddr (.own 1) 0#32 ∗
            ptsTo64 gParLinesAddr (.own 1) 0#64 ∗
            ptsTo64 gParSumAddr (.own 1) 0#64 ∗
            ptsTo32 gWgAddr (.own 1) 0#32 ∗
            ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) ∗
            ptsToBytes gArgsAddr (.own 1) (zeroBytes 64) ∗
            ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
            ptsToBytes (s0.sp - 0x70#64) (.own 1) (zeroBytes 112)) := by
  obtain ⟨_, _, _, _, hstkCap, hreg0, _, _, _, _, _, _⟩ := elfLoadState_state_props hvalid hbrk hload
  have hMainStk := loadState_mainStack_ptsToBytes (Extra := ParCountExtra) hvalid hbrk hload 112 (by omega)
  have hLower := mtMemPool_carve_below (Extra := ParCountExtra) (m := s0.mem)
    (ivs := parallelCountCarveIvs) (bound := STACK_BASE_MIN) (by decide) parallelCount_carveIvs_disjoint
  -- Helper for zero-reloc runtime code atoms -> `mtOptCode`
  have mkMtSlot : ∀ (atom : CodeAtom) (fileOff : Nat) (pc : BitVec 64) (len : Nat)
      (sl : List (BitVec 8)) (ws : List (BitVec 32)),
      (fileOff, sl) ∈ parallelCountAllSlices → sl.length = atom.bytes.length →
      checkPhdrSliceCodeAtom parallelCountHdrBytes fileOff atom parallelCountPl sl = true →
      Nat.max atom.align 4 % 4 = 0 → atom.relocs = [] → atom.bytes = wordsToBytes ws →
      parallelCountPl.atomAddr atom.id = pc → atom.bytes.length = len →
      ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom pc len))) ⊢
        mtOptCode (some pc) ws := by
    intro atom fileOff pc len sl ws hmem hslLen hchk halign4 hrel hbytes ha hl
    have hreal : codeAtomRealizesSlice atom parallelCountPl sl = true := by
      unfold checkPhdrSliceCodeAtom at hchk; simp only [Bool.and_eq_true] at hchk; exact hchk.2
    have hmp := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq (parallelCount_slice_eq hmem hslLen) hchk
    have hslot := mtCodeSlot_of_noReloc_codeAtom (Extra := ParCountExtra) hreal halign4 hrel hbytes
    rw [ha, hl] at hmp; rw [ha] at hslot
    rw [hmp]; exact sep_elim_left.trans hslot
  have hReadStdin := mkMtSlot mt_read_stdin_limitAtom 0x1d8 readStdinPc 60
    parallelCountMtReadStdinLimitSlice MtImplWords.readStdinLimit
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_read_stdin_limit_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hStart : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom startPc 16))) ⊢
      mtStartSlot startPc cMainPc := by
    have hchk := parallelCount_start_slice_ok
    have hreal : codeAtomRealizesSlice startAtom parallelCountPl parallelCountStartSlice = true := by
      unfold checkPhdrSliceCodeAtom at hchk; simp only [Bool.and_eq_true] at hchk; exact hchk.2
    have hmp := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq
      (parallelCount_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))) hchk
    have hslot := mtStartSlot_of_codeAtom (Extra := ParCountExtra) (sym := "c_main")
      hreal (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
    have haStart : parallelCountPl.atomAddr startAtom.id = startPc := by decide
    have haCMainSym : parallelCountPl.symAddr "c_main" = cMainPc := by decide
    have hl : startAtom.bytes.length = 16 := rfl
    rw [haStart, hl] at hmp; rw [haStart, haCMainSym] at hslot
    rw [hmp]; exact sep_elim_left.trans hslot
  have hMuInit := mkMtSlot mt_mutex_initAtom 0x224 mtMutexInitPc 8
    parallelCountMtMutexInitSlice MtImplWords.mutexInit
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_mutex_init_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hMuLock := mkMtSlot mt_mutex_lockAtom 0x22c mtMutexLockPc 16
    parallelCountMtMutexLockSlice MtImplWords.mutexLock
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_mutex_lock_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hMuUnlock := mkMtSlot mt_mutex_unlockAtom 0x23c mtMutexUnlockPc 8
    parallelCountMtMutexUnlockSlice MtImplWords.mutexUnlock
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_mutex_unlock_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hAtInit := mkMtSlot mt_atomic_i64_initAtom 0x244 mtAtomicInitPc 8
    parallelCountMtAtomicI64InitSlice MtImplWords.atomicI64Init
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_atomic_i64_init_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hAtAdd := mkMtSlot mt_atomic_i64_addAtom 0x24c mtAtomicAddPc 8
    parallelCountMtAtomicI64AddSlice MtImplWords.atomicI64Add
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_atomic_i64_add_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hAtLoad := mkMtSlot mt_atomic_i64_loadAtom 0x254 mtAtomicLoadPc 8
    parallelCountMtAtomicI64LoadSlice MtImplWords.atomicI64Load
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_atomic_i64_load_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgInit := mkMtSlot mt_wg_initAtom 0x25c mtWgInitPc 8
    parallelCountMtWgInitSlice MtImplWords.wgInit
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_wg_init_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgAdd := mkMtSlot mt_wg_addAtom 0x264 mtWgAddPc 8
    parallelCountMtWgAddSlice MtImplWords.wgAdd
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_wg_add_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgDone := mkMtSlot mt_wg_doneAtom 0x26c mtWgDonePc 36
    parallelCountMtWgDoneSlice MtImplWords.wgDone
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_wg_done_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgWait := mkMtSlot mt_wg_waitAtom 0x290 mtWgWaitPc 44
    parallelCountMtWgWaitSlice MtImplWords.wgWait
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_wg_wait_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hSpawn := mkMtSlot mt_spawnAtom 0x2bc mtSpawnPc 72
    parallelCountMtSpawnSlice MtImplWords.spawn
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) parallelCount_mt_spawn_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  -- Program-local code atoms
  have hCountChunk : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom countChunkPc 60))) ⊢
      codeWords countChunkPc countChunkWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq (parallelCount_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      parallelCount_count_chunk_slice_ok
    have ha : parallelCountPl.atomAddr count_chunkAtom.id = countChunkPc := by decide
    have hl : count_chunkAtom.bytes.length = 60 := rfl
    rw [ha, hl, parallelCount_countChunk_words_eq] at h; exact h
  have hWorkerFn : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom workerFnPc 132))) ⊢
      codeWords workerFnPc workerFnWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq (parallelCount_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      parallelCount_worker_fn_slice_ok
    have ha : parallelCountPl.atomAddr worker_fnAtom.id = workerFnPc := by decide
    have hl : worker_fnAtom.bytes.length = 132 := rfl
    rw [ha, hl, parallelCount_workerFn_words_eq] at h; exact h
  have hCMain : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom cMainPc 368))) ⊢
      codeWords cMainPc cMainWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq (parallelCount_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      parallelCount_c_main_slice_ok
    have ha : parallelCountPl.atomAddr c_mainAtom.id = cMainPc := by decide
    have hl : c_mainAtom.bytes.length = 368 := rfl
    rw [ha, hl, parallelCount_cMain_words_eq] at h; exact h
  -- BSS globals
  have hGParBytes : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gParBytesAddr 8))) ⊢
      ptsTo64 gParBytesAddr (.own 1) 0#64 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_par_bytes_bss_ok
    have ha : parallelCountPl.atomAddr g_par_bytesAtom.id = gParBytesAddr := by decide
    have hl : g_par_bytesAtom.size = 8 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep8_to_ptsTo64 gParBytesAddr
  have hGMu : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gMuAddr 4))) ⊢
      ptsTo32 gMuAddr (.own 1) 0#32 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_mu_bss_ok
    have ha : parallelCountPl.atomAddr g_muAtom.id = gMuAddr := by decide
    have hl : g_muAtom.size = 4 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep4_to_ptsTo32 gMuAddr
  have hGParLines : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gParLinesAddr 8))) ⊢
      ptsTo64 gParLinesAddr (.own 1) 0#64 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_par_lines_bss_ok
    have ha : parallelCountPl.atomAddr g_par_linesAtom.id = gParLinesAddr := by decide
    have hl : g_par_linesAtom.size = 8 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep8_to_ptsTo64 gParLinesAddr
  have hGParSum : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gParSumAddr 8))) ⊢
      ptsTo64 gParSumAddr (.own 1) 0#64 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_par_sum_bss_ok
    have ha : parallelCountPl.atomAddr g_par_sumAtom.id = gParSumAddr := by decide
    have hl : g_par_sumAtom.size = 8 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep8_to_ptsTo64 gParSumAddr
  have hGWg : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gWgAddr 4))) ⊢
      ptsTo32 gWgAddr (.own 1) 0#32 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_wg_bss_ok
    have ha : parallelCountPl.atomAddr g_wgAtom.id = gWgAddr := by decide
    have hl : g_wgAtom.size = 4 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep4_to_ptsTo32 gWgAddr
  have hGData : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gDataAddr 65536))) ⊢
      ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_data_bss_ok
    have ha : parallelCountPl.atomAddr g_dataAtom.id = gDataAddr := by decide
    have hl : g_dataAtom.size = 65536 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  have hGArgs : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gArgsAddr 64))) ⊢
      ptsToBytes gArgsAddr (.own 1) (zeroBytes 64) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_args_bss_ok
    have ha : parallelCountPl.atomAddr g_argsAtom.id = gArgsAddr := by decide
    have hl : g_argsAtom.size = 64 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  have hGStacks : ownMtFrag (Extra := ParCountExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gStacksAddr 32768))) ⊢
      ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := ParCountExtra) (ePhnum := 5)
      hparse hload parallelCount_hdr_eq parallelCount_g_stacks_bss_ok
    have ha : parallelCountPl.atomAddr g_stacksAtom.id = gStacksAddr := by decide
    have hl : g_stacksAtom.size = 32768 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  mt_start as ⟨hFull, #hLse⟩
  mt_apply (entails_cut (loadState_fullStateFragAtConc_extract_with_stdin (Extra := ParCountExtra) .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; (focus mt_exact hFull)
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN] at *
  mt_cases hPool as ⟨hLo, hHi⟩
  mt_apply (entails_cut hMainStk); mt_splitl [hHi]; (focus mt_exact hHi); mt_intro hMStk
  mt_apply (entails_cut hLower); mt_splitl [hLo]; (focus mt_exact hLo)
  simp only [parallelCountCarveIvs, List.map_cons, List.map_nil, sepBigMt_cons, sepBigMt_nil]
  mt_intro ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, ⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨p13, ⟨p14, ⟨p15,
    ⟨p16, ⟨p17, ⟨p18, ⟨p19, ⟨p20, ⟨p21, ⟨p22, ⟨p23, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hReadStdin); mt_splitl [p0]; (focus mt_exact p0); mt_intro #c0
  mt_apply (entails_cut hStart); mt_splitl [p1]; (focus mt_exact p1); mt_intro #c1
  mt_apply (entails_cut hMuInit); mt_splitl [p2]; (focus mt_exact p2); mt_intro #c2
  mt_apply (entails_cut hMuLock); mt_splitl [p3]; (focus mt_exact p3); mt_intro #c3
  mt_apply (entails_cut hMuUnlock); mt_splitl [p4]; (focus mt_exact p4); mt_intro #c4
  mt_apply (entails_cut hAtInit); mt_splitl [p5]; (focus mt_exact p5); mt_intro #c5
  mt_apply (entails_cut hAtAdd); mt_splitl [p6]; (focus mt_exact p6); mt_intro #c6
  mt_apply (entails_cut hAtLoad); mt_splitl [p7]; (focus mt_exact p7); mt_intro #c7
  mt_apply (entails_cut hWgInit); mt_splitl [p8]; (focus mt_exact p8); mt_intro #c8
  mt_apply (entails_cut hWgAdd); mt_splitl [p9]; (focus mt_exact p9); mt_intro #c9
  mt_apply (entails_cut hWgDone); mt_splitl [p10]; (focus mt_exact p10); mt_intro #c10
  mt_apply (entails_cut hWgWait); mt_splitl [p11]; (focus mt_exact p11); mt_intro #c11
  mt_apply (entails_cut hSpawn); mt_splitl [p12]; (focus mt_exact p12); mt_intro #c12
  mt_apply (entails_cut hCountChunk); mt_splitl [p13]; (focus mt_exact p13); mt_intro #c13
  mt_apply (entails_cut hWorkerFn); mt_splitl [p14]; (focus mt_exact p14); mt_intro #c14
  mt_apply (entails_cut hCMain); mt_splitl [p15]; (focus mt_exact p15); mt_intro #c15
  mt_apply (entails_cut hGParBytes); mt_splitl [p16]; (focus mt_exact p16); mt_intro g0
  mt_apply (entails_cut hGMu); mt_splitl [p17]; (focus mt_exact p17); mt_intro g1
  mt_apply (entails_cut hGParLines); mt_splitl [p18]; (focus mt_exact p18); mt_intro g2
  mt_apply (entails_cut hGParSum); mt_splitl [p19]; (focus mt_exact p19); mt_intro g3
  mt_apply (entails_cut hGWg); mt_splitl [p20]; (focus mt_exact p20); mt_intro g4
  mt_apply (entails_cut hGData); mt_splitl [p21]; (focus mt_exact p21); mt_intro g5
  mt_apply (entails_cut hGArgs); mt_splitl [p22]; (focus mt_exact p22); mt_intro g6
  mt_apply (entails_cut hGStacks); mt_splitl [p23]; (focus mt_exact p23); mt_intro g7
  have hRtCode : iprop(mtCpuLse (Extra := ParCountExtra) ∗
      mtStartSlot (Extra := ParCountExtra) startPc cMainPc ∗
      mtOptCode (some readStdinPc) MtImplWords.readStdinLimit ∗
      mtOptCode (some mtSpawnPc) MtImplWords.spawn ∗
      mtOptCode (some mtMutexInitPc) MtImplWords.mutexInit ∗
      mtOptCode (some mtMutexLockPc) MtImplWords.mutexLock ∗
      mtOptCode (some mtMutexUnlockPc) MtImplWords.mutexUnlock ∗
      mtOptCode (some mtAtomicInitPc) MtImplWords.atomicI64Init ∗
      mtOptCode (some mtAtomicAddPc) MtImplWords.atomicI64Add ∗
      mtOptCode (some mtAtomicLoadPc) MtImplWords.atomicI64Load ∗
      mtOptCode (some mtWgInitPc) MtImplWords.wgInit ∗
      mtOptCode (some mtWgAddPc) MtImplWords.wgAdd ∗
      mtOptCode (some mtWgDonePc) MtImplWords.wgDone ∗
      mtOptCode (some mtWgWaitPc) MtImplWords.wgWait) ⊢
      (miniThreadRTImpl parallelCountAddrs).RuntimeCode := by
    refine Entails.trans ?_ (runtimeCode_of_atoms parallelCountAddrs)
    rw [mtRuntimeCodeFromAtoms_eq]
    simp only [mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
      mtOptChanSendSlot_none, mtOptChanRecvSlot_none, mtOptChanCloseSlot_none,
      mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none]
    mt_start as ⟨#hLse', ⟨#s1, ⟨#s0, ⟨#s12, ⟨#s2, ⟨#s3, ⟨#s4, ⟨#s5, ⟨#s6, ⟨#s7, ⟨#s8, ⟨#s9, ⟨#s10, #s11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hLse'
    mt_frame
    repeat (first | mt_splitl [] | mt_frame)
  mt_apply (entails_cut hRtCode); mt_splitl []; (focus mt_frame); mt_intro #hRT
  rw [hreg0]; mt_frame

/-- End-to-end whole-binary multi-threaded panic-freedom theorem for `parallel_count_c.elf`. -/
public theorem parallelCount_panicFree : CaseStudies.MiniThreadRT.ParallelCountPanicFreeStmt := by
  unfold ParallelCountPanicFreeStmt MtPanicFreeStmt MtPre MtPanicFreePost
  obtain ⟨img, hparse, hentry, hbrk⟩ := parallelCount_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := ParCountExtra) MtCpuPre .gib64 hparse hbrk
    fun cpu inputs s0 hcpu hvalid _hauxv hload => ?_
  rw [hentry]; simp only [and_true]
  suffices hMain :
      iprop(ownMtFrag (Extra := ParCountExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ∗
            mtCpuProfileOwn cpu ∗
            singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
        iprop(|={⊤}=> wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ startPc) by
    refine hMain.trans (Iris.fupd_mono (entails_of_eq
      (congrArg (fun φ => wpStop (Extra := ParCountExtra) Program.pureMem (termStop φ) mainTid ⊤ startPc)
        (by funext _ term _; cases term <;> rfl))))
  obtain ⟨_, _, _, hsp16, _, _, _, _, _, _, _, _⟩ := elfLoadState_state_props hvalid hbrk hload
  have hCarve := parallelCount_carve_initial hparse hvalid hbrk hload
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_apply (entails_cut hCarve); mt_splitl [hFull]
  · mt_splitl [hFull]; (focus mt_exact hFull)
    mt_apply (mtCpuLse_of_profile (Extra := ParCountExtra) hcpu.2); mt_exact hCpu
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs,
    ⟨#hRT, ⟨#hCC, ⟨#hCW, ⟨#hCM,
    ⟨hParB, ⟨hMuPt, ⟨hParL, ⟨hParS, ⟨hWgPt, ⟨hData, ⟨hArgs, ⟨hStacks, hMStk⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_modintro
  let rt := miniThreadRTImpl (Extra := ParCountExtra) parallelCountAddrs
  mt_apply (rt.start_spec_panicFree (rb := MachineRegs.ofState s0))
  mt_frame
  mt_intro hRegs' hExitK
  mt_apply (c_main_spec rt (stdinBs := inputs.stdin) (sp0 := s0.sp) (retPc := startPc + 4#64)
    (mainStkBytes := zeroBytes 112) (tp := 0#64)
    (sas := {}) (sm := 0#64)
    (rb := { MachineRegs.ofState s0 with x30 := startPc + 4#64 })
    hsp16 rfl rfl (zeroBytes_length 112))
  mt_frame
  mt_intro %rbRet hRRet
  mt_specialize hExitK with %rbRet %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hRRet hOut hErr hFs
  mt_exact hExitK

end CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCount
