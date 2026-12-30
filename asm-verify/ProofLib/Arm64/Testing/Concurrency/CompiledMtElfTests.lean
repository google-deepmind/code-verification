/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo.MtDemoAtoms
import ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo.MtDemoPlacement
import ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo.UpperBufSeq
import ProofLib.Arm64.Process.FastElf
import ProofLib.Arm64.Process.ElfInit
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import Iris.BI.DerivedLaws

/-!
# End-to-End `ElfPartialRunsTo` Proof for a Real Compiled Multi-Threaded AArch64 C ELF

Verifies the real freestanding two-thread static AArch64 ELF64 binary
`CompiledMtDemo/mt_demo.elf` (`2,272` bytes, `101` machine instructions across 8 functions,
zero external hooks) end-to-end under `Arm64.Process.ElfPartialRunsTo`:

- **ELF Carving (`ElfBridge`)**: `mt_elf_partial_adequacy_loadState`,
  `loadState_fullStateFragAtConc_extract`, `mtMemPool_split_at_bound`,
  `mtMemPool_carve_below`, `loadState_mainStack_ptsToBytes`, and `workerStack_split_4096`.
- **Zero-Reproof Sequential Lift (`SeqLift`)**: lifts `mtDemo_upper_buf_atom_ok` directly
  via `mtWpU_bl_abiCallOk_ground` without re-proving `upper_buf`, and lifts the two-instruction
  stack prologues and single-byte loads via `reaches_ground_to_wpStop`.
- **Compiled Atomic & Syscall Protocols (`CompiledProtocols` + `Ipm`)**:
  - `spin_lock` (`SWPA`) / `spin_unlock` (`STLR`) via `CompiledSpinLockInv` + `mt_loeb`;
  - `latch_signal` (`STLR` + `FUTEX_WAKE_PRIVATE`) / `latch_wait` (`LDAR` + `FUTEX_WAIT_PRIVATE`)
    via `CompiledLatchInv` + `mt_loeb`;
  - `_start` (`SYS_clone(0x50f00)`) via `wpStop_clone_first_sysvsem`, `child_main` (`SYS_exit(0)`),
    and `parent_main` (`SYS_exit_group(159)`, or `SYS_exit_group(1)` on `SYS_clone` failure).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs MachineFrag UserVaMapped SigStateInvCore
  fragSigAltStack fragSigMask fragSigPending fragStdout fragStderr fragFsEntries)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo
open Iris Iris.BI

namespace ProofLib.Arm64.Testing.Concurrency

/-! ## 1. Public Whole-Binary Specification Surface -/

/-- Exact SHA-256-pinned bytes of the compiled two-thread AArch64 static ELF `mt_demo.elf`. -/
public def mtDemoElfBytes : List (BitVec 8) :=
  file_bytes% "CompiledMtDemo/mt_demo.elf" sha256 "c81cba280a2866c8e67723934891905346be43d42f68445322f5dc646aff0fda"

/-- Whole-binary postcondition: normal termination with empty stdio and exit code
    `'H' + 'W' = 72 + 87 = 159` on successful thread creation (or `1` if `SYS_clone` returns
    `-EAGAIN`/`-ENOMEM`). -/
public def mtDemoOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
  (out.exitCode = 159#64 ∨ out.exitCode = 1#64)

/-! ## 2. Concrete Linked Addresses, Machine Words, and ELF Witnesses -/

private abbrev upperBufPc       : BitVec 64 := 0x1010158#64
private abbrev spinLockPc       : BitVec 64 := 0x1010184#64
private abbrev spinUnlockPc     : BitVec 64 := 0x1010194#64
private abbrev latchSignalPc    : BitVec 64 := 0x101019c#64
private abbrev latchWaitPc      : BitVec 64 := 0x10101b8#64
private abbrev childMainPc      : BitVec 64 := 0x10101e8#64
private abbrev parentMainPc     : BitVec 64 := 0x1010248#64
private abbrev startPc          : BitVec 64 := 0x10102a8#64

private abbrev gBufParentAddr   : BitVec 64 := 0x10202ec#64
private abbrev gBufChildAddr    : BitVec 64 := 0x10202f4#64
private abbrev gLockAddr        : BitVec 64 := 0x1020300#64
private abbrev gDoneAddr        : BitVec 64 := 0x1020304#64
private abbrev gTotalAddr       : BitVec 64 := 0x1020308#64
private abbrev gWorkerStackAddr : BitVec 64 := 0x1020310#64
private abbrev gWorkerStackTop  : BitVec 64 := 0x1021310#64

private abbrev spinLockWords : List (BitVec 32) :=
  [ 0x52800028#32, 0xb8a88009#32, 0x35ffffe9#32, 0xd65f03c0#32 ]

private abbrev spinUnlockWords : List (BitVec 32) :=
  [ 0x889ffc1f#32, 0xd65f03c0#32 ]

private abbrev latchSignalWords : List (BitVec 32) :=
  [ 0x52800028#32, 0x52801021#32, 0x52800022#32, 0x889ffc08#32,
    0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

private abbrev latchWaitWords : List (BitVec 32) :=
  [ 0x88dffc08#32, 0x35000148#32, 0xaa0003e9#32, 0xaa1f03e2#32,
    0xaa1f03e3#32, 0xaa0903e0#32, 0x52801001#32, 0x52800c48#32,
    0xd4000001#32, 0x88dffd28#32, 0x34ffff68#32, 0xd65f03c0#32 ]

private abbrev childMainWords : List (BitVec 32) :=
  [ 0xf81e0ffe#32, 0xa9014ff4#32, 0xd503201f#32, 0x10080813#32,
    0xaa1303e0#32, 0x52800101#32, 0x97ffffd6#32, 0xd503201f#32,
    0x100807d4#32, 0xaa1403e0#32, 0x97ffffdd#32, 0x90000088#32,
    0x39400269#32, 0xaa1403e0#32, 0xf941850a#32, 0x8b090149#32,
    0xf9018509#32, 0x97ffffda#32, 0xd503201f#32, 0x10080680#32,
    0x97ffffd9#32, 0xaa1f03e0#32, 0x52800ba8#32, 0xd4000001#32 ]

private abbrev parentMainWords : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xa9014ff4#32, 0xd503201f#32, 0x100804d3#32,
    0xaa1303e0#32, 0x52800101#32, 0x97ffffbe#32, 0xd503201f#32,
    0x100804d4#32, 0xaa1403e0#32, 0x97ffffc5#32, 0x90000095#32,
    0x39400268#32, 0xaa1403e0#32, 0xf94186a9#32, 0x8b080128#32,
    0xf90186a8#32, 0x97ffffc2#32, 0xd503201f#32, 0x10080380#32,
    0x97ffffc8#32, 0xf94186a0#32, 0x52800bc8#32, 0xd4000001#32 ]

private abbrev startWords : List (BitVec 32) :=
  [ 0xd281e000#32, 0xf2a000a0#32, 0xd503201f#32, 0x100802e1#32,
    0x91400421#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
    0xd2801b88#32, 0xd4000001#32, 0xb5000040#32, 0x17ffffc5#32,
    0xb7f80040#32, 0x17ffffdb#32, 0xd2800020#32, 0xd2800bc8#32,
    0xd4000001#32 ]

private abbrev initParentBufBytes : List (BitVec 8) :=
  [104#8, 101#8, 108#8, 108#8, 111#8, 33#8, 49#8, 50#8]

private abbrev initChildBufBytes : List (BitVec 8) :=
  [119#8, 111#8, 114#8, 108#8, 100#8, 63#8, 51#8, 52#8]

private abbrev upperParentBufBytes : List (BitVec 8) :=
  [72#8, 69#8, 76#8, 76#8, 79#8, 33#8, 49#8, 50#8]

private abbrev upperChildBufBytes : List (BitVec 8) :=
  [87#8, 79#8, 82#8, 76#8, 68#8, 63#8, 51#8, 52#8]

private theorem map_asciiUpperByte_parent :
    initParentBufBytes.map asciiUpperByte = upperParentBufBytes := by decide

private theorem map_asciiUpperByte_child :
    initChildBufBytes.map asciiUpperByte = upperChildBufBytes := by decide

private theorem mtDemo_parse_ok :
    ∃ img, ElfImage.parse mtDemoElfBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    AtomSep.Process.checkElfHeaderAndParse_sound (elfBytes := mtDemoElfBytes)
      (entry := startPc) (phdrVaddr := 0x1000040#64) (phnum := 5) (maxBrk := STACK_BASE_MIN)
      (by exact_refl_true)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable abbrev mtDemoAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0, mtDemoHdrBytes)
  , (0x158, mtDemoUpperBufSlice)
  , (0x184, mtDemoSpinLockSlice)
  , (0x194, mtDemoSpinUnlockSlice)
  , (0x19c, mtDemoLatchSignalSlice)
  , (0x1b8, mtDemoLatchWaitSlice)
  , (0x1e8, mtDemoChildMainSlice)
  , (0x248, mtDemoParentMainSlice)
  , (0x2a8, mtDemoStartSlice)
  , (0x2ec, mtDemoGBufParentSlice)
  , (0x2f4, mtDemoGBufChildSlice) ]

private theorem mtDemo_allSlices_ok :
    FastElfCore.checkSortedSubslices mtDemoElfBytes mtDemoAllSlices = true := by
  exact_refl_true

private theorem mtDemo_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ mtDemoAllSlices) (hlen : sl.length = len) :
    sl = (mtDemoElfBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound mtDemo_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem mtDemo_hdr_eq :
    mtDemoHdrBytes = mtDemoElfBytes.take (64 + 56 * 5) := by
  simpa using mtDemo_slice_eq (off := 0) (sl := mtDemoHdrBytes) (len := 344) (by simp) (by decide)

private theorem mtDemo_upper_buf_slice_eq :
    mtDemoUpperBufSlice = (mtDemoElfBytes.drop 0x158).take upper_bufAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_spin_lock_slice_eq :
    mtDemoSpinLockSlice = (mtDemoElfBytes.drop 0x184).take spin_lockAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_spin_unlock_slice_eq :
    mtDemoSpinUnlockSlice = (mtDemoElfBytes.drop 0x194).take spin_unlockAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_latch_signal_slice_eq :
    mtDemoLatchSignalSlice = (mtDemoElfBytes.drop 0x19c).take latch_signalAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_latch_wait_slice_eq :
    mtDemoLatchWaitSlice = (mtDemoElfBytes.drop 0x1b8).take latch_waitAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_child_main_slice_eq :
    mtDemoChildMainSlice = (mtDemoElfBytes.drop 0x1e8).take child_mainAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_parent_main_slice_eq :
    mtDemoParentMainSlice = (mtDemoElfBytes.drop 0x248).take parent_mainAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_start_slice_eq :
    mtDemoStartSlice = (mtDemoElfBytes.drop 0x2a8).take startAtom.bytes.length :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_g_buf_parent_slice_eq :
    mtDemoGBufParentSlice = (mtDemoElfBytes.drop 0x2ec).take g_buf_parentAtom.size :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_g_buf_child_slice_eq :
    mtDemoGBufChildSlice = (mtDemoElfBytes.drop 0x2f4).take g_buf_childAtom.size :=
  mtDemo_slice_eq (by simp) (by decide)

private theorem mtDemo_spin_lock_words_eq :
    bytesToWords32 mtDemoSpinLockSlice = spinLockWords := by decide

private theorem mtDemo_spin_unlock_words_eq :
    bytesToWords32 mtDemoSpinUnlockSlice = spinUnlockWords := by decide

private theorem mtDemo_latch_signal_words_eq :
    bytesToWords32 mtDemoLatchSignalSlice = latchSignalWords := by decide

private theorem mtDemo_latch_wait_words_eq :
    bytesToWords32 mtDemoLatchWaitSlice = latchWaitWords := by decide

private theorem mtDemo_child_main_words_eq :
    bytesToWords32 mtDemoChildMainSlice = childMainWords := by decide

private theorem mtDemo_parent_main_words_eq :
    bytesToWords32 mtDemoParentMainSlice = parentMainWords := by decide

private theorem mtDemo_start_words_eq :
    bytesToWords32 mtDemoStartSlice = startWords := by decide

private theorem mtDemo_g_buf_parent_bytes_eq :
    mtDemoGBufParentSlice = initParentBufBytes := by decide

private theorem mtDemo_g_buf_child_bytes_eq :
    mtDemoGBufChildSlice = initChildBufBytes := by decide

private theorem mtDemo_upper_buf_realizes :
    AtomSep.ObjLink.codeAtomRealizesSlice upper_bufAtom mtDemoPl mtDemoUpperBufSlice = true := by
  have h := mtDemo_upper_buf_slice_ok
  unfold AtomSep.ObjLink.checkPhdrSliceCodeAtom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem mtDemo_upper_buf_pure :
    codeAtomIsPureSeq upper_bufAtom = true := by decide

/-! ## 3. Ghost Cameras & Concurrency Protocol Invariants -/

private abbrev DemoExtra : Nat → Iris.GFunctor
  | 0 => ⟨Iris.constOF (OneShotUR Unit)⟩
  | 1 => ⟨Iris.constOF ExclTokUR⟩
  | 2 => ⟨Iris.constOF (GhostVarUR Nat)⟩
  | 3 => ⟨Iris.constOF (OneShotUR (BitVec 64))⟩
  | _ => ⟨Iris.constOF Unit⟩

local instance : InConstG DemoExtra (OneShotUR Unit) := ⟨0, rfl⟩
local instance : InConstG DemoExtra ExclTokUR := ⟨1, rfl⟩
local instance : InConstG DemoExtra (GhostVarUR Nat) := ⟨2, rfl⟩
local instance : InConstG DemoExtra (OneShotUR (BitVec 64)) := ⟨3, rfl⟩

/-- Lock-protected invariant over `g_total` (`0x1020308`):
    tracks parent (`γp ∈ {0, 72}`) and child (`γc ∈ {0, 87}`) contributions plus a one-shot
    ordering witness `γfirst` (`0#64` = parent went first, `1#64` = child went first).
    Whichever thread enters the critical section SECOND takes exclusive ownership of
    `ptsTo64 gTotalAddr (.own 1) 159#64` out of the lock invariant so `parent_main` can
    read `g_total` race-freely after `latch_wait` without re-acquiring `g_lock`. -/
private def totalLockBody (γp γc γfirst : GName) : MtIPropFor DemoExtra :=
  iprop(∃ (np nc : Nat),
    ⌜(np = 0 ∨ np = 72) ∧ (nc = 0 ∨ nc = 87)⌝ ∗
    ghostHalf γp np ∗ ghostHalf γc nc ∗
    (if np = 0 ∧ nc = 0 then
       ptsTo64 gTotalAddr (.own 1) 0#64 ∗ pending (α := BitVec 64) γfirst
     else if np = 72 ∧ nc = 0 then
       ptsTo64 gTotalAddr (.own 1) 72#64 ∗ shot γfirst 0#64
     else if np = 0 ∧ nc = 87 then
       ptsTo64 gTotalAddr (.own 1) 87#64 ∗ shot γfirst 1#64
     else
       emp))

/-- Latch payload delivered from `child_main` to `parent_main`: either child finished second
    and hands over `ptsTo64 gTotalAddr (.own 1) 159#64` directly, or child finished first
    (`shot γfirst 1#64`), which guarantees parent finished second and already owns `g_total`. -/
private def latchPayload (γfirst : GName) : MtIPropFor DemoExtra :=
  iprop(ptsTo64 (Extra := DemoExtra) gTotalAddr (.own 1) 159#64 ∨ shot γfirst 1#64)

private abbrev mtDemoExitPhi : MtState → TermOutcome → List Arm64.Effect → Prop :=
  fun _ term _ => match term with
    | .exited out => mtDemoOutcomePost out
    | .oom _ => False

/-- Forward-chaining cut for any Iris entailment `h : A ⊢ B` inside `MT-IPM`. -/
private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

/-- Non-destructive pure observation: extract `φ` from `A ⊢ ⌜φ⌝` while retaining `A`. -/
private theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  wand_elim ((and_intro h .rfl).trans (imp_elim (pure_elim' fun hφ =>
    imp_intro (and_elim_r.trans (wand_intro ((sep_mono .rfl (forall_elim hφ)).trans
      (sep_comm.mp.trans (wand_elim .rfl))))))))

/-- Normalize unreduced `pc'` and `rb'` terms left by `mt_step` / `mt_steps` without unfolding
    `codeWords`. -/
local macro "mt_norm" : tactic =>
  `(tactic| simp [-codeWords_cons, -codeWords_nil,
    upperBufPc, spinLockPc, spinUnlockPc, latchSignalPc, latchWaitPc,
    childMainPc, parentMainPc, startPc, gBufParentAddr, gBufChildAddr,
    gLockAddr, gDoneAddr, gTotalAddr, gWorkerStackAddr, gWorkerStackTop,
    elfInitMachineRegs,
    AtomSep.applyOptPState, AtomSep.evalLogicalPure, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.evalAddSubShiftPure, AtomSep.evalMoveWidePure,
    MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
    shiftVal, shift64, RegWidth.ofBool, LogicalOp.ofBits, AddSubOp.ofBits, ShiftType.ofBits,
    Reg.fromZRBits, Reg.fromSPBits, Reg.lr, BitVec.zero_or])

/-! ## 4. Reusable Single-Step, Sequential-Lift, and Symbolic-Branch Helpers -/

private theorem writeReg_w32_x8 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w32_x9 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x9 (v.zeroExtend 64) = { rb with x9 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

/-- IPM wrapper for 64-bit unsigned-offset `LDR Xt, [Xn, #off]`. -/
private theorem wpStop_ldr64_off {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_ldr64 (Extra := Extra) (dq := dq) (v := v) halign hdec hrn hea)
    (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

/-- IPM wrapper for 64-bit unsigned-offset `STR Xt, [Xn, #off]`. -/
private theorem wpStop_str64_off {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_str64 (Extra := Extra) (old := old) (r := r) halign hdec hrn hea)
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, hPt⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hPt; mt_exact hK

/-- Symbolic non-zero `CBNZ W9, #-4` (`0x35ffffe9#32`) for `spin_lock`. -/
private theorem wpStop_cbnz_w9_m4 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnz : rb.x9.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) pc 0x35ffffe9#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ wpStop prog stop tid E (pc - 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : evalPureWord? pc 0x35ffffe9#32 rb = some (pc - 4#64, rb) := by
    have hneq : ((rb.x9.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    have hpc : pc + 0xfffffffffffffffc#64 = pc - 4#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x35ffffe9#32 = some (.cbz .W32 true .x9 0xfffffffffffffffc#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x9) == 0#64) != true) = true then
      pc + 0xfffffffffffffffc#64 else pc + 4#64, rb) = some (pc - 4#64, rb)
    simp only [hneq, hpc]; rfl
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ wpStop prog stop tid E (pc - 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩; mt_specialize hK with hLc hR; mt_exact hK

/-- Symbolic non-zero `CBNZ W8, #+0x28` (`0x35000148#32`) for `latch_wait` fast path. -/
private theorem wpStop_cbnz_w8_p28 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnz : rb.x8.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) pc 0x35000148#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E (pc + 0x28#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : evalPureWord? pc 0x35000148#32 rb = some (pc + 0x28#64, rb) := by
    have hneq : ((rb.x8.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x35000148#32 = some (.cbz .W32 true .x8 0x28#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) == 0#64) != true) = true then
      pc + 0x28#64 else pc + 4#64, rb) = some (pc + 0x28#64, rb)
    simp only [hneq]; rfl
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop(regsOwnAt tid rb -∗ wpStop prog stop tid E (pc + 0x28#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK

/-- Symbolic non-zero `CBZ W8, #-0x14` (`0x34ffff68#32`) fallthrough for `latch_wait` slow path. -/
private theorem wpStop_cbz_w8_m14_nz {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnz : rb.x8.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) pc 0x34ffff68#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : evalPureWord? pc 0x34ffff68#32 rb = some (pc + 4#64, rb) := by
    have hneq : ((rb.x8.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x34ffff68#32 = some (.cbz .W32 false .x8 0xffffffffffffffec#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) == 0#64) = true then
      pc + 0xffffffffffffffec#64 else pc + 4#64, rb) = some (pc + 4#64, rb)
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop(regsOwnAt tid rb -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK

/-! ## 4b. Zero-Reproof `SeqLift` Bridges (`upper_buf`, Stack Prologues, & `LDRB`) -/

private theorem mtCodeBytes_of_two_codeWords {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (w0 w1 : BitVec 32) :
    iprop(codeWord (Extra := Extra) pc w0 ∗ codeWord (pc + 4#64) w1) ⊢
      mtCodeBytes pc (wordsToBytes [w0, w1]) := by
  have h1 : wordsToBytes [w0, w1] = leBytes32 w0 ++ leBytes32 w1 := by simp [wordsToBytes]
  rw [h1, show mtCodeBytes (Extra := Extra) pc (leBytes32 w0 ++ leBytes32 w1) =
      ownMtFrag (atTid mainTid (AtomSep.fragCodeAt pc (leBytes32 w0 ++ leBytes32 w1))) from rfl,
    AtomSep.fragCodeAt_append (by simp), leBytes32_length, atTid_op, ownMtFrag_op,
    ← codeWord_eq, ← codeWord_eq]

private def mkFixedPl (pc : BitVec 64) : AtomSep.ObjLink.LinkPlacement :=
  { atomAddr := fun _ => pc, symAddr := fun _ => 0#64, gotSlot := fun _ => 0#64 }

private def childProlAtom : AtomSep.ObjLink.CodeAtom :=
  { id := ⟨"child_prol", 0⟩, bytes := wordsToBytes [0xf81e0ffe#32, 0xa9014ff4#32], align := 4, relocs := [] }

private def parentProlAtom : AtomSep.ObjLink.CodeAtom :=
  { id := ⟨"parent_prol", 0⟩, bytes := wordsToBytes [0xa9be57fe#32, 0xa9014ff4#32], align := 4, relocs := [] }

private def childLdrbAtom : AtomSep.ObjLink.CodeAtom :=
  { id := ⟨"child_ldrb", 0⟩, bytes := leBytes32 0x39400269#32, align := 4, relocs := [] }

private def parentLdrbAtom : AtomSep.ObjLink.CodeAtom :=
  { id := ⟨"parent_ldrb", 0⟩, bytes := leBytes32 0x39400268#32, align := 4, relocs := [] }

/-- Lift the compiled `upper_buf` sequential proof (`mtDemo_upper_buf_atom_ok`, `stackNeed = 0`)
    directly into `wpStop` across any `BL upper_buf` call site via `mtWpU_bl_abiCallOk_ground`
    with ZERO reproof of `upper_buf`! -/
private theorem wpStop_bl_upper_buf {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc bufAddr : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    {bs : List (BitVec 8)} {F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode blWord = some (.bl (upperBufPc - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = bufAddr) (hx1 : rb.x1 = BitVec.ofNat 64 bs.length)
    (hbufBound : bufAddr.toNat + bs.length ≤ 2 ^ 64) :
    iprop(codeWord (Extra := Extra) pc blWord ∗
          mtCodeBytes upperBufPc mtDemoUpperBufSlice ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes bufAddr (.own 1) bs ∗ F ∗
          (∀ rb1 : MachineRegs, ∀ (_ : rb1.x19 = rb.x19 ∧ rb1.sp = rb.sp),
            regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
            ptsToBytes bufAddr (.own 1) (bs.map asciiUpperByte) -∗ F -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hlen : bs.length ≤ 2 ^ 64 := by omega
  have hEntry : mtDemoPl.atomAddr upper_bufAtom.id = upperBufPc := by decide
  let rw : MtRwFrame Extra := MtRwFrame.ptsToBytes bufAddr bs hlen
  let ro : MtRoFrame :=
    MtRoFrame.codeAtom upper_bufAtom mtDemoPl mtDemoUpperBufSlice mtDemo_upper_buf_realizes mtDemo_upper_buf_pure
  let K : MtIPropFor Extra :=
    iprop(F ∗ (∀ rb1 : MachineRegs, ∀ (_ : rb1.x19 = rb.x19 ∧ rb1.sp = rb.sp),
      regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
      ptsToBytes bufAddr (.own 1) (bs.map asciiUpperByte) -∗ F -∗
      wpStop Program.pureMem stop tid E (pc + 4#64)))
  haveI : AtomSep.SepNoStop ((mtDemoUpperBufSpec bs).pre { rb with x30 := pc + 4#64 }) := by
    dsimp only [mtDemoUpperBufSpec]; infer_instance
  haveI : ∀ rb', AtomSep.SepNoStop ((mtDemoUpperBufSpec bs).post { rb with x30 := pc + 4#64 } rb') :=
    fun _ => by dsimp only [mtDemoUpperBufSpec]; infer_instance
  have hok : AtomSep.AbiCallOk (fun _ => False) upperBufPc
      (AtomSep.ObjLink.CodeAtomLoaded upper_bufAtom mtDemoPl) (mtDemoUpperBufSpec bs) .sysv := by
    rw [← hEntry]
    exact mtDemo_upper_buf_atom_ok (fun _ => False) mtDemoPl bs
  have hcall := mtWpU_bl_abiCallOk_ground (Extra := Extra) (m := .div) (stop := stop)
    (tid := tid) (E := E) (pc := pc) (entryPc := upperBufPc) (blWord := blWord)
    (rb := rb) (cap := 0) (rw := rw) (ro := ro) (F := K)
    (ctx := AtomSep.ObjLink.CodeAtomLoaded upper_bufAtom mtDemoPl)
    (spec := mtDemoUpperBufSpec bs) (flavor := .sysv) (r0 := none)
    halign hdec hsp (Nat.le_refl 0) (Nat.zero_le _)
    (fun mem hmin => MtRoFrame.memPool_codeAtom mtDemo_upper_buf_realizes mtDemo_upper_buf_pure hmin)
    (fun mem hmr _ => by
      dsimp only [mtDemoUpperBufSpec]
      have hrb_x0 : ({ rb with x30 := pc + 4#64 } : MachineRegs).x0 = bufAddr := hx0
      have hrb_x1 : ({ rb with x30 := pc + 4#64 } : MachineRegs).x1 = BitVec.ofNat 64 bs.length := hx1
      rw [hrb_x0, hrb_x1]
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
        (AtomSep.affine_elim _)) ?_
      rw [AtomSep.sepConj_emp]
      exact AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left ⟨rfl, hbufBound⟩ AtomSep.Entails.rfl))
    hok
    (fun sf h_post _ hcs _ hholds => by
      have hrb_x0 : ({ rb with x30 := pc + 4#64 } : MachineRegs).x0 = bufAddr := hx0
      dsimp only [mtDemoUpperBufSpec] at hholds
      rw [hrb_x0] at hholds
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.ptsTo bufAddr .full (bs.map asciiUpperByte) ∗ AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [List.length_map] at hread
      have hcs19 : (MachineRegs.ofState sf).x19 = rb.x19 := hcs.x19_eq
      have hcssp : (MachineRegs.ofState sf).sp = rb.sp := hcs.sp_eq
      simp only [wpModeStop_div, rw, MtRwFrame.postProp_ptsToBytes, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨⟨hF, hK⟩, ⟨_, ⟨hR, ⟨_, ⟨hBuf, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩⟩⟩
      mt_specialize hK with %(MachineRegs.ofState sf) %(⟨hcs19, hcssp⟩) hR hEx hBuf hF
      mt_exact hK)
  rw [wpModeStop_div] at hcall
  refine Entails.trans ?_ hcall
  simp only [rw, ro, K, MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom, hEntry,
    mtPtsToUninit_zero]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_start as ⟨#hCW, ⟨#hUp, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩
  mt_frame

/-- Lift `child_main` 2-instruction stack prologue (`str x30, [sp,#-0x20]!; stp x20, x19, [sp,#0x10]`)
    via `SeqLift.reaches_ground_to_wpStop` + `sym_steps`. -/
private theorem wpStop_child_prologue
    {tid : Tid} {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor DemoExtra}
    (hsp16 : rb.sp.toNat % 16 = 0) (_hsp32 : 32 ≤ rb.sp.toNat) :
    iprop(codeWords childMainPc childMainWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) (List.replicate 32 0#8) ∗ F ∗
          (regsOwnAt tid { rb with sp := rb.sp - 32#64 } -∗ exclMonAt tid none -∗ F -∗
            wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ (childMainPc + 8#64))) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ childMainPc := by
  let pl := mkFixedPl childMainPc
  have hreal : AtomSep.ObjLink.codeAtomRealizesSlice childProlAtom pl childProlAtom.bytes = true := by decide
  have hpure : codeAtomIsPureSeq childProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom childProlAtom pl childProlAtom.bytes hreal hpure
  let rw : MtRwFrame DemoExtra := MtRwFrame.ptsToBytes (rb.sp - 32#64) (List.replicate 32 0#8) (by decide)
  let K : MtIPropFor DemoExtra :=
    iprop(F ∗ (regsOwnAt tid { rb with sp := rb.sp - 32#64 } -∗ exclMonAt tid none -∗ F -∗
      wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ (childMainPc + 8#64)))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr childProlAtom.id)
      (AtomSep.ObjLink.CodeAtomLoaded childProlAtom pl ∗ AtomSep.regsOwn rb ∗
        AtomSep.ptsTo (rb.sp - 32#64) .full (List.replicate 32 0#8))
      (fun pc' => ∃ₛ rb', ⌜pc' = childMainPc + 8#64 ∧ rb' = { rb with sp := rb.sp - 32#64 }⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.emp) := by
    have hsp_sub16 : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsp_add16 : (rb.sp - 32#64) + 16#64 = rb.sp - 16#64 := by bv_omega
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with sp := rb.sp - 32#64 })
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _))
  have hlift := reaches_ground_to_wpStop (Extra := DemoExtra)
    (stop := termStop mtDemoExitPhi) (tid := tid) (E := ⊤)
    (entryPc := childMainPc) (rb := rb) (rw := rw) (ro := ro) (F := K)
    (ctx := AtomSep.ObjLink.CodeAtomLoaded childProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 32#64) .full (List.replicate 32 0#8))
    (P_reg := fun pc' rb' => pc' = childMainPc + 8#64 ∧ rb' = { rb with sp := rb.sp - 32#64 })
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']; dsimp only [K]
      mt_start as ⟨⟨hF, hK⟩, ⟨hR, ⟨_, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hF; mt_exact hK)
  mt_start as ⟨#hCM, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hF, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rw, ro, K, pl, mkFixedPl, childProlAtom, MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]; rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_two_codeWords childMainPc 0xf81e0ffe#32 0xa9014ff4#32)
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 0 rfl (by decide)); mt_exact hCM
  · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 1 rfl (by decide)); mt_exact hCM

/-- Lift `parent_main` 2-instruction stack prologue (`stp x30, x21, [sp,#-0x20]!; stp x20, x19, [sp,#0x10]`)
    via `SeqLift.reaches_ground_to_wpStop` + `sym_steps`. -/
private theorem wpStop_parent_prologue
    {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor DemoExtra}
    (hsp16 : rb.sp.toNat % 16 = 0) (_hsp32 : 32 ≤ rb.sp.toNat) :
    iprop(codeWords parentMainPc parentMainWords ∗ erasedTrace ∗ regsOwnAt mainTid rb ∗
          exclMonAt mainTid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) (List.replicate 32 0#8) ∗ F ∗
          (regsOwnAt mainTid { rb with sp := rb.sp - 32#64 } -∗ exclMonAt mainTid none -∗ F -∗
            wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (parentMainPc + 8#64))) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ parentMainPc := by
  let pl := mkFixedPl parentMainPc
  have hreal : AtomSep.ObjLink.codeAtomRealizesSlice parentProlAtom pl parentProlAtom.bytes = true := by decide
  have hpure : codeAtomIsPureSeq parentProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom parentProlAtom pl parentProlAtom.bytes hreal hpure
  let rw : MtRwFrame DemoExtra := MtRwFrame.ptsToBytes (rb.sp - 32#64) (List.replicate 32 0#8) (by decide)
  let K : MtIPropFor DemoExtra :=
    iprop(F ∗ (regsOwnAt mainTid { rb with sp := rb.sp - 32#64 } -∗ exclMonAt mainTid none -∗ F -∗
      wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (parentMainPc + 8#64)))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr parentProlAtom.id)
      (AtomSep.ObjLink.CodeAtomLoaded parentProlAtom pl ∗ AtomSep.regsOwn rb ∗
        AtomSep.ptsTo (rb.sp - 32#64) .full (List.replicate 32 0#8))
      (fun pc' => ∃ₛ rb', ⌜pc' = parentMainPc + 8#64 ∧ rb' = { rb with sp := rb.sp - 32#64 }⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.emp) := by
    have hsp_sub16 : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsp_add16 : (rb.sp - 32#64) + 16#64 = rb.sp - 16#64 := by bv_omega
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with sp := rb.sp - 32#64 })
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _))
  have hlift := reaches_ground_to_wpStop (Extra := DemoExtra)
    (stop := termStop mtDemoExitPhi) (tid := mainTid) (E := ⊤)
    (entryPc := parentMainPc) (rb := rb) (rw := rw) (ro := ro) (F := K)
    (ctx := AtomSep.ObjLink.CodeAtomLoaded parentProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 32#64) .full (List.replicate 32 0#8))
    (P_reg := fun pc' rb' => pc' = parentMainPc + 8#64 ∧ rb' = { rb with sp := rb.sp - 32#64 })
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']; dsimp only [K]
      mt_start as ⟨⟨hF, hK⟩, ⟨hR, ⟨_, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hF; mt_exact hK)
  mt_start as ⟨#hPM, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hF, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rw, ro, K, pl, mkFixedPl, parentProlAtom, MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]; rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_two_codeWords parentMainPc 0xa9be57fe#32 0xa9014ff4#32)
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 0 rfl (by decide)); mt_exact hPM
  · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 1 rfl (by decide)); mt_exact hPM

/-- Lift 1-instruction `LDRB W9, [X19]` (`0x39400269#32`) on `g_buf_child` (`'W' = 87`) via `SeqLift`. -/
private theorem wpStop_child_ldrb
    {tid : Tid} (rb0 : MachineRegs) (F : MtIPropFor DemoExtra) (hx19 : rb0.x19 = gBufChildAddr) :
    iprop(codeWord (childMainPc + 0x30#64) 0x39400269#32 ∗
          erasedTrace ∗ regsOwnAt tid rb0 ∗ exclMonAt tid none ∗
          ptsToBytes gBufChildAddr (.own 1) upperChildBufBytes ∗ F ∗
          (regsOwnAt tid { rb0 with x9 := 87#64 } -∗ exclMonAt tid none -∗ F -∗
            wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ (childMainPc + 0x34#64))) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ (childMainPc + 0x30#64) := by
  let pl := mkFixedPl (childMainPc + 0x30#64)
  have hreal : AtomSep.ObjLink.codeAtomRealizesSlice childLdrbAtom pl childLdrbAtom.bytes = true := by decide
  have hpure : codeAtomIsPureSeq childLdrbAtom = true := by decide
  let roCode : MtRoFrame := MtRoFrame.codeAtom childLdrbAtom pl childLdrbAtom.bytes hreal hpure
  let roData : MtRoFrame := MtRoFrame.ptsToBytes gBufChildAddr (.own 1) upperChildBufBytes (by decide)
  let ro : MtRoFrame := roCode.sep roData
  let K : MtIPropFor DemoExtra :=
    iprop(F ∗ (regsOwnAt tid { rb0 with x9 := 87#64 } -∗ exclMonAt tid none -∗ F -∗
      wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ (childMainPc + 0x34#64)))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr childLdrbAtom.id)
      (AtomSep.ObjLink.CodeAtomLoaded childLdrbAtom pl ∗ AtomSep.regsOwn rb0 ∗
        AtomSep.ptsTo gBufChildAddr .discarded upperChildBufBytes)
      (fun pc' => ∃ₛ rb', ⌜pc' = childMainPc + 0x34#64 ∧ rb' = { rb0 with x9 := 87#64 }⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.emp) := by
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb0 with x9 := 87#64 })
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _))
  have hlift := reaches_ground_to_wpStop (Extra := DemoExtra)
    (stop := termStop mtDemoExitPhi) (tid := tid) (E := ⊤)
    (entryPc := childMainPc + 0x30#64) (rb := rb0) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := AtomSep.ObjLink.CodeAtomLoaded childLdrbAtom pl)
    (P_pre := AtomSep.ptsTo gBufChildAddr .discarded upperChildBufBytes)
    (P_reg := fun pc' rb' => pc' = childMainPc + 0x34#64 ∧ rb' = { rb0 with x9 := 87#64 })
    (R_post := fun _ _ => AtomSep.emp) (r0 := none)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roData, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']; dsimp only [K]
      mt_start as ⟨⟨hF, hK⟩, ⟨hR, ⟨_, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hF; mt_exact hK)
  mt_start as ⟨#hCW, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, ⟨hF, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roData, K, pl, mkFixedPl, childLdrbAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [show mtCodeBytes (Extra := DemoExtra) (childMainPc + 0x30#64) (leBytes32 0x39400269#32) =
      codeWord (childMainPc + 0x30#64) 0x39400269#32 from (codeWord_eq _ _).symm,
    ← ptsToBytes_eq]
  mt_frame

/-- Lift 1-instruction `LDRB W8, [X19]` (`0x39400268#32`) on `g_buf_parent` (`'H' = 72`) via `SeqLift`. -/
private theorem wpStop_parent_ldrb
    (rb0 : MachineRegs) (F : MtIPropFor DemoExtra) (hx19 : rb0.x19 = gBufParentAddr) :
    iprop(codeWord (parentMainPc + 0x30#64) 0x39400268#32 ∗
          erasedTrace ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
          ptsToBytes gBufParentAddr (.own 1) upperParentBufBytes ∗ F ∗
          (regsOwnAt mainTid { rb0 with x8 := 72#64 } -∗ exclMonAt mainTid none -∗ F -∗
            wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (parentMainPc + 0x34#64))) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (parentMainPc + 0x30#64) := by
  let pl := mkFixedPl (parentMainPc + 0x30#64)
  have hreal : AtomSep.ObjLink.codeAtomRealizesSlice parentLdrbAtom pl parentLdrbAtom.bytes = true := by decide
  have hpure : codeAtomIsPureSeq parentLdrbAtom = true := by decide
  let roCode : MtRoFrame := MtRoFrame.codeAtom parentLdrbAtom pl parentLdrbAtom.bytes hreal hpure
  let roData : MtRoFrame := MtRoFrame.ptsToBytes gBufParentAddr (.own 1) upperParentBufBytes (by decide)
  let ro : MtRoFrame := roCode.sep roData
  let K : MtIPropFor DemoExtra :=
    iprop(F ∗ (regsOwnAt mainTid { rb0 with x8 := 72#64 } -∗ exclMonAt mainTid none -∗ F -∗
      wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (parentMainPc + 0x34#64)))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr parentLdrbAtom.id)
      (AtomSep.ObjLink.CodeAtomLoaded parentLdrbAtom pl ∗ AtomSep.regsOwn rb0 ∗
        AtomSep.ptsTo gBufParentAddr .discarded upperParentBufBytes)
      (fun pc' => ∃ₛ rb', ⌜pc' = parentMainPc + 0x34#64 ∧ rb' = { rb0 with x8 := 72#64 }⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.emp) := by
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb0 with x8 := 72#64 })
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _))
  have hlift := reaches_ground_to_wpStop (Extra := DemoExtra)
    (stop := termStop mtDemoExitPhi) (tid := mainTid) (E := ⊤)
    (entryPc := parentMainPc + 0x30#64) (rb := rb0) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := AtomSep.ObjLink.CodeAtomLoaded parentLdrbAtom pl)
    (P_pre := AtomSep.ptsTo gBufParentAddr .discarded upperParentBufBytes)
    (P_reg := fun pc' rb' => pc' = parentMainPc + 0x34#64 ∧ rb' = { rb0 with x8 := 72#64 })
    (R_post := fun _ _ => AtomSep.emp) (r0 := none)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roData, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']; dsimp only [K]
      mt_start as ⟨⟨hF, hK⟩, ⟨hR, ⟨_, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hF; mt_exact hK)
  mt_start as ⟨#hCW, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, ⟨hF, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roData, K, pl, mkFixedPl, parentLdrbAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [show mtCodeBytes (Extra := DemoExtra) (parentMainPc + 0x30#64) (leBytes32 0x39400268#32) =
      codeWord (parentMainPc + 0x30#64) 0x39400268#32 from (codeWord_eq _ _).symm,
    ← ptsToBytes_eq]
  mt_frame

/-! ## 5. Compiled `spin_lock` & `spin_unlock` Specifications -/

/-- Compiled `spin_lock` (`0x1010184`, 4 insns: `mov w8,#1; swpa w8,w9,[x0]; cbnz w9,-4; ret`)
    against `CompiledSpinLockInv N l R` via `mt_loeb` + `CompiledProtocols`. -/
private theorem spin_lock_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {l : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords spinLockPc spinLockWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (regsOwnAt tid { rb with x8 := 1#64, x9 := 0#64 } -∗ exclMonAt tid none -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E spinLockPc := by
  let Post : MtIPropFor Extra := iprop(regsOwnAt tid { rb with x8 := 1#64, x9 := 0#64 } -∗
    exclMonAt tid none -∗ R -∗ wpStop prog stop tid E rb.x30)
  let Loop : MtIPropFor Extra := iprop(∀ (w9 : BitVec 64) (r' : ExclRes),
    (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x8 := 1#64, x9 := w9 } -∗
    exclMonAt tid r' -∗ Post -∗ wpStop prog stop tid E (spinLockPc + 4#64))
  have hLoop : iprop(mtCpuLse ∗ codeWords spinLockPc spinLockWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace) ⊢
      Loop := by
    mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLock, #hErased⟩⟩⟩
    mt_loeb as IH
    dsimp only [Loop]
    mt_intro %w9 %r' hLc hRegs hExcl hK
    mt_apply (compiledSpinLock_swpa_step_lc_later (prog := prog) (stop := stop)
      (tid := tid) (N := N) (E := E) (pc := spinLockPc + 4#64) (l := l) (word := 0xb8a88009#32)
      (acq := true) (rel := false) (rs := .x8) (rn := .x0) (rt := .x9)
      (rb := { rb with x8 := 1#64, x9 := w9 }) (r := r') (R := R) (L := Loop)
      (F := iprop(codeWords spinLockPc spinLockWords ∗ erasedTrace ∗ Post))
      (by decide) (by decide) (by decide) hx0
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr]) hsub .rfl fun old => ?_)
    · mt_frame
      mt_apply (codeWords_lookup (pc := spinLockPc) (ws := spinLockWords) 1 rfl (by decide))
      mt_exact hCode
    · have hrbOld : ({ rb with x8 := 1#64, x9 := w9 }).writeReg .W32 .x9 (old.zeroExtend 64) =
          { rb with x8 := 1#64, x9 := old.zeroExtend 64 } := by
        simpa using writeReg_w32_x9 { rb with x8 := 1#64, x9 := w9 } old
      rw [hrbOld]
      by_cases hold : old = 0#32
      · subst hold; simp only [↓reduceIte, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
        mt_start as ⟨_, ⟨hRegs', ⟨hExcl', ⟨hR, ⟨_, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
        mt_norm; mt_step; mt_norm; mt_step
        dsimp only [Post]
        mt_specialize hK' with hRegs' hExcl' hR; mt_exact hK'
      · simp only [hold, ↓reduceIte]
        mt_start as ⟨_, ⟨hRegs', ⟨hExcl', ⟨_, ⟨hIH, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
        mt_apply (wpStop_cbnz_w9_m4 (rb := { rb with x8 := 1#64, x9 := old.zeroExtend 64 })
          (by decide) (by simpa using hold))
        mt_frame; mt_splitl []
        · mt_apply (codeWords_lookup (pc := spinLockPc) (ws := spinLockWords) 2 rfl (by decide))
          mt_exact hCode'
        · mt_intro hLc' hRegs''; mt_norm
          dsimp only [Loop]
          mt_specialize hIH with %(old.zeroExtend 64) %none hLc' hRegs'' hExcl' hK'; mt_exact hIH
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, hK⟩⟩⟩⟩⟩⟩
  mt_step with hLc
  mt_apply (entails_cut hLoop)
  mt_splitl []; · mt_frame
  · mt_intro hL
    dsimp only [Loop]
    mt_specialize hL with %rb.x9 %r hLc hRegs hExcl hK
    mt_exact hL

/-- Compiled `spin_unlock` (`0x1010194`, 2 insns: `stlr wzr,[x0]; ret`) against
    `CompiledSpinLockInv N l R`. -/
private theorem spin_unlock_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {l : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords spinUnlockPc spinUnlockWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E spinUnlockPc := by
  mt_start as ⟨#hCode, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hR, hK⟩⟩⟩⟩⟩⟩
  mt_apply (compiledSpinLock_stlr_release_step_div (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := spinUnlockPc) (l := l) (word := 0x889ffc1f#32)
    (rn := .x0) (rt := .xzr) (rb := rb) (r := r) (R := R)
    (F := iprop(codeWords spinUnlockPc spinUnlockWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)))
    (by decide) (by decide) (by decide) hx0 rfl hsub .rfl ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := spinUnlockPc) (ws := spinUnlockWords) 0 rfl (by decide))
    mt_exact hCode
  · mt_start as ⟨hRegs', ⟨hExcl', ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩
    mt_step; mt_specialize hK' with hRegs' hExcl'; mt_exact hK'

/-! ## 6. Compiled `latch_signal` & `latch_wait` Specifications -/

/-- Compiled `latch_signal` (`0x101019c`, 7 insns: `mov w8,#1; mov w1,#129; mov w2,#1;
    stlr w8,[x0]; mov w8,#98; svc #0; ret`) against `CompiledLatchInv N flag γ R`. -/
private theorem latch_signal_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {flag : BitVec 64}
    {γ : CompiledLatchHandle} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = flag) :
    iprop(codeWords latchSignalPc latchSignalWords ∗ CompiledLatchInv N flag γ R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ LatchProducer γ ∗ R ∗
          (∀ n : Nat, regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n, x1 := 129#64, x2 := 1#64, x8 := 98#64 } -∗
            exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E latchSignalPc := by
  mt_start as ⟨#hCode, ⟨#hLatch, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hProd, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩
  mt_steps 3; mt_norm
  let rb1 : MachineRegs := { rb with x1 := 129#64, x2 := 1#64, x8 := 1#64 }
  mt_apply (compiledLatch_stlr_signal_step_div (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := latchSignalPc + 12#64) (flag := flag) (γ := γ)
    (word := 0x889ffc08#32) (rn := .x0) (rt := .x8) (rb := rb1) (r := r) (R := R)
    (F := iprop(codeWords latchSignalPc latchSignalWords ∗ CompiledLatchInv N flag γ R ∗
      erasedTrace ∗ (∀ n : Nat,
        regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n, x1 := 129#64, x2 := 1#64, x8 := 98#64 } -∗
        exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)))
    (by decide) (by decide) (by decide) hx0
    (by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr]) hsub .rfl ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := latchSignalPc) (ws := latchSignalWords) 3 rfl (by decide))
    mt_exact hCode
  · mt_start as ⟨hRegs', ⟨hExcl', ⟨_, ⟨#hCode', ⟨#hLatch', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩
    mt_norm; mt_step; mt_norm
    let rb2 : MachineRegs := { rb with x1 := 129#64, x2 := 1#64, x8 := 98#64 }
    mt_apply (compiledLatch_futex_wake_step_lc (prog := prog) (stop := stop)
      (tid := tid) (N := N) (E := E) (pc := latchSignalPc + 20#64) (flag := flag) (γ := γ)
      (rb := rb2) (R := R)
      (F := iprop(codeWords latchSignalPc latchSignalWords ∗ erasedTrace ∗ exclMonAt tid none ∗
        (∀ n : Nat,
          regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n, x1 := 129#64, x2 := 1#64, x8 := 98#64 } -∗
          exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)))
      hthreads (by decide) rfl (by simp [rb2, FUTEX_WAKE_PRIVATE]) hx0 .rfl fun n _ => ?_)
    · mt_frame
      mt_apply (codeWords_lookup (pc := latchSignalPc) (ws := latchSignalWords) 5 rfl (by decide))
      mt_exact hCode'
    · mt_start as ⟨_, ⟨hRegs'', ⟨#hCode'', ⟨#hErased'', ⟨hExcl'', hK''⟩⟩⟩⟩⟩
      mt_norm; mt_step
      mt_specialize hK'' with %n hRegs'' hExcl''; mt_exact hK''

/-- Compiled `latch_wait` (`0x10101b8`, 12 insns: fast `ldar`/`cbnz` + slow `SYS_futex(WAIT_PRIVATE)`
    retry loop) against `CompiledLatchInv N flag γ R`. -/
private theorem latch_wait_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {flag : BitVec 64}
    {γ : CompiledLatchHandle} {R : MtIPropFor Extra} {rb : MachineRegs}
    (hthreads : prog.threading = .multiThread) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = flag) :
    iprop(codeWords latchWaitPc latchWaitWords ∗ CompiledLatchInv N flag γ R ∗ erasedTrace ∗
          (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ LatchConsumer γ ∗
          (∀ (rb' : MachineRegs) (_ : rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21),
            regsOwnAt tid rb' -∗ R -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E latchWaitPc := by
  let Post : MtIPropFor Extra := iprop(∀ (rb' : MachineRegs)
    (_ : rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21),
    regsOwnAt tid rb' -∗ R -∗ wpStop prog stop tid E rb.x30)
  let rbSlowBase : MachineRegs :=
    { rb with x2 := 0#64, x3 := 0#64, x8 := 0#64, x9 := flag }
  let SlowLoop : MtIPropFor Extra := iprop(∀ (x0v x1v x8v : BitVec 64),
    (£ 1 : MtIPropFor Extra) -∗
    regsOwnAt tid { rbSlowBase with x0 := x0v, x1 := x1v, x8 := x8v } -∗
    LatchConsumer γ -∗ Post -∗ wpStop prog stop tid E (latchWaitPc + 0x14#64))
  have hSlowLoop : iprop(codeWords latchWaitPc latchWaitWords ∗ CompiledLatchInv N flag γ R ∗ erasedTrace) ⊢
      SlowLoop := by
    mt_start as ⟨#hCode, ⟨#hLatch, #hErased⟩⟩
    mt_loeb as IH
    dsimp only [SlowLoop]
    mt_intro %x0v %x1v %x8v hLc hRegs hCons hK
    mt_steps 3; mt_norm
    let rbSvc : MachineRegs :=
      { rbSlowBase with x0 := flag, x1 := 0x80#64, x8 := 98#64 }
    mt_apply (compiledLatch_futex_wait_step (prog := prog) (stop := stop)
      (tid := tid) (N := N) (E := E) (pc := latchWaitPc + 0x20#64) (flag := flag) (γ := γ)
      (rb := rbSvc) (R := R)
      (F := iprop(codeWords latchWaitPc latchWaitWords ∗ CompiledLatchInv N flag γ R ∗
        erasedTrace ∗ LatchConsumer γ ∗ SlowLoop ∗ Post))
      hthreads (by decide) rfl (by simp [rbSvc, FUTEX_WAIT]) rfl rfl hsub .rfl fun ret _ => ?_)
    · mt_frame
      mt_apply (codeWords_lookup (pc := latchWaitPc) (ws := latchWaitWords) 8 rfl (by decide))
      mt_exact hCode
    · mt_start as ⟨hLc1, ⟨hRegs1, ⟨#hCode1, ⟨#hLatch1, ⟨#hErased1, ⟨hCons1, ⟨hIH1, hK1⟩⟩⟩⟩⟩⟩⟩
      mt_apply (compiledLatch_ldar_poll_step_lc (prog := prog) (stop := stop)
        (tid := tid) (N := N) (E := E) (pc := latchWaitPc + 0x24#64) (flag := flag) (γ := γ)
        (word := 0x88dffd28#32) (rn := .x9) (rt := .x8)
        (rb := { rbSvc with x0 := ret }) (R := R)
        (F := iprop(codeWords latchWaitPc latchWaitWords ∗ erasedTrace ∗ SlowLoop ∗ Post))
        (by decide) (by decide) (by decide) rfl hsub .rfl ?_ fun v hv => ?_)
      · mt_frame
        mt_apply (codeWords_lookup (pc := latchWaitPc) (ws := latchWaitWords) 9 rfl (by decide))
        mt_exact hCode1
      · have hrb0 : ({ rbSvc with x0 := ret }).writeReg .W32 .x8 0#64 =
            { rbSlowBase with x0 := ret, x1 := 0x80#64, x8 := 0#64 } := by
          simp [rbSvc, rbSlowBase, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
        rw [hrb0]
        mt_start as ⟨_, ⟨hRegs2, ⟨hCons2, ⟨#hCode2, ⟨#hErased2, ⟨hIH2, hK2⟩⟩⟩⟩⟩⟩
        mt_norm; mt_step with hLc2; mt_norm
        dsimp only [SlowLoop]
        mt_specialize hIH2 with %ret %0x80#64 %0#64 hLc2 hRegs2 hCons2 hK2; mt_exact hIH2
      · have hrbV : ({ rbSvc with x0 := ret }).writeReg .W32 .x8 (v.zeroExtend 64) =
            { rbSlowBase with x0 := ret, x1 := 0x80#64, x8 := v.zeroExtend 64 } := by
          simp [rbSvc, rbSlowBase, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
        rw [hrbV]
        mt_start as ⟨_, ⟨hRegs2, ⟨hR, ⟨_, ⟨#hCode2, ⟨#hErased2, ⟨_, hK2⟩⟩⟩⟩⟩⟩⟩
        mt_apply (wpStop_cbz_w8_m14_nz (rb := { rbSlowBase with x0 := ret, x1 := 0x80#64, x8 := v.zeroExtend 64 })
          (by decide) (by simpa using hv))
        mt_frame; mt_splitl []
        · mt_apply (codeWords_lookup (pc := latchWaitPc) (ws := latchWaitWords) 10 rfl (by decide))
          mt_exact hCode2
        · mt_intro hRegs3; mt_norm; mt_step
          dsimp only [Post]
          mt_specialize hK2 with %{ rbSlowBase with x0 := ret, x1 := 0x80#64, x8 := v.zeroExtend 64 }
            %(⟨rfl, rfl, rfl, rfl⟩) hRegs3 hR
          mt_exact hK2
  -- Entry fast path: `ldar w8, [x0]; cbnz w8, +0x28`
  mt_start as ⟨#hCode, ⟨#hLatch, ⟨#hErased, ⟨hLc, ⟨hRegs, ⟨hCons, hK⟩⟩⟩⟩⟩⟩
  mt_apply (compiledLatch_ldar_poll_step_lc (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := latchWaitPc) (flag := flag) (γ := γ)
    (word := 0x88dffc08#32) (rn := .x0) (rt := .x8) (rb := rb) (R := R)
    (F := iprop(codeWords latchWaitPc latchWaitWords ∗ CompiledLatchInv N flag γ R ∗
      erasedTrace ∗ Post))
    (by decide) (by decide) (by decide) hx0 hsub .rfl ?_ fun v hv => ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := latchWaitPc) (ws := latchWaitWords) 0 rfl (by decide))
    mt_exact hCode
  · rw [show rb.writeReg .W32 .x8 0#64 = { rb with x8 := 0#64 } from by
      simpa using writeReg_w32_x8 rb 0#32]
    mt_start as ⟨_, ⟨hRegs1, ⟨hCons1, ⟨#hCode1, ⟨#hLatch1, ⟨#hErased1, hK1⟩⟩⟩⟩⟩⟩
    mt_norm; mt_step; mt_norm; mt_step; mt_norm; mt_step; mt_norm; mt_step with hLc1; mt_norm
    rw [hx0]
    mt_apply (entails_cut hSlowLoop)
    mt_splitl []; · mt_frame
    · mt_intro hSL
      dsimp only [SlowLoop]
      mt_specialize hSL with %flag %rb.x1 %0#64 hLc1 hRegs1 hCons1 hK1
      mt_exact hSL
  · rw [show rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } from
      writeReg_w32_x8 rb v]
    mt_start as ⟨_, ⟨hRegs1, ⟨hR, ⟨_, ⟨#hCode1, ⟨#hLatch1, ⟨#hErased1, hK1⟩⟩⟩⟩⟩⟩⟩
    mt_apply (wpStop_cbnz_w8_p28 (rb := { rb with x8 := v.zeroExtend 64 })
      (by decide) (by simpa using hv))
    mt_frame; mt_splitl []
    · mt_apply (codeWords_lookup (pc := latchWaitPc) (ws := latchWaitWords) 1 rfl (by decide))
      mt_exact hCode1
    · mt_intro hRegs2; mt_norm; mt_step
      dsimp only [Post]
      mt_specialize hK1 with %{ rb with x8 := v.zeroExtend 64 }
        %(⟨rfl, rfl, rfl, rfl⟩) hRegs2 hR
      mt_exact hK1

/-! ## 7. Ghost Protocol Transition Lemmas (`totalLockBody` & `latchPayload`) -/

/-- Unpack `totalLockBody` when `child_main` enters its critical section (`nc = 0`), exposing the
    current value `cur ∈ {0, 72}` of `g_total` alongside a closing update back into `totalLockBody`
    plus `latchPayload γfirst`. -/
private theorem totalLockBody_child_open (γp γc γfirst : GName) :
    iprop(ghostHalf (Extra := DemoExtra) γc 0 ∗ totalLockBody γp γc γfirst) ⊢
      iprop(∃ cur : BitVec 64,
        ptsTo64 gTotalAddr (.own 1) cur ∗
        (ptsTo64 gTotalAddr (.own 1) (cur + 87#64) -∗
          |==> (totalLockBody γp γc γfirst ∗ latchPayload γfirst))) := by
  mt_start as ⟨hGcOut, hBody⟩
  dsimp only [totalLockBody]
  mt_cases hBody as ⟨%np, ⟨%nc, ⟨%hbounds, ⟨hGpIn, ⟨hGcIn, hMem⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree (Extra := DemoExtra) γc 0 nc))
  mt_splitl [hGcOut, hGcIn]; · mt_frame
  · mt_intro %hnc hBoth; mt_cases hBoth as ⟨hGcOut', hGcIn'⟩; subst hnc
    rcases hbounds.1 with rfl | rfl
    · simp only [and_self, ↓reduceIte]
      mt_cases hMem as ⟨hTot, hPend⟩
      mt_exists (0#64 : BitVec 64); mt_frame
      mt_intro hTot'
      mt_apply (entails_cut (ghostHalf_update (Extra := DemoExtra) γc 0 0 87))
      mt_splitl [hGcOut', hGcIn']; · mt_frame
      · mt_intro hUpdC; mt_mod hUpdC as hGc87; mt_cases hGc87 as ⟨hGc87a, hGc87b⟩
        mt_apply (entails_cut (pending_shoot (Extra := DemoExtra) γfirst (1#64 : BitVec 64)))
        mt_splitl [hPend]; · mt_exact hPend
        · mt_intro hSh; mt_mod hSh as hFirst1; mt_cases hFirst1 as #hFirst1
          mt_modintro
          mt_splitl [hTot', hGpIn, hGc87a]
          · mt_exists 0, 87
            mt_splitl []; · mt_pure; exact ⟨Or.inl rfl, Or.inr rfl⟩
            · simp only [Nat.reduceEqDiff, and_false, and_self, ↓reduceIte]
              rw [show (0#64 : BitVec 64) + 87#64 = 87#64 from rfl]
              mt_frame
          · dsimp only [latchPayload]; mt_apply or_intro_r; mt_exact hFirst1
    · simp only [Nat.reduceEqDiff, false_and, and_self, ↓reduceIte]
      mt_cases hMem as ⟨hTot, #hFirst0⟩
      mt_exists (72#64 : BitVec 64); mt_frame
      mt_intro hTot'
      mt_apply (entails_cut (ghostHalf_update (Extra := DemoExtra) γc 0 0 87))
      mt_splitl [hGcOut', hGcIn']; · mt_frame
      · mt_intro hUpdC; mt_mod hUpdC as hGc87; mt_cases hGc87 as ⟨hGc87a, hGc87b⟩
        mt_modintro
        mt_splitl [hGpIn, hGc87a]
        · mt_exists 72, 87
          mt_splitl []; · mt_pure; exact ⟨Or.inr rfl, Or.inr rfl⟩
          · simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
            mt_frame
        · dsimp only [latchPayload]; mt_apply or_intro_l
          rw [show (72#64 : BitVec 64) + 87#64 = 159#64 from rfl]
          mt_exact hTot'

/-- Unpack `totalLockBody` when `parent_main` enters its critical section (`np = 0`), exposing the
    current value `cur ∈ {0, 87}` of `g_total` alongside a closing update back into `totalLockBody`
    plus `ptsTo64 gTotalAddr (.own 1) 159#64 ∨ shot γfirst 0#64`. -/
private theorem totalLockBody_parent_open (γp γc γfirst : GName) :
    iprop(ghostHalf (Extra := DemoExtra) γp 0 ∗ totalLockBody γp γc γfirst) ⊢
      iprop(∃ cur : BitVec 64,
        ptsTo64 gTotalAddr (.own 1) cur ∗
        (ptsTo64 gTotalAddr (.own 1) (cur + 72#64) -∗
          |==> (totalLockBody γp γc γfirst ∗
            (ptsTo64 gTotalAddr (.own 1) 159#64 ∨ shot γfirst 0#64)))) := by
  mt_start as ⟨hGpOut, hBody⟩
  dsimp only [totalLockBody]
  mt_cases hBody as ⟨%np, ⟨%nc, ⟨%hbounds, ⟨hGpIn, ⟨hGcIn, hMem⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree (Extra := DemoExtra) γp 0 np))
  mt_splitl [hGpOut, hGpIn]; · mt_frame
  · mt_intro %hnp hBoth; mt_cases hBoth as ⟨hGpOut', hGpIn'⟩; subst hnp
    rcases hbounds.2 with rfl | rfl
    · simp only [and_self, ↓reduceIte]
      mt_cases hMem as ⟨hTot, hPend⟩
      mt_exists (0#64 : BitVec 64); mt_frame
      mt_intro hTot'
      mt_apply (entails_cut (ghostHalf_update (Extra := DemoExtra) γp 0 0 72))
      mt_splitl [hGpOut', hGpIn']; · mt_frame
      · mt_intro hUpdP; mt_mod hUpdP as hGp72; mt_cases hGp72 as ⟨hGp72a, hGp72b⟩
        mt_apply (entails_cut (pending_shoot (Extra := DemoExtra) γfirst (0#64 : BitVec 64)))
        mt_splitl [hPend]; · mt_exact hPend
        · mt_intro hSh; mt_mod hSh as hFirst0; mt_cases hFirst0 as #hFirst0
          mt_modintro
          mt_splitl [hTot', hGp72a, hGcIn]
          · mt_exists 72, 0
            mt_splitl []; · mt_pure; exact ⟨Or.inr rfl, Or.inl rfl⟩
            · simp only [Nat.reduceEqDiff, false_and, and_self, ↓reduceIte]
              rw [show (0#64 : BitVec 64) + 72#64 = 72#64 from rfl]
              mt_frame
          · mt_apply or_intro_r; mt_exact hFirst0
    · simp only [Nat.reduceEqDiff, and_false, and_self, ↓reduceIte]
      mt_cases hMem as ⟨hTot, #hFirst1⟩
      mt_exists (87#64 : BitVec 64); mt_frame
      mt_intro hTot'
      mt_apply (entails_cut (ghostHalf_update (Extra := DemoExtra) γp 0 0 72))
      mt_splitl [hGpOut', hGpIn']; · mt_frame
      · mt_intro hUpdP; mt_mod hUpdP as hGp72; mt_cases hGp72 as ⟨hGp72a, hGp72b⟩
        mt_modintro
        mt_splitl [hGp72a, hGcIn]
        · mt_exists 72, 87
          mt_splitl []; · mt_pure; exact ⟨Or.inr rfl, Or.inr rfl⟩
          · simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
            mt_frame
        · mt_apply or_intro_l
          rw [show (87#64 : BitVec 64) + 72#64 = 159#64 from rfl]
          mt_exact hTot'

/-- After `parent_main` finishes `latch_wait`, combining its own post-CS witness with `latchPayload`
    unconditionally yields exclusive ownership `ptsTo64 gTotalAddr (.own 1) 159#64`. -/
private theorem parent_post_latch_total (γfirst : GName) :
    iprop((ptsTo64 (Extra := DemoExtra) gTotalAddr (.own 1) 159#64 ∨ shot γfirst 0#64) ∗
          latchPayload γfirst) ⊢
      ptsTo64 gTotalAddr (.own 1) 159#64 := by
  mt_start as ⟨hP, hL⟩
  mt_cases hP as (hTot | #hFirst0)
  · mt_exact hTot
  · dsimp only [latchPayload]
    mt_cases hL as (hTot | #hFirst1)
    · mt_exact hTot
    · mt_apply (entails_cut (shot_agree (Extra := DemoExtra) γfirst (0#64 : BitVec 64) 1#64))
      mt_splitl []; · mt_frame
      · mt_intro %heq; exact absurd heq (by decide)

/-! ## 8. One-Shot ELF Memory & Initial-State Carving (`ElfBridge`) -/

private abbrev mtDemoCarveIvs : List (BitVec 64 × Nat) :=
  [ (upperBufPc, 44)
  , (spinLockPc, 16)
  , (spinUnlockPc, 8)
  , (latchSignalPc, 28)
  , (latchWaitPc, 48)
  , (childMainPc, 96)
  , (parentMainPc, 96)
  , (startPc, 68)
  , (gBufParentAddr, 8)
  , (gBufChildAddr, 8)
  , (gLockAddr, 4)
  , (gDoneAddr, 4)
  , (gTotalAddr, 8)
  , (gWorkerStackAddr, 4096) ]

private theorem mtDemo_carveIvs_disjoint :
    AtomSep.ObjLink.rangesDisjointIn mtDemoCarveIvs STACK_BASE_MIN = true := by decide

/-- Carve every executable atom, `.data` buffer, `.bss` global, worker stack frame, and
    main-thread stack frame out of `ElfImage.loadState inputs = .ok s0`. -/
private theorem mtDemo_carve_initial {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hparse : ElfImage.parse mtDemoElfBytes = .ok img)
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    ownMtFrag (Extra := DemoExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ⊢
      iprop(regsOwnAt mainTid (elfInitMachineRegs s0.sp) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) ∗
            codeWords spinLockPc spinLockWords ∗
            codeWords spinUnlockPc spinUnlockWords ∗
            codeWords latchSignalPc latchSignalWords ∗
            codeWords latchWaitPc latchWaitWords ∗
            codeWords childMainPc childMainWords ∗
            codeWords parentMainPc parentMainWords ∗
            codeWords startPc startWords ∗
            ptsToBytes gBufParentAddr (.own 1) initParentBufBytes ∗
            ptsToBytes gBufChildAddr (.own 1) initChildBufBytes ∗
            ptsTo32 gLockAddr (.own 1) 0#32 ∗
            ptsTo32 gDoneAddr (.own 1) 0#32 ∗
            ptsTo64 gTotalAddr (.own 1) 0#64 ∗
            ptsToBytes (gWorkerStackTop - 32#64) (.own 1) (List.replicate 32 0#8) ∗
            ptsToBytes (s0.sp - 32#64) (.own 1) (List.replicate 32 0#8)) := by
  obtain ⟨_, _, _, _, hstkCap, _, _, _, _, _, _, _⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have hMainStk := loadState_mainStack_ptsToBytes (Extra := DemoExtra) hvalid hbrk hload 32 (by omega)
  have hLower := mtMemPool_carve_below (Extra := DemoExtra) (m := s0.mem)
    (ivs := mtDemoCarveIvs) (bound := STACK_BASE_MIN) (by decide) mtDemo_carveIvs_disjoint
  have hUpperBuf : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom upperBufPc 44))) ⊢
      ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) := by
    have h := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_upper_buf_slice_eq mtDemo_upper_buf_slice_ok
    have ha : mtDemoPl.atomAddr upper_bufAtom.id = upperBufPc := by decide
    have hl : upper_bufAtom.bytes.length = 44 := rfl
    rw [ha, hl] at h; rw [h]; exact sep_elim_left
  have hSpinLock : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom spinLockPc 16))) ⊢
      codeWords spinLockPc spinLockWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_spin_lock_slice_eq mtDemo_spin_lock_slice_ok
    have ha : mtDemoPl.atomAddr spin_lockAtom.id = spinLockPc := by decide
    have hl : spin_lockAtom.bytes.length = 16 := rfl
    rw [ha, hl, mtDemo_spin_lock_words_eq] at h; exact h
  have hSpinUnlock : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom spinUnlockPc 8))) ⊢
      codeWords spinUnlockPc spinUnlockWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_spin_unlock_slice_eq mtDemo_spin_unlock_slice_ok
    have ha : mtDemoPl.atomAddr spin_unlockAtom.id = spinUnlockPc := by decide
    have hl : spin_unlockAtom.bytes.length = 8 := rfl
    rw [ha, hl, mtDemo_spin_unlock_words_eq] at h; exact h
  have hLatchSignal : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom latchSignalPc 28))) ⊢
      codeWords latchSignalPc latchSignalWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_latch_signal_slice_eq mtDemo_latch_signal_slice_ok
    have ha : mtDemoPl.atomAddr latch_signalAtom.id = latchSignalPc := by decide
    have hl : latch_signalAtom.bytes.length = 28 := rfl
    rw [ha, hl, mtDemo_latch_signal_words_eq] at h; exact h
  have hLatchWait : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom latchWaitPc 48))) ⊢
      codeWords latchWaitPc latchWaitWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_latch_wait_slice_eq mtDemo_latch_wait_slice_ok
    have ha : mtDemoPl.atomAddr latch_waitAtom.id = latchWaitPc := by decide
    have hl : latch_waitAtom.bytes.length = 48 := rfl
    rw [ha, hl, mtDemo_latch_wait_words_eq] at h; exact h
  have hChildMain : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom childMainPc 96))) ⊢
      codeWords childMainPc childMainWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_child_main_slice_eq mtDemo_child_main_slice_ok
    have ha : mtDemoPl.atomAddr child_mainAtom.id = childMainPc := by decide
    have hl : child_mainAtom.bytes.length = 96 := rfl
    rw [ha, hl, mtDemo_child_main_words_eq] at h; exact h
  have hParentMain : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom parentMainPc 96))) ⊢
      codeWords parentMainPc parentMainWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_parent_main_slice_eq mtDemo_parent_main_slice_ok
    have ha : mtDemoPl.atomAddr parent_mainAtom.id = parentMainPc := by decide
    have hl : parent_mainAtom.bytes.length = 96 := rfl
    rw [ha, hl, mtDemo_parent_main_words_eq] at h; exact h
  have hStart : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom startPc 68))) ⊢
      codeWords startPc startWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_start_slice_eq mtDemo_start_slice_ok
    have ha : mtDemoPl.atomAddr startAtom.id = startPc := by decide
    have hl : startAtom.bytes.length = 68 := rfl
    rw [ha, hl, mtDemo_start_words_eq] at h; exact h
  have hBufParent : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gBufParentAddr 8))) ⊢
      ptsToBytes gBufParentAddr (.own 1) initParentBufBytes := by
    have h := mtMemPool_of_phdrMapsFileSlice_rw (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_g_buf_parent_slice_eq mtDemo_g_buf_parent_phdr_ok
    have ha : mtDemoPl.atomAddr g_buf_parentAtom.id = gBufParentAddr := by decide
    have hl : g_buf_parentAtom.size = 8 := rfl
    rw [ha, hl, mtDemo_g_buf_parent_bytes_eq] at h; rw [h]
  have hBufChild : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gBufChildAddr 8))) ⊢
      ptsToBytes gBufChildAddr (.own 1) initChildBufBytes := by
    have h := mtMemPool_of_phdrMapsFileSlice_rw (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_g_buf_child_slice_eq mtDemo_g_buf_child_phdr_ok
    have ha : mtDemoPl.atomAddr g_buf_childAtom.id = gBufChildAddr := by decide
    have hl : g_buf_childAtom.size = 8 := rfl
    rw [ha, hl, mtDemo_g_buf_child_bytes_eq] at h; rw [h]
  have hLock : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gLockAddr 4))) ⊢
      ptsTo32 gLockAddr (.own 1) 0#32 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_g_lock_bss_ok
    have ha : mtDemoPl.atomAddr g_lockAtom.id = gLockAddr := by decide
    have hl : g_lockAtom.size = 4 := rfl
    rw [ha, hl] at h; rw [h, ptsTo32_zero_of_ptsToBytes_replicate4 gLockAddr (.own 1)]
  have hDone : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gDoneAddr 4))) ⊢
      ptsTo32 gDoneAddr (.own 1) 0#32 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_g_done_bss_ok
    have ha : mtDemoPl.atomAddr g_doneAtom.id = gDoneAddr := by decide
    have hl : g_doneAtom.size = 4 := rfl
    rw [ha, hl] at h; rw [h, ptsTo32_zero_of_ptsToBytes_replicate4 gDoneAddr (.own 1)]
  have hTotal : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gTotalAddr 8))) ⊢
      ptsTo64 gTotalAddr (.own 1) 0#64 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_g_total_bss_ok
    have ha : mtDemoPl.atomAddr g_totalAtom.id = gTotalAddr := by decide
    have hl : g_totalAtom.size = 8 := rfl
    rw [ha, hl] at h; rw [h, ptsTo64_zero_of_ptsToBytes_replicate8 gTotalAddr (.own 1)]
  have hWorkStk : ownMtFrag (Extra := DemoExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gWorkerStackAddr 4096))) ⊢
      ptsToBytes (gWorkerStackTop - 32#64) (.own 1) (List.replicate 32 0#8) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := DemoExtra) (ePhnum := 5)
      hparse hload mtDemo_hdr_eq mtDemo_g_worker_stack_bss_ok
    have ha : mtDemoPl.atomAddr g_worker_stackAtom.id = gWorkerStackAddr := by decide
    have hl : g_worker_stackAtom.size = 4096 := rfl
    rw [ha, hl] at h; rw [h, workerStack_split_4096 gWorkerStackAddr 32 (by decide)]
    exact sep_elim_right
  refine (loadState_fullStateFragAtConc_extract (Extra := DemoExtra) .gib64 hvalid hbrk hload).trans ?_
  rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN]
  mt_start as ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hOut, ⟨hErr, ⟨hFs, ⟨hPoolLo, hPoolHi⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hMainStk); mt_splitl [hPoolHi]; · mt_exact hPoolHi
  · mt_intro hMStk
    mt_apply (entails_cut hLower); mt_splitl [hPoolLo]; · mt_exact hPoolLo
    · mt_intro hCarved
      dsimp only [mtDemoCarveIvs, List.map, sepBigMt]
      mt_cases hCarved as ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, ⟨h6, ⟨h7, ⟨h8, ⟨h9, ⟨h10, ⟨h11, ⟨h12, ⟨h13, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_frame
      mt_splitl [h0]; · mt_apply hUpperBuf; mt_exact h0
      mt_splitl [h1]; · mt_apply hSpinLock; mt_exact h1
      mt_splitl [h2]; · mt_apply hSpinUnlock; mt_exact h2
      mt_splitl [h3]; · mt_apply hLatchSignal; mt_exact h3
      mt_splitl [h4]; · mt_apply hLatchWait; mt_exact h4
      mt_splitl [h5]; · mt_apply hChildMain; mt_exact h5
      mt_splitl [h6]; · mt_apply hParentMain; mt_exact h6
      mt_splitl [h7]; · mt_apply hStart; mt_exact h7
      mt_splitl [h8]; · mt_apply hBufParent; mt_exact h8
      mt_splitl [h9]; · mt_apply hBufChild; mt_exact h9
      mt_splitl [h10]; · mt_apply hLock; mt_exact h10
      mt_splitl [h11]; · mt_apply hDone; mt_exact h11
      mt_splitl [h12]; · mt_apply hTotal; mt_exact h12
      mt_apply hWorkStk; mt_exact h13

/-! ## 9. `child_main` & `parent_main` Thread Specifications -/

/-- `child_main` (`0x10101e8`, 24 insns): uppercases `g_buf_child` via `SeqLift`, adds `'W'` (`87`)
    to `g_total` under `g_lock`, signals `g_done` with `latchPayload`, and exits via `SYS_exit(0)`. -/
private theorem child_main_spec
    {tid : Tid} {Nlock Nlatch : AtomSep.MtIris.Namespace} {γp γc γfirst : GName} {γl : CompiledLatchHandle}
    {rb : MachineRegs} {r : ExclRes}
    (htid : tid ≠ mainTid) (hsp16 : rb.sp.toNat % 16 = 0) (hsp32 : 32 ≤ rb.sp.toNat) :
    iprop(mtCpuLse ∗ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) ∗
          codeWords spinLockPc spinLockWords ∗
          codeWords spinUnlockPc spinUnlockWords ∗
          codeWords latchSignalPc latchSignalWords ∗
          codeWords childMainPc childMainWords ∗
          CompiledSpinLockInv Nlock gLockAddr (totalLockBody γp γc γfirst) ∗
          CompiledLatchInv Nlatch gDoneAddr γl (latchPayload γfirst) ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes gBufChildAddr (.own 1) initChildBufBytes ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) (List.replicate 32 0#8) ∗
          ghostHalf γc 0 ∗ LatchProducer γl) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) tid ⊤ childMainPc := by
  have hsp16' : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
  mt_start as ⟨#hLse, ⟨hUpCode, ⟨#hSL, ⟨#hSU, ⟨#hLS, ⟨#hCM, ⟨#hLock, ⟨#hLatch, ⟨#hErased,
    ⟨hRegs, ⟨hExcl, ⟨hBuf, ⟨hStk, ⟨hGc, hProd⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_child_prologue (rb := rb) (r := r)
    (F := iprop(ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) ∗
      ptsToBytes gBufChildAddr (.own 1) initChildBufBytes ∗
      ghostHalf γc 0 ∗ LatchProducer γl)) hsp16 hsp32)
  mt_frame
  mt_intro hRegs1 hExcl1 hF1
  mt_cases hF1 as ⟨hUpCode1, ⟨hBuf1, ⟨hGc1, hProd1⟩⟩⟩
  mt_steps 4; mt_norm
  let rbPreUp : MachineRegs :=
    { rb with sp := rb.sp - 32#64, x0 := gBufChildAddr, x1 := 8#64, x19 := gBufChildAddr }
  have hUpChild := wpStop_bl_upper_buf (Extra := DemoExtra) (stop := termStop mtDemoExitPhi)
    (tid := tid) (E := ⊤) (pc := childMainPc + 0x18#64) (bufAddr := gBufChildAddr)
    (blWord := 0x97ffffd6#32) (rb := rbPreUp) (bs := initChildBufBytes)
    (F := iprop(ghostHalf γc 0 ∗ LatchProducer γl))
    (by decide) (by decide) hsp16' rfl rfl (by decide)
  rw [map_asciiUpperByte_child] at hUpChild
  mt_apply hUpChild
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 6 rfl (by decide))
    mt_exact hCM
  · mt_frame
    mt_intro %rb1 %hrb1 hRegs2 hExcl2 hBuf2 hF2
    mt_cases hF2 as ⟨hGc2, hProd2⟩
    mt_steps 4; mt_norm
    let rbPreLock : MachineRegs :=
      { rb1 with x0 := gLockAddr, x20 := gLockAddr, x30 := childMainPc + 0x2c#64 }
    mt_apply (spin_lock_spec (N := Nlock) (l := gLockAddr) (R := totalLockBody γp γc γfirst)
      (rb := rbPreLock) (r := none) Nlock.sub_top rfl)
    mt_frame
    mt_intro hRegs3 hExcl3 hBody
    mt_apply (entails_cut (totalLockBody_child_open γp γc γfirst))
    mt_splitl [hGc2, hBody]; · mt_frame
    · mt_intro hOpen; mt_cases hOpen as ⟨%cur, ⟨hTot, hClose⟩⟩
      dsimp only [rbPreLock]; mt_norm; mt_step; mt_norm
      let rbPreLdrb : MachineRegs :=
        { rbPreLock with x8 := 0x1020000#64, x9 := 0#64 }
      mt_apply (wpStop_child_ldrb rbPreLdrb iprop(ptsTo64 gTotalAddr (.own 1) cur ∗
        (ptsTo64 gTotalAddr (.own 1) (cur + 87#64) -∗
          |==> (totalLockBody γp γc γfirst ∗ latchPayload γfirst)) ∗
        LatchProducer γl) hrb1.1)
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 12 rfl (by decide))
        mt_exact hCM
      · mt_frame
        mt_intro hRegs4 hExcl4 hF4
        mt_cases hF4 as ⟨hTot4, ⟨hClose4, hProd4⟩⟩
        mt_norm; mt_step; mt_norm
        let rbPreLdr : MachineRegs :=
          { rbPreLdrb with x0 := gLockAddr, x9 := 87#64 }
        mt_apply (wpStop_ldr64_off (pc := childMainPc + 0x38#64) (ea := gTotalAddr) (off := 0x308#64)
          (word := 0xf941850a#32) (v := cur) (rn := .x8) (rt := .x10) (dq := .own 1)
          (rb := rbPreLdr) (by decide) (by decide) (by decide) (by simp [rbPreLdr, rbPreLdrb, MachineRegs.readReg64, MachineRegs.readGpr]))
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 14 rfl (by decide))
          mt_exact hCM
        · mt_frame
          mt_intro hRegs5 hTot5
          mt_norm; mt_step; mt_norm
          let rbPreStr : MachineRegs :=
            { rbPreLdr with x9 := cur + 87#64, x10 := cur }
          mt_apply (wpStop_str64_off (pc := childMainPc + 0x40#64) (ea := gTotalAddr) (off := 0x308#64)
            (word := 0xf9018509#32) (old := cur) (rn := .x8) (rt := .x9)
            (rb := rbPreStr) (r := none) (by decide) (by decide) (by decide)
            (by simp [rbPreStr, rbPreLdr, rbPreLdrb, MachineRegs.readReg64, MachineRegs.readGpr]))
          mt_splitl []
          · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 16 rfl (by decide))
            mt_exact hCM
          · mt_frame
            mt_intro hRegs6 hExcl6 hTot6
            have hrt : rbPreStr.readReg64 .x9 = cur + 87#64 := by
              simp [rbPreStr, MachineRegs.readReg64, MachineRegs.readGpr]
            rw [hrt]
            mt_specialize hClose4 with hTot6
            mt_mod hClose4 as hClosed; mt_cases hClosed as ⟨hBody', hPay⟩
            mt_norm; mt_step; mt_norm
            let rbPreUnl : MachineRegs :=
              { rbPreStr with x30 := childMainPc + 0x48#64 }
            mt_apply (spin_unlock_spec (N := Nlock) (l := gLockAddr) (R := totalLockBody γp γc γfirst)
              (rb := rbPreUnl) (r := none) Nlock.sub_top rfl)
            mt_frame
            mt_intro hRegs7 hExcl7
            dsimp only [rbPreUnl]; mt_steps 3; mt_norm
            let rbPreSig : MachineRegs :=
              { rbPreUnl with x0 := gDoneAddr, x30 := childMainPc + 0x54#64 }
            mt_apply (latch_signal_spec (N := Nlatch) (flag := gDoneAddr) (γ := γl)
              (R := latchPayload γfirst) (rb := rbPreSig) (r := none) rfl Nlatch.sub_top rfl)
            mt_frame
            mt_intro %n hRegs8 hExcl8
            dsimp only [rbPreSig]; mt_steps 2; mt_norm
            let rbExit : MachineRegs :=
              { rbPreSig with x0 := 0#64, x1 := 129#64, x2 := 1#64, x8 := 93#64 }
            mt_apply (wpStop_exit_thread (prog := Program.pureMem) (tid := tid) (E := ⊤)
              (pc := childMainPc + 0x5c#64) (rb := rbExit) rfl (by decide) htid rfl)
            mt_splitl []
            · mt_apply (codeWords_lookup (pc := childMainPc) (ws := childMainWords) 23 rfl (by decide))
              mt_exact hCM
            · mt_frame

/-- `parent_main` (`0x1010248`, 24 insns): uppercases `g_buf_parent` via `SeqLift`, adds `'H'` (`72`)
    to `g_total` under `g_lock`, waits on `g_done`, reads `g_total = 159`, and calls `SYS_exit_group(159)`. -/
private theorem parent_main_spec
    {Nlock Nlatch : AtomSep.MtIris.Namespace} {γp γc γfirst : GName} {γl : CompiledLatchHandle}
    {rb : MachineRegs} {r : ExclRes} {entries : FsPath → Option FsEntry}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp32 : 32 ≤ rb.sp.toNat) :
    iprop(mtCpuLse ∗ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) ∗
          codeWords spinLockPc spinLockWords ∗
          codeWords spinUnlockPc spinUnlockWords ∗
          codeWords latchWaitPc latchWaitWords ∗
          codeWords parentMainPc parentMainWords ∗
          CompiledSpinLockInv Nlock gLockAddr (totalLockBody γp γc γfirst) ∗
          CompiledLatchInv Nlatch gDoneAddr γl (latchPayload γfirst) ∗
          multiThreaded ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          ptsToBytes gBufParentAddr (.own 1) initParentBufBytes ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) (List.replicate 32 0#8) ∗
          ghostHalf γp 0 ∗ LatchConsumer γl ∗
          ownMtFrag (atTid mainTid (fragStdout [])) ∗
          ownMtFrag (atTid mainTid (fragStderr [])) ∗
          ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries))) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ parentMainPc := by
  have hsp16' : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
  mt_start as ⟨#hLse, ⟨hUpCode, ⟨#hSL, ⟨#hSU, ⟨#hLW, ⟨#hPM, ⟨#hLock, ⟨#hLatch, ⟨#hMt, ⟨#hErased,
    ⟨hRegs, ⟨hExcl, ⟨hBuf, ⟨hStk, ⟨hGp, ⟨hCons, ⟨hOut, ⟨hErr, hFs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_parent_prologue (rb := rb) (r := r)
    (F := iprop(ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) ∗
      ptsToBytes gBufParentAddr (.own 1) initParentBufBytes ∗
      ghostHalf γp 0 ∗ LatchConsumer γl ∗
      ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
      ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))) hsp16 hsp32)
  mt_frame
  mt_intro hRegs1 hExcl1 hF1
  mt_cases hF1 as ⟨hUpCode1, ⟨hBuf1, ⟨hGp1, ⟨hCons1, ⟨hOut1, ⟨hErr1, hFs1⟩⟩⟩⟩⟩⟩
  mt_steps 4; mt_norm
  let rbPreUp : MachineRegs :=
    { rb with sp := rb.sp - 32#64, x0 := gBufParentAddr, x1 := 8#64, x19 := gBufParentAddr }
  have hUpParent := wpStop_bl_upper_buf (Extra := DemoExtra) (stop := termStop mtDemoExitPhi)
    (tid := mainTid) (E := ⊤) (pc := parentMainPc + 0x18#64) (bufAddr := gBufParentAddr)
    (blWord := 0x97ffffbe#32) (rb := rbPreUp) (bs := initParentBufBytes)
    (F := iprop(ghostHalf γp 0 ∗ LatchConsumer γl ∗
      ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
      ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries))))
    (by decide) (by decide) hsp16' rfl rfl (by decide)
  rw [map_asciiUpperByte_parent] at hUpParent
  mt_apply hUpParent
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 6 rfl (by decide))
    mt_exact hPM
  · mt_frame
    mt_intro %rb1 %hrb1 hRegs2 hExcl2 hBuf2 hF2
    mt_cases hF2 as ⟨hGp2, ⟨hCons2, ⟨hOut2, ⟨hErr2, hFs2⟩⟩⟩⟩
    mt_steps 4; mt_norm
    let rbPreLock : MachineRegs :=
      { rb1 with x0 := gLockAddr, x20 := gLockAddr, x30 := parentMainPc + 0x2c#64 }
    mt_apply (spin_lock_spec (N := Nlock) (l := gLockAddr) (R := totalLockBody γp γc γfirst)
      (rb := rbPreLock) (r := none) Nlock.sub_top rfl)
    mt_frame
    mt_intro hRegs3 hExcl3 hBody
    mt_apply (entails_cut (totalLockBody_parent_open γp γc γfirst))
    mt_splitl [hGp2, hBody]; · mt_frame
    · mt_intro hOpen; mt_cases hOpen as ⟨%cur, ⟨hTot, hClose⟩⟩
      dsimp only [rbPreLock]; mt_norm; mt_step; mt_norm
      let rbPreLdrb : MachineRegs :=
        { rbPreLock with x8 := 1#64, x9 := 0#64, x21 := 0x1020000#64 }
      mt_apply (wpStop_parent_ldrb rbPreLdrb iprop(ptsTo64 gTotalAddr (.own 1) cur ∗
        (ptsTo64 gTotalAddr (.own 1) (cur + 72#64) -∗
          |==> (totalLockBody γp γc γfirst ∗
            (ptsTo64 gTotalAddr (.own 1) 159#64 ∨ shot γfirst 0#64))) ∗
        LatchConsumer γl ∗
        ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries))) hrb1.1)
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 12 rfl (by decide))
        mt_exact hPM
      · mt_frame
        mt_intro hRegs4 hExcl4 hF4
        mt_cases hF4 as ⟨hTot4, ⟨hClose4, ⟨hCons4, ⟨hOut4, ⟨hErr4, hFs4⟩⟩⟩⟩⟩
        mt_norm; mt_step; mt_norm
        let rbPreLdr : MachineRegs :=
          { rbPreLdrb with x0 := gLockAddr, x8 := 72#64 }
        mt_apply (wpStop_ldr64_off (pc := parentMainPc + 0x38#64) (ea := gTotalAddr) (off := 0x308#64)
          (word := 0xf94186a9#32) (v := cur) (rn := .x21) (rt := .x9) (dq := .own 1)
          (rb := rbPreLdr) (by decide) (by decide) (by decide)
          (by simp [rbPreLdr, rbPreLdrb, MachineRegs.readReg64, MachineRegs.readGpr]))
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 14 rfl (by decide))
          mt_exact hPM
        · mt_frame
          mt_intro hRegs5 hTot5
          mt_norm; mt_step; mt_norm
          let rbPreStr : MachineRegs :=
            { rbPreLdr with x8 := cur + 72#64, x9 := cur }
          mt_apply (wpStop_str64_off (pc := parentMainPc + 0x40#64) (ea := gTotalAddr) (off := 0x308#64)
            (word := 0xf90186a8#32) (old := cur) (rn := .x21) (rt := .x8)
            (rb := rbPreStr) (r := none) (by decide) (by decide) (by decide)
            (by simp [rbPreStr, rbPreLdr, rbPreLdrb, MachineRegs.readReg64, MachineRegs.readGpr]))
          mt_splitl []
          · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 16 rfl (by decide))
            mt_exact hPM
          · mt_frame
            mt_intro hRegs6 hExcl6 hTot6
            have hrt : rbPreStr.readReg64 .x8 = cur + 72#64 := by
              simp [rbPreStr, MachineRegs.readReg64, MachineRegs.readGpr]
            rw [hrt]
            mt_specialize hClose4 with hTot6
            mt_mod hClose4 as hClosed; mt_cases hClosed as ⟨hBody', hPWit⟩
            mt_norm; mt_step; mt_norm
            let rbPreUnl : MachineRegs :=
              { rbPreStr with x30 := parentMainPc + 0x48#64 }
            mt_apply (spin_unlock_spec (N := Nlock) (l := gLockAddr) (R := totalLockBody γp γc γfirst)
              (rb := rbPreUnl) (r := none) Nlock.sub_top rfl)
            mt_frame
            mt_intro hRegs7 _
            dsimp only [rbPreUnl]; mt_steps 2; mt_step with hLcW; mt_norm
            let rbPreWait : MachineRegs :=
              { rbPreUnl with x0 := gDoneAddr, x30 := parentMainPc + 0x54#64 }
            mt_apply (latch_wait_spec (N := Nlatch) (flag := gDoneAddr) (γ := γl)
              (R := latchPayload γfirst) (rb := rbPreWait) rfl Nlatch.sub_top rfl)
            mt_frame
            mt_intro %rbW %hrbW hRegs8 hPay
            dsimp only [rbPreWait]
            mt_apply (entails_cut (parent_post_latch_total γfirst))
            mt_splitl [hPWit, hPay]; · mt_frame
            · mt_intro hTot159
              mt_apply (wpStop_ldr64_off (pc := parentMainPc + 0x54#64) (ea := gTotalAddr) (off := 0x308#64)
                (word := 0xf94186a0#32) (v := 159#64) (rn := .x21) (rt := .x0) (dq := .own 1)
                (rb := rbW) (by decide) (by decide) (by decide)
                (by simp [hrbW.2.2.2, rbPreWait, rbPreUnl, rbPreStr, rbPreLdr, rbPreLdrb,
                  MachineRegs.readReg64, MachineRegs.readGpr]))
              mt_splitl []
              · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 21 rfl (by decide))
                mt_exact hPM
              · mt_frame
                mt_intro hRegs9 _
                mt_norm; mt_step; mt_norm
                let rbExit : MachineRegs := { rbW with x0 := 159#64, x8 := 94#64 }
                mt_apply (wpStop_exit_group_multi (prog := Program.pureMem) (Φ_exit := mtDemoExitPhi)
                  (tid := mainTid) (E := ⊤) (pc := parentMainPc + 0x5c#64) (rb := rbExit)
                  (outBytes := []) (errBytes := []) (dq := .own 1) (entries := entries)
                  rfl (by decide) rfl
                  (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inl (show (159#64 &&& 0xff#64) = 159#64 by decide)⟩))
                mt_splitl []
                · mt_apply (codeWords_lookup (pc := parentMainPc) (ws := parentMainWords) 23 rfl (by decide))
                  mt_exact hPM
                · mt_frame

/-! ## 10. `_start` Entry Point & End-to-End `ElfPartialRunsTo` Wiring -/

/-- `_start` (`0x10102a8`, 17 insns): invokes `SYS_clone(0x50f00, gWorkerStackTop, 0, 0, 0)`,
    dispatches child (`tid = 2`) to `child_main` and parent (`tid = 1`) to `parent_main` (or
    `SYS_exit_group(1)` if `SYS_clone` returns `-EAGAIN`/`-ENOMEM`). -/
private theorem start_spec
    {Nlock Nlatch : AtomSep.MtIris.Namespace} {γp γc γfirst : GName} {γl : CompiledLatchHandle}
    {sp0 : BitVec 64} {entries : FsPath → Option FsEntry}
    (hsp16 : sp0.toNat % 16 = 0) (hsp32 : 32 ≤ sp0.toNat) :
    iprop(mtCpuLse ∗ ownMtFrag (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) ∗
          codeWords spinLockPc spinLockWords ∗
          codeWords spinUnlockPc spinUnlockWords ∗
          codeWords latchSignalPc latchSignalWords ∗
          codeWords latchWaitPc latchWaitWords ∗
          codeWords childMainPc childMainWords ∗
          codeWords parentMainPc parentMainWords ∗
          codeWords startPc startWords ∗
          CompiledSpinLockInv Nlock gLockAddr (totalLockBody γp γc γfirst) ∗
          CompiledLatchInv Nlatch gDoneAddr γl (latchPayload γfirst) ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid (elfInitMachineRegs sp0) ∗
          exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ownMtFrag (atTid mainTid (fragStdout [])) ∗
          ownMtFrag (atTid mainTid (fragStderr [])) ∗
          ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)) ∗
          ptsToBytes gBufParentAddr (.own 1) initParentBufBytes ∗
          ptsToBytes gBufChildAddr (.own 1) initChildBufBytes ∗
          ptsToBytes (gWorkerStackTop - 32#64) (.own 1) (List.replicate 32 0#8) ∗
          ptsToBytes (sp0 - 32#64) (.own 1) (List.replicate 32 0#8) ∗
          ghostHalf γp 0 ∗ ghostHalf γc 0 ∗
          LatchProducer γl ∗ LatchConsumer γl) ⊢
      wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ startPc := by
  haveI : Iris.ORA.CoreId (atTid mainTid (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice)) := by
    refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_)⟩
    · funext t
      change Iris.ORA.core (if t == mainTid then toThreadCpu (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice) else {}) =
        if t == mainTid then toThreadCpu (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice) else {}
      split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
    · refine AtomSep.LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
      change Iris.ORA.core ((AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice).codeMem a) =
        (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice).codeMem a
      cases (AtomSep.fragCodeAt upperBufPc mtDemoUpperBufSlice).codeMem a <;> rfl
  mt_start as ⟨#hLse, ⟨#hUpCode, ⟨#hSL, ⟨#hSU, ⟨#hLS, ⟨#hLW, ⟨#hCM, ⟨#hPM, ⟨#hStart,
    ⟨#hLock, ⟨#hLatch, ⟨#hErased, ⟨hSingle, ⟨hRegs, ⟨hExcl, ⟨hTp, ⟨hSas, ⟨hSm,
    ⟨hOut, ⟨hErr, ⟨hFs, ⟨hBufP, ⟨hBufC, ⟨hWorkStk, ⟨hMainStk, ⟨hGpOut, ⟨hGcOut, ⟨hProd, hCons⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let rb0 : MachineRegs := elfInitMachineRegs sp0
  -- Steps 0..3: `mov x0,#0xf00; movk x0,#5,lsl#16; nop; adr x1,g_worker_stack`
  mt_step; mt_norm; mt_step; mt_norm; mt_step; mt_norm; mt_step; mt_norm
  -- Step 4: `add x1, x1, #0x1, lsl #12` (`0x91400421#32`)
  have hevAdd : evalPureWord? (startPc + 0x10#64) 0x91400421#32
      { rb0 with x0 := 0x50f00#64, x1 := gWorkerStackAddr } =
      some (startPc + 0x14#64, { rb0 with x0 := 0x50f00#64, x1 := gWorkerStackTop }) := by
    have hdec : Arm64.decode 0x91400421#32 =
        some (.addSubImm .W64 .ADD .x1 .x1 1#12 true) := by decide
    dsimp only [evalPureWord?]; rw [hdec]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      rb0, startPc, gWorkerStackAddr, gWorkerStackTop]
  have hStepAdd :
      iprop(codeWord (Extra := DemoExtra) (startPc + 0x10#64) 0x91400421#32 ∗
            erasedTrace ∗
            regsOwnAt mainTid { rb0 with x0 := 0x50f00#64, x1 := gWorkerStackAddr } ∗
            (regsOwnAt mainTid { rb0 with x0 := 0x50f00#64, x1 := gWorkerStackTop } -∗
              wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (startPc + 0x14#64))) ⊢
        wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (startPc + 0x10#64) :=
    wpStop_step_run_lc (wpOneStep_evalPureWord (by decide) hevAdd)
      (R := iprop(regsOwnAt mainTid { rb0 with x0 := 0x50f00#64, x1 := gWorkerStackTop } -∗
        wpStop Program.pureMem (termStop mtDemoExitPhi) mainTid ⊤ (startPc + 0x14#64)))
      (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame)
      (by mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK)
  mt_apply hStepAdd
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := startPc) (ws := startWords) 4 rfl (by decide))
    mt_exact hStart
  · mt_frame; mt_intro hRegs; mt_norm
    -- Steps 5..8: `mov x2,#0; mov x3,#0; mov x4,#0; mov x8,#220`
    mt_step; mt_norm; mt_step; mt_norm; mt_step; mt_norm; mt_step; mt_norm
    let rbClone : MachineRegs := { rb0 with x0 := 0x50f00#64, x1 := gWorkerStackTop, x2 := 0#64, x3 := 0#64, x4 := 0#64, x8 := 220#64 }
    mt_apply (wpStop_clone_first_sysvsem (prog := Program.pureMem) (tid := mainTid)
      (E := ⊤) (pc := startPc + 0x24#64) (rb := rbClone)
      (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64) rfl (by decide) rfl rfl)
    mt_splitl []
    · mt_apply (codeWords_lookup (pc := startPc) (ws := startWords) 9 rfl (by decide))
      mt_exact hStart
    · mt_frame
      mt_splitl [hBufC, hWorkStk, hGcOut, hProd]
      · -- Worker thread (`2 ≤ childTid`): `cbnz x0` (fallthrough) -> `b child_main` -> `child_main_spec`
        mt_intro %childTid %hChildLo ⟨#hMt, ⟨hWR, ⟨_, ⟨_, ⟨_, ⟨_, hWEx⟩⟩⟩⟩⟩⟩
        mt_norm; mt_step; mt_norm; mt_step; mt_norm
        let rbChild : MachineRegs := { rbClone with x0 := 0#64, sp := gWorkerStackTop }
        have hChildSp16 : rbChild.sp.toNat % 16 = 0 := by
          change gWorkerStackTop.toNat % 16 = 0; decide
        have hChildSp32 : 32 ≤ rbChild.sp.toNat := by
          change 32 ≤ gWorkerStackTop.toNat; decide
        have hChildStkAddr : rbChild.sp - 32#64 = 16913136#64 := by
          change gWorkerStackTop - 32#64 = 16913136#64; decide
        have hChildRegsEq :
            ({ x1 := rbClone.x1, x8 := rbClone.x8,
               sp := if rbClone.x1 = 0#64 then rbClone.sp else rbClone.x1 } : MachineRegs) = rbChild := by
          simp [rbChild, rbClone, rb0, gWorkerStackTop]
        have hWStk : (List.replicate 32 (0#8 : BitVec 8)) =
            [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
             0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
        rw [← hWStk, hChildRegsEq]
        mt_apply (child_main_spec (tid := childTid) (Nlock := Nlock) (Nlatch := Nlatch)
          (γp := γp) (γc := γc) (γfirst := γfirst) (γl := γl)
          (rb := rbChild) (r := none) (by dsimp only [Arm64.Process.Tid, mainTid] at hChildLo ⊢; omega) hChildSp16 hChildSp32)
        rw [hChildStkAddr]
        mt_frame
      · -- Parent thread (`tid = 1`): success (`2 ≤ retTid < PID_MAX_LIMIT`) vs failure (`-EAGAIN`/`-ENOMEM`)
        mt_intro ⟨_, ⟨_, ⟨_, ⟨_, hBranch⟩⟩⟩⟩
        mt_cases hBranch as (⟨%retTid, ⟨%hret, ⟨#hMt, hPR⟩⟩⟩ | ⟨%err, ⟨%herr, ⟨hSingle', hPR⟩⟩⟩)
        · -- Success: `cbnz` (taken) -> `tbnz x0,#63` (fallthrough) -> `b parent_main`
          mt_norm
          have hRetNz : (BitVec.ofNat 64 retTid == 0#64) = false := by
            refine beq_eq_false_iff_ne.mpr fun h => ?_
            have hnat := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at hnat
            have ⟨hlo, hhi⟩ := hret
            dsimp only [Arm64.Process.Tid] at hlo hhi
            unfold Arm64.Process.PID_MAX_LIMIT at hhi
            rw [Nat.mod_eq_of_lt (by omega)] at hnat
            omega
          have hRetPos : (BitVec.ofNat 64 retTid).getLsbD 63 = false := by
            rw [BitVec.getLsbD_ofNat]
            have hhi := hret.2
            dsimp only [Arm64.Process.Tid] at hhi
            unfold Arm64.Process.PID_MAX_LIMIT at hhi
            have hlt : (retTid : Nat) < 2 ^ 63 := Nat.lt_trans hhi (by decide)
            simp [Nat.testBit_lt_two_pow hlt]
          let rbParent : MachineRegs := { rbClone with x0 := BitVec.ofNat 64 retTid }
          have hevalCbnz : evalPureWord? (startPc + 0x28#64) 0xb5000040#32 rbParent =
              some (startPc + 0x30#64, rbParent) := by
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0xb5000040#32 = some (.cbz .W64 true .x0 8#64) by decide]
            dsimp only [rbParent, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg,
              MachineRegs.readReg64, MachineRegs.readGpr]
            change some (if ((BitVec.ofNat 64 retTid == 0#64) != true) = true then _ else _, _) = _
            rw [hRetNz]; rfl
          have hevalTbnz : evalPureWord? (startPc + 0x30#64) 0xb7f80040#32 rbParent =
              some (startPc + 0x34#64, rbParent) := by
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0xb7f80040#32 = some (.tbz .W64 true .x0 63 8#64) by decide]
            dsimp only [rbParent, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64,
              MachineRegs.readGpr]
            change some (if ((BitVec.ofNat 64 retTid).getLsbD 63 == true) = true then _ else _, _) = _
            rw [hRetPos]; rfl
          mt_step using hevalCbnz; mt_norm; mt_step using hevalTbnz; mt_norm; mt_step; mt_norm
          have hMStk : (List.replicate 32 (0#8 : BitVec 8)) =
              [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
               0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
          rw [← hMStk]
          mt_apply (parent_main_spec (Nlock := Nlock) (Nlatch := Nlatch)
            (γp := γp) (γc := γc) (γfirst := γfirst) (γl := γl)
            (rb := rbParent) (r := none) (entries := entries) hsp16 hsp32)
          rw [show rbParent.sp = sp0 from rfl]
          mt_frame
        · -- Clone error (`-EAGAIN` / `-ENOMEM`): `cbnz` -> `tbnz` -> `SYS_exit_group(1)`
          rcases herr with rfl | rfl <;> (
            mt_norm; mt_step; mt_norm; mt_step; mt_norm; mt_steps 2; mt_norm
            mt_apply (wpStop_exit_group_single (prog := Program.pureMem)
              (Φ_exit := mtDemoExitPhi) (tid := mainTid) (E := ⊤)
              (pc := startPc + 0x40#64)
              (rb := { rbClone with x0 := 1#64, x8 := 94#64 })
              (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1)
              (entries := entries) rfl (by decide) rfl
              (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inr (show (1#64 &&& 0xff#64) = 1#64 by decide)⟩))
            mt_splitl []
            · mt_apply (codeWords_lookup (pc := startPc) (ws := startWords) 16 rfl (by decide))
              mt_exact hStart
            · mt_frame)

/-- **Main Theorem**: End-to-end whole-binary `ElfPartialRunsTo` proof for the real compiled
    multi-threaded AArch64 C ELF `CompiledMtDemo/mt_demo.elf` (`2,272` bytes, `101` machine
    instructions across 8 functions, zero external hooks).

    For every `inputs.Valid`, every execution either:
    - spawns the worker thread via `SYS_clone(0x50f00)`, uppercases `g_buf_parent` (`"hello!12"`)
      and `g_buf_child` (`"world?34"`) concurrently via the sequential `upper_buf` proof lifted
      through `SeqLift`, accumulates `'H' + 'W' = 72 + 87 = 159` into `g_total` under `g_lock`,
      synchronizes through the futex latch `g_done`, and exits cleanly with `exitCode = 159#64`; or
    - exits cleanly with `exitCode = 1#64` if `SYS_clone` returns `-EAGAIN` / `-ENOMEM`. -/
public theorem mtDemo_elf_partialRunsTo :
    Arm64.Process.ElfPartialRunsTo mtDemoElfBytes
      (fun i => i.Valid)
      (fun _ o => mtDemoOutcomePost o)
      (oom := fun _ _ => False)
      (cpuPre := fun c => c.Valid ∧ c.lse = true) := by
  obtain ⟨img, hparse, hentry, hbrk⟩ := mtDemo_parse_ok
  refine mt_elf_partial_adequacy_loadState_at_cpu (Extra := DemoExtra) .gib64
    (fun c => c.Valid ∧ c.lse = true) hparse hbrk (fun _ h => h)
    fun cpu inputs s0 hcpu hvalid _haux hload => ?_
  rw [hentry]; simp only [and_true]
  obtain ⟨_, _, _, hsp16, hstkCap, _, _, _, _, _, _, _⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have hsp32 : 32 ≤ s0.sp.toNat := by omega
  have hCarve := mtDemo_carve_initial hparse hvalid hbrk hload
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hErased, hExcl⟩⟩⟩⟩
  mt_apply (entails_cut (mtCpuLse_of_profile (Extra := DemoExtra) hcpu.2))
  mt_splitl []; · mt_exact hCpu
  · mt_intro #hLse
    mt_apply (entails_cut hCarve); mt_splitl [hFull]; · mt_exact hFull
    · mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hOut, ⟨hErr, ⟨hFs,
        ⟨hUpCode, ⟨#hSL, ⟨#hSU, ⟨#hLS, ⟨#hLW, ⟨#hCM, ⟨#hPM, ⟨#hStart,
        ⟨hBufP, ⟨hBufC, ⟨hLockPt, ⟨hDonePt, ⟨hTotalPt, ⟨hWorkStk, hMainStk⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (ghostHalf_alloc (Extra := DemoExtra) (0 : Nat)))
      mt_splitl []; · mt_frame
      · mt_intro hAP; mt_mod hAP as hP0; mt_cases hP0 as ⟨%γp, ⟨hGpIn, hGpOut⟩⟩
        mt_apply (entails_cut (ghostHalf_alloc (Extra := DemoExtra) (0 : Nat)))
        mt_splitl []; · mt_frame
        · mt_intro hAC; mt_mod hAC as hC0; mt_cases hC0 as ⟨%γc, ⟨hGcIn, hGcOut⟩⟩
          mt_apply (entails_cut (pending_alloc (Extra := DemoExtra) (α := BitVec 64)))
          mt_splitl []; · mt_frame
          · mt_intro hAFi; mt_mod hAFi as hFi0; mt_cases hFi0 as ⟨%γfirst, hPend⟩
            let Nlock : AtomSep.MtIris.Namespace := nsLeft nsRoot
            let Nlatch : AtomSep.MtIris.Namespace := nsRight nsRoot
            mt_apply (entails_cut (compiledSpinLock_alloc (Extra := DemoExtra) Nlock ⊤
              (l := gLockAddr) (totalLockBody γp γc γfirst) (by decide)))
            mt_splitl [hLockPt, hTotalPt, hGpIn, hGcIn, hPend]
            · mt_frame; dsimp only [totalLockBody]; mt_exists 0, 0
              mt_splitl []; · mt_pure; exact ⟨Or.inl rfl, Or.inl rfl⟩
              · simp only [_root_.true_and, ↓reduceIte]; mt_frame
            · mt_intro hAL; mt_mod hAL as hLock0; mt_cases hLock0 as #hLock
              mt_apply (entails_cut (compiledLatch_alloc (Extra := DemoExtra) Nlatch ⊤
                (flag := gDoneAddr) (latchPayload γfirst) (by decide) (by decide)))
              mt_splitl [hDonePt]; · mt_exact hDonePt
              · mt_intro hAD; mt_mod hAD as hLatch0
                mt_cases hLatch0 as ⟨%γl, ⟨#hLatch, ⟨hProd, hCons⟩⟩⟩
                mt_modintro
                mt_apply (start_spec (Nlock := Nlock) (Nlatch := Nlatch)
                  (γp := γp) (γc := γc) (γfirst := γfirst) (γl := γl)
                  (sp0 := s0.sp) (entries := (initFsState inputs).entries) hsp16 hsp32)
                mt_frame

end ProofLib.Arm64.Testing.Concurrency
