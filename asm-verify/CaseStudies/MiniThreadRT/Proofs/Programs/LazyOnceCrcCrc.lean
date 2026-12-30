/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcHelpers

import Iris.BI.DerivedLaws

/-!
# Program-Level Specifications for `init_crc_table`, `crc32_table_update`, and `crc_worker`

Proved completely parametrically over an abstract `rt : MiniThreadRTIface Extra lazyOnceCrcAddrs`
without importing any concrete runtime implementation or generated atom files.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Linked Addresses, Runtime Address Table & Program Machine Words -/

public abbrev readStdinPc       : BitVec 64 := 0x10101d8#64
public abbrev startPc           : BitVec 64 := 0x1010214#64
public abbrev mtCrc32UpdatePc   : BitVec 64 := 0x1010224#64
public abbrev mtWgInitPc        : BitVec 64 := 0x101026c#64
public abbrev mtWgAddPc         : BitVec 64 := 0x1010274#64
public abbrev mtWgDonePc        : BitVec 64 := 0x101027c#64
public abbrev mtWgWaitPc        : BitVec 64 := 0x10102a0#64
public abbrev mtOnceInitPc      : BitVec 64 := 0x10102cc#64
public abbrev mtOnceCallPc      : BitVec 64 := 0x10102d4#64
public abbrev mtSpawnPc         : BitVec 64 := 0x101034c#64

public abbrev initCrcTablePc     : BitVec 64 := 0x1010394#64
public abbrev crc32TableUpdatePc : BitVec 64 := 0x10103d8#64
public abbrev crcWorkerPc        : BitVec 64 := 0x101040c#64
public abbrev cMainPc            : BitVec 64 := 0x1010458#64

public abbrev gCrcTblAddr  : BitVec 64 := 0x1020580#64
public abbrev gOnceAddr    : BitVec 64 := 0x1020980#64
public abbrev gPartCrcAddr : BitVec 64 := 0x1020984#64
public abbrev gWgAddr      : BitVec 64 := 0x1020994#64
public abbrev gDataAddr    : BitVec 64 := 0x1020998#64
public abbrev gArgsAddr    : BitVec 64 := 0x1030998#64
public abbrev gStacksAddr  : BitVec 64 := 0x1030a00#64

public abbrev lazyOnceCrcAddrs : MtRuntimeAddrs :=
  { startAddr          := startPc
    cMainAddr          := cMainPc
    readStdinLimitAddr := readStdinPc
    spawnAddr          := mtSpawnPc
    crc32UpdateAddr    := some mtCrc32UpdatePc
    wgInitAddr         := some mtWgInitPc
    wgAddAddr          := some mtWgAddPc
    wgDoneAddr         := some mtWgDonePc
    wgWaitAddr         := some mtWgWaitPc
    onceInitAddr       := some mtOnceInitPc
    onceCallAddr       := some mtOnceCallPc }

public abbrev initCrcTableWords : List (BitVec 32) :=
  [ 0x52906409#32, 0xaa1f03e8#32, 0xd503201f#32, 0x10080f0a#32,
    0x72bdb709#32, 0x5280010b#32, 0x2a0803ec#32, 0x1300018d#32,
    0x7100056b#32, 0x0a0901ad#32, 0x4a4c05ac#32, 0x54ffff81#32,
    0xb828794c#32, 0x91000508#32, 0xf104011f#32, 0x54fffec1#32,
    0xd65f03c0#32 ]

public abbrev crc32TableUpdateWords : List (BitVec 32) :=
  [ 0xb4000182#32, 0x2a2003e8#32, 0xd503201f#32, 0x10080ce9#32,
    0x3840142a#32, 0xf1000442#32, 0x4a08014a#32, 0x92401d4a#32,
    0xb86a792a#32, 0x4a482148#32, 0x54ffff41#32, 0x2a2803e0#32,
    0xd65f03c0#32 ]

public abbrev crcWorkerWords : List (BitVec 32) :=
  [ 0xa9bf4ffe#32, 0xaa0003f3#32, 0xd503201f#32, 0x10082b40#32,
    0xd503201f#32, 0x10fffba1#32, 0x97ffffac#32, 0xa9408a61#32,
    0x2a1f03e0#32, 0x97ffffea#32, 0xf9400269#32, 0xd503201f#32,
    0x10082a4a#32, 0x2a0003e8#32, 0xd503201f#32, 0x10082a60#32,
    0xb8297948#32, 0xa8c14ffe#32, 0x17ffff8a#32 ]

public abbrev N_once : AtomSep.MtIris.Namespace := nsLeft nsRoot
public abbrev N_wg   : AtomSep.MtIris.Namespace := nsRight nsRoot

/-! ## 2. Persistent Read-Only CRC32 Table & Chunk Helpers -/

/-- Persistent read-only ownership of all 256 entries of `g_crc_tbl`, published via `OnceCell`. -/
@[expose] public def crcTableRO {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(∀ i : Fin 256,
    ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * i.val)) .discard
      (crc32TableEntry (BitVec.ofNat 8 i.val)))

public instance instPersistentCrcTableRO {Extra : Nat → Iris.GFunctor} :
    Persistent (crcTableRO (Extra := Extra)) := by
  unfold crcTableRO; infer_instance

/-- Chunk start offset `(w * len) / workers`. -/
@[expose] public def chunkStart (len workers w : Nat) : Nat := (w * len) / workers
/-- Chunk end offset `((w + 1) * len) / workers`. -/
@[expose] public def chunkEnd (len workers w : Nat) : Nat := ((w + 1) * len) / workers
/-- Chunk length `chunkEnd - chunkStart`. -/
@[expose] public def chunkLen (len workers w : Nat) : Nat :=
  chunkEnd len workers w - chunkStart len workers w
/-- Byte slice assigned to worker `w`. -/
@[expose] public def workerChunk (bs : List (BitVec 8)) (workers w : Nat) : List (BitVec 8) :=
  (bs.drop (chunkStart bs.length workers w)).take (chunkLen bs.length workers w)

public theorem chunkStart_le_chunkEnd (len workers w : Nat) :
    chunkStart len workers w ≤ chunkEnd len workers w :=
  Nat.div_le_div_right (Nat.mul_le_mul_right len (Nat.le_succ w))

public theorem chunkEnd_le_len (len workers w : Nat) (hw : w < workers) :
    chunkEnd len workers w ≤ len := by
  unfold chunkEnd
  have h1 : (w + 1) * len ≤ workers * len := Nat.mul_le_mul_right len (by omega)
  have h2 : ((w + 1) * len) / workers ≤ (workers * len) / workers := Nat.div_le_div_right h1
  rwa [Nat.mul_div_cancel_left len (by omega)] at h2

public theorem workerChunk_length (bs : List (BitVec 8)) (workers w : Nat) (hw : w < workers) :
    (workerChunk bs workers w).length = chunkLen bs.length workers w := by
  have h1 := chunkStart_le_chunkEnd bs.length workers w
  have h2 := chunkEnd_le_len bs.length workers w hw
  unfold workerChunk chunkLen; simp only [List.length_take, List.length_drop]; omega

/-! ## 3. Local Pure-Step & Decode Helpers -/

local macro "mt_fetch " h:ident ", " base:term ", " ws:term ", " idx:num ", " addr:term ", " w:ident : tactic =>
  `(tactic| (
    mt_apply (entails_cut (codeWords_lookup (pc := $base) (ws := $ws) (addr := $addr) $idx (by rfl) (by decide)))
    mt_splitl []; (focus mt_exact $h); mt_intro #$w))

public theorem pure_emp {Extra : Nat → Iris.GFunctor} {φ : Prop} (h : φ) :
    (iprop(emp) : MtIPropFor Extra) ⊢ ⌜φ⌝ := pure_intro h

public theorem wpStop_step_run_ipm {Extra : Nat → Iris.GFunctor}
    {prog : Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    iprop(A ∗ (B -∗ wpStop prog stop tid E pc')) ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc hstep .rfl (by mt_start as ⟨_, ⟨hB, hK⟩⟩; mt_apply hK; mt_exact hB)

public theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem evalBitfield_sbfx01 (dst : BitVec 64) (c : BitVec 32) :
    Arm64.evalBitfield .W32 .SBFM dst (c.zeroExtend 64) 0 0 =
      (0#32 - (c &&& 1#32)).zeroExtend 64 := by
  have htr : ((c.zeroExtend 64).truncate 32).zeroExtend 64 = c.zeroExtend 64 := by
    rw [trunc32_zext64]
  simp only [Arm64.evalBitfield, AsmCore.evalBitfield, htr]
  change (let res64 : BitVec 64 :=
      ((c.zeroExtend 64 >>> 0) &&& 1#64) |||
        ((if (c.zeroExtend 64).getLsbD 0 then 0xffffffffffffffff#64 else 0#64) &&& ~~~1#64)
      (res64.truncate 32).zeroExtend 64) = (0#32 - (c &&& 1#32)).zeroExtend 64
  dsimp only
  congr 1
  have hlsb : (c.zeroExtend 64).getLsbD 0 = c[0] := by simp [BitVec.zeroExtend]
  rw [hlsb]
  have hbit1_32 : ∀ i : Nat, i ≠ 0 → (1#32 : BitVec 32).getLsbD i = false := by
    intro i hi0
    simp only [BitVec.getLsbD_ofNat]
    have : Nat.testBit 1 i = false := Nat.testBit_lt_two_pow (by
      have : 2 ≤ 2 ^ i := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      omega)
    simp [this]
  have hbit1_64 : ∀ i : Nat, i ≠ 0 → (1#64 : BitVec 64).getLsbD i = false := by
    intro i hi0
    simp only [BitVec.getLsbD_ofNat]
    have : Nat.testBit 1 i = false := Nat.testBit_lt_two_pow (by
      have : 2 ≤ 2 ^ i := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      omega)
    simp [this]
  cases hc : c[0]
  · have h1 : c &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [hc]
      · simp [hbit1_32 i h0]
    have h2 : (c.zeroExtend 64 >>> 0) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [BitVec.zeroExtend, hc]
      · simp [hbit1_64 i h0]
    rw [h1, h2]; decide
  · have h1 : c &&& 1#32 = 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [hc]
      · simp [hbit1_32 i h0]
    have h2 : (c.zeroExtend 64 >>> 0) &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [BitVec.zeroExtend, hc]
      · simp [hbit1_64 i h0]
    rw [h1, h2]; decide

private theorem eval_subs_w11_1 (pc : BitVec 64) (rb : MachineRegs) (rem : Nat)
    (hx11 : rb.x11 = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 32) :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc 0x7100056b#32 rb =
        some (pc + 4#64, { rb with x11 := BitVec.ofNat 64 rem, pstate := ps }) := by
  have hdec : Arm64.decode 0x7100056b#32 = some (.addSubImm .W32 .SUBS .x11 .x11 1#12 false) := by decide
  have hr : rb.readReg .W32 .x11 = BitVec.ofNat 64 (rem + 1) := by
    have h64 : rb.readReg64 .x11 = BitVec.ofNat 64 (rem + 1) := hx11
    simp only [MachineRegs.readReg, MachineRegs.readReg32, h64]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hsub : (BitVec.ofNat 64 (rem + 1)).truncate 32 - (BitVec.zeroExtend 64 1#12).truncate 32 =
      BitVec.ofNat 32 rem := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hval : (BitVec.ofNat 32 rem).zeroExtend 64 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  refine ⟨AtomSep.subPState ((BitVec.ofNat 64 (rem + 1)).truncate 32) ((BitVec.zeroExtend 64 1#12).truncate 32), ?_, ?_⟩
  · rw [AtomSep.subPState_z]
    by_cases h0 : rem = 0
    · subst h0; decide
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalAddSubImmPure, hr, Bool.false_eq_true, ↓reduceIte,
      AtomSep.evalAddSubNoCarry, hsub, AtomSep.applyOptPState,
      MachineRegs.writeReg]
    rw [trunc32_zext64, hval]
    rfl

public theorem eval_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xd503201f#32 = some .nop := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?]

public theorem eval_adr (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (off target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr false rd off))
    (ht : pc + off = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAdrPure, Bool.false_eq_true, ↓reduceIte, ht]

public theorem eval_adrp (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (off target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr true rd off))
    (ht : (pc &&& 0xfffffffffffff000#64) + off = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAdrPure, ↓reduceIte, ht]

public theorem eval_bl (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.bl off))
    (ht : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb.writeReg64 .x30 (pc + 4#64)) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, ht]

public theorem eval_b (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.b off))
    (ht : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, ht]

public theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret .x30) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?]
  rfl

public theorem eval_b_ne_cond (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.bCond .NE off)) :
    evalPureWord? pc word rb = some (if rb.pstate.z then pc + 4#64 else pc + off, rb) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, ConditionHolds]
  by_cases hz : rb.pstate.z = true <;> simp [hz]

private theorem eval_cmp_x8_256 (pc : BitVec 64) (rb : MachineRegs) (i : Nat)
    (hx8 : rb.x8 = BitVec.ofNat 64 i) (hi : i ≤ 256) :
    ∃ ps : PState, ps.z = decide (i = 256) ∧
      evalPureWord? pc 0xf104011f#32 rb = some (pc + 4#64, { rb with pstate := ps }) := by
  have hdec : Arm64.decode 0xf104011f#32 = some (.addSubImm .W64 .SUBS .xzr .x8 0x100#12 false) := by decide
  have hr : rb.readReg .W64 .x8 = BitVec.ofNat 64 i := hx8
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 i) (BitVec.zeroExtend 64 0x100#12), ?_, ?_⟩
  · rw [AtomSep.subPState_z]
    by_cases he : i = 256
    · subst he; decide
    · simp only [he, decide_false, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalAddSubImmPure, hr, Bool.false_eq_true, ↓reduceIte,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64]
    rfl

private theorem eval_subs_x2_1 (pc : BitVec 64) (rb : MachineRegs) (rem : Nat)
    (hx2 : rb.x2 = BitVec.ofNat 64 (rem + 1)) (hrem : rem + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (rem = 0) ∧
      evalPureWord? pc 0xf1000442#32 rb =
        some (pc + 4#64, { rb with x2 := BitVec.ofNat 64 rem, pstate := ps }) := by
  have hdec : Arm64.decode 0xf1000442#32 = some (.addSubImm .W64 .SUBS .x2 .x2 1#12 false) := by decide
  have hr : rb.readReg .W64 .x2 = BitVec.ofNat 64 (rem + 1) := hx2
  have hsub : BitVec.ofNat 64 (rem + 1) - BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 (rem + 1)) (BitVec.zeroExtend 64 1#12), ?_, ?_⟩
  · rw [AtomSep.subPState_z]
    by_cases h0 : rem = 0
    · subst h0; decide
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalAddSubImmPure, hr, Bool.false_eq_true, ↓reduceIte,
      AtomSep.evalAddSubNoCarry, hsub, AtomSep.applyOptPState, MachineRegs.writeReg]
    rfl

private theorem eval_cbz_x2 (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx2 : rb.x2 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    evalPureWord? pc 0xb4000182#32 rb =
      some (if n = 0 then pc + 0x30#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xb4000182#32 = some (.cbz .W64 false .x2 0x30#64) := by decide
  have hr : rb.readReg .W64 .x2 = BitVec.ofNat 64 n := hx2
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hr]
  by_cases h0 : n = 0
  · subst h0; simp
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp [h0, hne]

/-! ## 4. `init_crc_table` Specification (`0x1010394`, 17 insns) -/

private theorem nat_repeat_succ {α : Type} (f : α → α) :
    ∀ n x, Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (nat_repeat_succ f n x)

private theorem init_crc_table_inner {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (k : Nat) (hk : 0 < k) (hk8 : k ≤ 8) :
    ∀ (c : BitVec 32) (rb : MachineRegs),
      rb.x9 = 0xedb88320#64 →
      rb.x11 = BitVec.ofNat 64 k →
      rb.x12 = c.zeroExtend 64 →
      iprop(codeWords (Extra := Extra) initCrcTablePc initCrcTableWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗
            (∀ ps : PState,
              regsOwnAt tid
                { rb with x11 := 0#64,
                          x12 := (Nat.repeat crc32StepBit k c).zeroExtend 64,
                          x13 := ((0#32 - (Nat.repeat crc32StepBit (k - 1) c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                          pstate := ps } -∗
              wpStop Program.pureMem stop tid E (initCrcTablePc + 0x30#64))) ⊢
        wpStop Program.pureMem stop tid E (initCrcTablePc + 0x1c#64) := by
  induction k with
  | zero => omega
  | succ m ih =>
    intro c rb hx9 hx11 hx12
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
    -- 0x1c: sbfx w13, w12, #0, #1
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 7, 0x10103b0#64, cw7
    have he7 : evalPureWord? 0x10103b0#64 0x1300018d#32 rb =
        some (0x10103b4#64,
          { rb with x13 := (0#32 - (c &&& 1#32)).zeroExtend 64 }) := by
      have hdec : Arm64.decode 0x1300018d#32 = some (.bitfield .W32 .SBFM .x13 .x12 0 0) := by decide
      have hr : rb.readReg .W32 .x12 = c.zeroExtend 64 := by
        have h64 : rb.readReg64 .x12 = c.zeroExtend 64 := hx12
        simp only [MachineRegs.readReg, MachineRegs.readReg32, h64, trunc32_zext64]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalBitfieldPure, hr, evalBitfield_sbfx01,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he7
    -- 0x20: subs w11, w11, #1
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 8, 0x10103b4#64, cw8
    obtain ⟨ps, hpsz, he8⟩ := eval_subs_w11_1 0x10103b4#64
      { rb with x13 := (0#32 - (c &&& 1#32)).zeroExtend 64 } m hx11 (by omega)
    mt_step using he8
    -- 0x24: and w13, w13, w9
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 9, 0x10103b8#64, cw9
    have he9 : evalPureWord? 0x10103b8#64 0x0a0901ad#32
        { rb with x11 := BitVec.ofNat 64 m,
                  x13 := (0#32 - (c &&& 1#32)).zeroExtend 64, pstate := ps } =
        some (0x10103bc#64,
          { rb with x11 := BitVec.ofNat 64 m,
                    x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                    pstate := ps }) := by
      have hdec : Arm64.decode 0x0a0901ad#32 = some (.logicalShift .W32 .AND .x13 .x13 .x9 .LSL 0) := by decide
      have hr13 : ({ rb with x11 := BitVec.ofNat 64 m, x13 := (0#32 - (c &&& 1#32)).zeroExtend 64, pstate := ps }).readReg .W32 .x13 =
          (0#32 - (c &&& 1#32)).zeroExtend 64 := by
        change (((0#32 - (c &&& 1#32)).zeroExtend 64).truncate 32).zeroExtend 64 = _; rw [trunc32_zext64]
      have hr9 : ({ rb with x11 := BitVec.ofNat 64 m, x13 := (0#32 - (c &&& 1#32)).zeroExtend 64, pstate := ps }).readReg .W32 .x9 =
          (0xedb88320#32 : BitVec 32).zeroExtend 64 := by
        change ((rb.x9).truncate 32).zeroExtend 64 = _; rw [hx9]; decide
      have hval : ((0#32 - (c &&& 1#32)).zeroExtend 64 &&&
          Arm64.shiftVal .W32 ((0xedb88320#32 : BitVec 32).zeroExtend 64) ShiftType.LSL 0).truncate 32 =
          (0#32 - (c &&& 1#32)) &&& 0xedb88320#32 := by
        simp only [Arm64.shiftVal, Arm64.shift32, trunc32_zext64]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.truncate, BitVec.zeroExtend, hi]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hr13, hr9, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he9
    -- 0x28: eor w12, w13, w12, lsr #1
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 10, 0x10103bc#64, cw10
    have he10 : evalPureWord? 0x10103bc#64 0x4a4c05ac#32
        { rb with x11 := BitVec.ofNat 64 m,
                  x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64, pstate := ps } =
        some (0x10103c0#64,
          { rb with x11 := BitVec.ofNat 64 m,
                    x12 := (crc32StepBit c).zeroExtend 64,
                    x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                    pstate := ps }) := by
      have hdec : Arm64.decode 0x4a4c05ac#32 = some (.logicalShift .W32 .EOR .x12 .x13 .x12 .LSR 1) := by decide
      have hr13 : ({ rb with x11 := BitVec.ofNat 64 m, x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64, pstate := ps }).readReg .W32 .x13 =
          ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64 := by
        change ((((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64).truncate 32).zeroExtend 64 = _; rw [trunc32_zext64]
      have hr12 : ({ rb with x11 := BitVec.ofNat 64 m, x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64, pstate := ps }).readReg .W32 .x12 =
          c.zeroExtend 64 := by
        change ((rb.x12).truncate 32).zeroExtend 64 = _; rw [hx12, trunc32_zext64]
      have hval : ((((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64 ^^^
            Arm64.shiftVal .W32 (c.zeroExtend 64) ShiftType.LSR 1).truncate 32) = crc32StepBit c := by
        simp [Arm64.shiftVal, Arm64.shift32]
        unfold crc32StepBit
        rw [BitVec.and_comm 0xedb88320#32, BitVec.xor_comm (c >>> 1)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.zero_sub, hi, show 1 + i < 64 by omega]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hr13, hr12, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he10
    -- 0x2c: b.ne 0x10103b0
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 11, 0x10103c0#64, cw11
    have he11 := eval_b_ne_cond 0x10103c0#64 0x54ffff81#32 (-16#64)
      { rb with x11 := BitVec.ofNat 64 m, x12 := (crc32StepBit c).zeroExtend 64,
                x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64, pstate := ps } (by decide)
    simp only [hpsz] at he11
    mt_step using he11
    cases m with
    | zero =>
      simp only [decide_true, ↓reduceIte, Nat.repeat, Nat.add_sub_cancel] at *
      mt_specialize hK with %ps hR
      mt_exact hK
    | succ m' =>
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at *
      have hpc_eq : (0x10103c0#64 : BitVec 64) + (-16#64) = initCrcTablePc + 0x1c#64 := by decide
      rw [hpc_eq]
      mt_apply (ih (by omega) (by omega) (crc32StepBit c)
        { rb with x11 := BitVec.ofNat 64 (m' + 1), x12 := (crc32StepBit c).zeroExtend 64,
                  x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64, pstate := ps }
        hx9 rfl rfl)
      mt_frame
      mt_intro %ps' hR'
      have hrep1 : Nat.repeat crc32StepBit (m' + 1 + 1) c =
          Nat.repeat crc32StepBit (m' + 1) (crc32StepBit c) := nat_repeat_succ crc32StepBit (m' + 1) c
      have hrep2 : Nat.repeat crc32StepBit (m' + 1 + 1 - 1) c =
          Nat.repeat crc32StepBit (m' + 1 - 1) (crc32StepBit c) := by
        simpa using nat_repeat_succ crc32StepBit m' c
      mt_specialize hK with %ps'
      have hReq :
          regsOwnAt (Extra := Extra) tid
            { { rb with x11 := BitVec.ofNat 64 (m' + 1),
                        x12 := (crc32StepBit c).zeroExtend 64,
                        x13 := ((0#32 - (c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                        pstate := ps } with
              x11 := 0#64,
              x12 := (Nat.repeat crc32StepBit (m' + 1) (crc32StepBit c)).zeroExtend 64,
              x13 := ((0#32 - (Nat.repeat crc32StepBit (m' + 1 - 1) (crc32StepBit c) &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
              pstate := ps' } ⊢
          regsOwnAt tid
            { rb with x11 := 0#64,
                      x12 := (Nat.repeat crc32StepBit (m' + 1 + 1) c).zeroExtend 64,
                      x13 := ((0#32 - (Nat.repeat crc32StepBit (m' + 1 + 1 - 1) c &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                      pstate := ps' } := by
        rw [hrep1, hrep2]
      mt_apply (entails_cut hReq); mt_splitl [hR']; (focus mt_exact hR'); mt_intro hR''
      mt_apply hK; mt_exact hR''

private theorem init_crc_table_outer {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (rem : Nat) (hrem_pos : 0 < rem) :
    ∀ (idx : Nat) (_hsum : idx + rem = 256) (rb : MachineRegs) (r : ExclRes),
      rb.x8 = BitVec.ofNat 64 idx →
      rb.x9 = 0xedb88320#64 →
      rb.x10 = gCrcTblAddr →
      iprop(codeWords (Extra := Extra) initCrcTablePc initCrcTableWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            bigSepFin rem (fun j =>
              ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + j.val))) (.own 1) 0#32) ∗
            (∀ rb1 : MachineRegs, ⌜PreservesCalleeRegs rb rb1⌝ -∗
              regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
              bigSepFin rem (fun j =>
                ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + j.val))) .discard
                  (crc32TableEntry (BitVec.ofNat 8 (idx + j.val)))) -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E (initCrcTablePc + 0x14#64) := by
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro idx hsum rb r hx8 hx9 hx10
    rw [bigSepFin_succ]
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨⟨hCell0, hCellsRest⟩, hK⟩⟩⟩⟩⟩
    -- 0x14: mov w11, #8
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 5, 0x10103a8#64, cw5
    have he5 : evalPureWord? 0x10103a8#64 0x5280010b#32 rb =
        some (0x10103ac#64, { rb with x11 := 8#64 }) := by
      have hdec : Arm64.decode 0x5280010b#32 = some (.moveWide .W32 .MOVZ .x11 8#16 0) := by decide
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalMoveWidePure, MachineRegs.writeReg]
      rfl
    mt_step using he5
    -- 0x18: mov w12, w8
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 6, 0x10103ac#64, cw6
    have he6 : evalPureWord? 0x10103ac#64 0x2a0803ec#32 { rb with x11 := 8#64 } =
        some (0x10103b0#64,
          { rb with x11 := 8#64, x12 := ((BitVec.ofNat 8 idx).zeroExtend 32).zeroExtend 64 }) := by
      have hdec : Arm64.decode 0x2a0803ec#32 = some (.logicalShift .W32 .ORR .x12 .xzr .x8 .LSL 0) := by decide
      have hrz : ({ rb with x11 := 8#64 }).readReg .W32 .xzr = 0#64 := rfl
      have hr8 : ({ rb with x11 := 8#64 }).readReg .W32 .x8 = ((BitVec.ofNat 8 idx).zeroExtend 32).zeroExtend 64 := by
        change ((rb.x8).truncate 32).zeroExtend 64 = _; rw [hx8]
        apply BitVec.eq_of_toNat_eq; simp; omega
      have hval : ((0#64 ||| Arm64.shiftVal .W32 (((BitVec.ofNat 8 idx).zeroExtend 32).zeroExtend 64) ShiftType.LSL 0).truncate 32) =
          (BitVec.ofNat 8 idx).zeroExtend 32 := by
        simp [Arm64.shiftVal, Arm64.shift32]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hrz, hr8, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he6
    -- Inner 8-bit loop: 0x1c .. 0x30
    mt_apply (init_crc_table_inner 8 (by omega) (by omega) ((BitVec.ofNat 8 idx).zeroExtend 32)
      { rb with x11 := 8#64, x12 := ((BitVec.ofNat 8 idx).zeroExtend 32).zeroExtend 64 } hx9 rfl rfl)
    mt_frame
    mt_intro %ps hR
    have hEntry : Nat.repeat crc32StepBit 8 ((BitVec.ofNat 8 idx).zeroExtend 32) =
        crc32TableEntry (BitVec.ofNat 8 idx) := by
      unfold crc32TableEntry crc32StepByte; rw [BitVec.zero_xor]
    -- 0x30: str w12, [x10, x8, lsl #2]
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 12, 0x10103c4#64, cw12
    have hea : rb.x10 + (rb.x8 <<< 2) = gCrcTblAddr + BitVec.ofNat 64 (4 * idx) := by
      rw [hx10, hx8]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    let rbPostStr : MachineRegs :=
      { rb with x11 := 0#64,
                x12 := (crc32TableEntry (BitVec.ofNat 8 idx)).zeroExtend 64,
                x13 := ((0#32 - (Nat.repeat crc32StepBit 7 ((BitVec.ofNat 8 idx).zeroExtend 32) &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                pstate := ps }
    have hRcast : regsOwnAt (Extra := Extra) tid
          { rb with x11 := 0#64,
                    x12 := (Nat.repeat crc32StepBit 8 ((BitVec.ofNat 8 idx).zeroExtend 32)).zeroExtend 64,
                    x13 := ((0#32 - (Nat.repeat crc32StepBit 7 ((BitVec.ofNat 8 idx).zeroExtend 32) &&& 1#32)) &&& 0xedb88320#32).zeroExtend 64,
                    pstate := ps } ⊢
        regsOwnAt tid rbPostStr := by dsimp only [rbPostStr]; rw [hEntry]
    mt_apply (entails_cut hRcast); mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
    have hCell0Cast : ptsTo32 (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + (0 : Fin (rem' + 1)).val))) (.own 1) 0#32 ⊢
        ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * idx)) (.own 1) 0#32 := by simp
    have hStr := wpOneStep_str32_regOff2 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
      (pc := 0x10103c4#64) (ea := gCrcTblAddr + BitVec.ofNat 64 (4 * idx))
      (word := 0xb828794c#32) (old := 0#32) (rn := .x10) (rm := .x8) (rt := .x12)
      (rb := rbPostStr) (r := r) (by decide) (by decide) (by decide) hea
    mt_apply (entails_cut hCell0Cast); mt_splitl [hCell0]; (focus mt_exact hCell0); mt_intro hCell0
    mt_apply (wpStop_step_run_ipm hStr)
    mt_splitl [hR, hEx, hCell0]; (focus mt_frame)
    mt_intro ⟨hR, ⟨hEx, hCell0⟩⟩
    have hval : ((crc32TableEntry (BitVec.ofNat 8 idx)).zeroExtend 64).truncate 32 =
        crc32TableEntry (BitVec.ofNat 8 idx) := trunc32_zext64 _
    -- Persist cell `idx` immediately to `.discard`
    have hPers : ptsTo32 (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * idx)) (.own 1)
          ((rbPostStr.readReg64 .x12).truncate 32) ⊢
        |==> ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * idx)) .discard
          (crc32TableEntry (BitVec.ofNat 8 idx)) := by
      have h12 : (rbPostStr.readReg64 .x12).truncate 32 = crc32TableEntry (BitVec.ofNat 8 idx) := hval
      rw [h12]
      exact ptsTo32_persist (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * idx)) (.own 1)
        (crc32TableEntry (BitVec.ofNat 8 idx))
    mt_apply (entails_cut hPers)
    mt_splitl [hCell0]; (focus mt_exact hCell0)
    mt_intro hCell0P; mt_mod hCell0P as hCell0D
    -- 0x34: add x8, x8, #1
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 13, 0x10103c8#64, cw13
    have he13 : evalPureWord? 0x10103c8#64 0x91000508#32 rbPostStr =
        some (0x10103cc#64, { rbPostStr with x8 := BitVec.ofNat 64 (idx + 1) }) := by
      have hdec : Arm64.decode 0x91000508#32 = some (.addSubImm .W64 .ADD .x8 .x8 1#12 false) := by decide
      have hr8 : rbPostStr.readReg .W64 .x8 = BitVec.ofNat 64 idx := hx8
      have hadd : BitVec.ofNat 64 idx + BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalAddSubImmPure, hr8, Bool.false_eq_true, ↓reduceIte,
        AtomSep.evalAddSubNoCarry, hadd, AtomSep.applyOptPState, MachineRegs.writeReg]
      rfl
    mt_step using he13
    -- 0x38: cmp x8, #0x100
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 14, 0x10103cc#64, cw14
    obtain ⟨ps2, hps2z, he14⟩ := eval_cmp_x8_256 0x10103cc#64
      { rbPostStr with x8 := BitVec.ofNat 64 (idx + 1) } (idx + 1) rfl (by omega)
    mt_step using he14
    -- 0x3c: b.ne 0x10103a8
    mt_fetch hCode, initCrcTablePc, initCrcTableWords, 15, 0x10103d0#64, cw15
    have he15 := eval_b_ne_cond 0x10103d0#64 0x54fffec1#32 (-40#64)
      { rbPostStr with x8 := BitVec.ofNat 64 (idx + 1), pstate := ps2 } (by decide)
    simp only [hps2z] at he15
    mt_step using he15
    cases rem' with
    | zero =>
      have h256 : idx + 1 = 256 := by omega
      simp only [h256, decide_true, ↓reduceIte] at *
      -- 0x40: ret
      have hpc_ret : (0x10103d0#64 : BitVec 64) + 4#64 = 0x10103d4#64 := by decide
      rw [hpc_ret]
      mt_fetch hCode, initCrcTablePc, initCrcTableWords, 16, 0x10103d4#64, cw16
      let rbEnd : MachineRegs := { rbPostStr with x8 := 256#64, pstate := ps2 }
      mt_step using (eval_ret 0x10103d4#64 rbEnd)
      have hcal0 : PreservesCalleeRegs rb rbEnd :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      mt_apply (entails_cut (pure_emp (Extra := Extra) hcal0)); mt_splitl []; (focus mt_frame); mt_intro hCal
      mt_specialize hK with %rbEnd hCal hR hEx
      mt_apply hK
      apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, bigSepFin_zero])
      mt_frame
    | succ rem'' =>
      have hne : idx + 1 ≠ 256 := by omega
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte] at *
      have hpc_eq : (0x10103d0#64 : BitVec 64) + (-40#64) = initCrcTablePc + 0x14#64 := by decide
      rw [hpc_eq]
      have hRestEq : (fun j : Fin (rem'' + 1) =>
          ptsTo32 (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + j.succ.val))) (.own 1) 0#32) =
          (fun j : Fin (rem'' + 1) =>
          ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + 1 + j.val))) (.own 1) 0#32) := by
        funext j; congr 3; simp only [Fin.val_succ]; omega
      mt_apply (entails_cut (show bigSepFin (rem'' + 1) (fun j =>
          ptsTo32 (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + j.succ.val))) (.own 1) 0#32) ⊢
          bigSepFin (rem'' + 1) (fun j =>
          ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + 1 + j.val))) (.own 1) 0#32) by rw [hRestEq]))
      mt_splitl [hCellsRest]; (focus mt_exact hCellsRest)
      mt_intro hCellsRest'
      mt_apply (ih (by omega) (idx + 1) (by omega)
        { rbPostStr with x8 := BitVec.ofNat 64 (idx + 1), pstate := ps2 } none rfl hx9 hx10)
      mt_frame
      mt_intro %rb1 %hcal hR1 hEx1 hDoneRest
      have hcal' : PreservesCalleeRegs rb rb1 := hcal
      mt_apply (entails_cut (pure_emp (Extra := Extra) hcal')); mt_splitl []; (focus mt_frame); mt_intro hCal
      mt_specialize hK with %rb1 hCal hR1 hEx1
      mt_apply hK
      have hDoneEq : (fun j : Fin (rem'' + 1) =>
          ptsTo32 (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + 1 + j.val))) .discard
            (crc32TableEntry (BitVec.ofNat 8 (idx + 1 + j.val)))) =
          (fun j : Fin (rem'' + 1) =>
          ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (idx + j.succ.val))) .discard
            (crc32TableEntry (BitVec.ofNat 8 (idx + j.succ.val)))) := by
        funext j; simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val]
      apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, ← hDoneEq])
      mt_splitl [hCell0D]; (focus mt_exact hCell0D)
      mt_exact hDoneRest

/-- Specification of `init_crc_table`: initializes `g_crc_tbl[0..255]` from 1024 zero bytes
    and publishes persistent read-only `crcTableRO`, preserving all callee-saved registers. -/
public theorem init_crc_table_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {rb : MachineRegs} {r : ExclRes} :
    iprop(codeWords (Extra := Extra) initCrcTablePc initCrcTableWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024) ∗
          (∀ rb1 : MachineRegs, ⌜PreservesCalleeRegs rb rb1⌝ -∗
            regsOwnAt tid rb1 -∗ exclMonAt tid none -∗ crcTableRO -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E initCrcTablePc := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hTbl, hK⟩⟩⟩⟩⟩
  mt_apply (entails_cut (bigSepFin_zero_u32 (Extra := Extra) gCrcTblAddr 256 (by decide)))
  mt_splitl [hTbl]; (focus mt_exact hTbl)
  mt_intro hCells
  -- 0x00..0x10: mov w9, #0x8320; mov x8, xzr; nop; adr x10, g_crc_tbl; movk w9, #0xedb8, lsl #16
  mt_fetch hCode, initCrcTablePc, initCrcTableWords, 0, 0x1010394#64, cw0
  have he0 : evalPureWord? 0x1010394#64 0x52906409#32 rb =
      some (0x1010398#64, { rb with x9 := 0x8320#64 }) := by
    have hdec : Arm64.decode 0x52906409#32 = some (.moveWide .W32 .MOVZ .x9 0x8320#16 0) := by decide
    simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalMoveWidePure, MachineRegs.writeReg]
    rfl
  mt_step using he0
  mt_fetch hCode, initCrcTablePc, initCrcTableWords, 1, 0x1010398#64, cw1
  have he1 : evalPureWord? 0x1010398#64 0xaa1f03e8#32 { rb with x9 := 0x8320#64 } =
      some (0x101039c#64, { rb with x8 := 0#64, x9 := 0x8320#64 }) := by
    have hdec : Arm64.decode 0xaa1f03e8#32 = some (.logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0) := by decide
    have hrz : ({ rb with x9 := 0x8320#64 }).readReg .W64 .xzr = 0#64 := rfl
    simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalLogicalShiftPure, hrz, Arm64.shiftVal, Arm64.shift64,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, MachineRegs.writeReg]
    rfl
  mt_step using he1
  mt_fetch hCode, initCrcTablePc, initCrcTableWords, 2, 0x101039c#64, cw2
  mt_step using (eval_nop 0x101039c#64 _)
  mt_fetch hCode, initCrcTablePc, initCrcTableWords, 3, 0x10103a0#64, cw3
  mt_step using (eval_adr 0x10103a0#64 0x10080f0a#32 .x10 0x101e0#64 gCrcTblAddr _ (by decide) (by decide))
  mt_fetch hCode, initCrcTablePc, initCrcTableWords, 4, 0x10103a4#64, cw4
  have he4 : evalPureWord? 0x10103a4#64 0x72bdb709#32
      { rb with x8 := 0#64, x9 := 0x8320#64, x10 := gCrcTblAddr } =
      some (0x10103a8#64, { rb with x8 := 0#64, x9 := 0xedb88320#64, x10 := gCrcTblAddr }) := by
    have hdec : Arm64.decode 0x72bdb709#32 = some (.moveWide .W32 .MOVK .x9 0xedb8#16 16) := by decide
    have hr9 : ({ rb with x8 := 0#64, x9 := 0x8320#64, x10 := gCrcTblAddr }).readReg .W32 .x9 = 0x8320#64 := rfl
    simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
      AtomSep.evalMoveWidePure, hr9, MachineRegs.writeReg]
    rfl
  mt_step using he4
  have hCells' : bigSepFin 256 (fun j =>
      ptsTo32 (Extra := Extra) (gCrcTblAddr + BitVec.ofNat 64 (4 * j.val)) (.own 1) 0#32) ⊢
      bigSepFin 256 (fun j =>
      ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (0 + j.val))) (.own 1) 0#32) := by
    simp only [Nat.zero_add]; exact .rfl
  mt_apply (entails_cut hCells'); mt_splitl [hCells]; (focus mt_exact hCells); mt_intro hCells
  mt_apply (init_crc_table_outer 256 (by omega) 0 (by omega)
    { rb with x8 := 0#64, x9 := 0xedb88320#64, x10 := gCrcTblAddr } r rfl rfl rfl)
  mt_frame
  mt_intro %rb1 %hcal hR1 hEx1 hDone
  mt_apply (entails_cut (bigSepFin_persist_forall (Extra := Extra) (n := 256)
    (P := fun j : Fin 256 => ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (0 + j.val))) .discard
      (crc32TableEntry (BitVec.ofNat 8 (0 + j.val))))))
  mt_splitl [hDone]; (focus mt_exact hDone)
  mt_intro #hAll
  have hTblRO : crcTableRO (Extra := Extra) =
      iprop(∀ i : Fin 256, ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * (0 + i.val))) .discard
        (crc32TableEntry (BitVec.ofNat 8 (0 + i.val)))) := by
    unfold crcTableRO; simp
  have hcal' : PreservesCalleeRegs rb rb1 := hcal
  mt_apply (entails_cut (pure_emp (Extra := Extra) hcal')); mt_splitl []; (focus mt_frame); mt_intro hCal
  mt_specialize hK with %rb1 hCal hR1 hEx1
  mt_apply hK; rw [hTblRO]; mt_exact hAll

/-! ## 5. `crc32_table_update` Specification (`0x10103d8`, 13 insns) -/

private theorem crc32_table_update_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {dq : DFrac} (bs : List (BitVec 8)) (hne : bs ≠ []) (hlen : bs.length < 2 ^ 64) :
    ∀ (buf : BitVec 64) (c : BitVec 32) (rb : MachineRegs),
      rb.x1 = buf →
      rb.x2 = BitVec.ofNat 64 bs.length →
      rb.x8 = c.zeroExtend 64 →
      rb.x9 = gCrcTblAddr →
      iprop(codeWords (Extra := Extra) crc32TableUpdatePc crc32TableUpdateWords ∗
            crcTableRO ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bs ∗
            (∀ rb1 : MachineRegs,
              ⌜rb1.x0 = (~~~ (bs.foldl crc32TableStep c)).zeroExtend 64 ∧ PreservesCalleeRegs rb rb1⌝ -∗
              regsOwnAt tid rb1 -∗ ptsToBytes buf dq bs -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E (crc32TableUpdatePc + 0x10#64) := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    intro buf c rb hx1 hx2 hx8 hx9
    rw [ptsToBytes_cons_eq buf dq b rest (by simp at hlen; omega)]
    mt_start as ⟨#hCode, ⟨#hTbl, ⟨#hEr, ⟨hR, ⟨⟨hB0, hBufRest⟩, hK⟩⟩⟩⟩⟩
    -- 0x10: ldrb w10, [x1], #1
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 4, 0x10103e8#64, cw4
    have hLdrb := wpOneStep_ldrb_postIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
      (pc := 0x10103e8#64) (ea := buf) (off := 1#64) (word := 0x3840142a#32) (b := b)
      (rn := .x1) (rt := .x10) (dq := dq) (rb := rb)
      (by decide) (by decide) (by decide) hx1
    mt_apply (wpStop_step_run_ipm hLdrb)
    mt_splitl [hR, hB0]; (focus mt_frame)
    mt_intro ⟨hR, hB0⟩
    -- 0x14: subs x2, x2, #1
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 5, 0x10103ec#64, cw5
    obtain ⟨ps, hpsz, he5⟩ := eval_subs_x2_1 0x10103ec#64
      ((rb.writeReg64 .x1 (buf + 1#64)).writeReg64 .x10 (b.zeroExtend 64)) rest.length
      (by change rb.x2 = BitVec.ofNat 64 (rest.length + 1); simpa [List.length_cons] using hx2)
      (by simp at hlen; omega)
    mt_step using he5
    -- 0x18: eor w10, w10, w8
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 6, 0x10103f0#64, cw6
    let rbA : MachineRegs :=
      { rb with x1 := buf + 1#64, x2 := BitVec.ofNat 64 rest.length,
                x10 := b.zeroExtend 64, pstate := ps }
    have he6 : evalPureWord? 0x10103f0#64 0x4a08014a#32 rbA =
        some (0x10103f4#64, { rbA with x10 := (b.zeroExtend 32 ^^^ c).zeroExtend 64 }) := by
      have hdec : Arm64.decode 0x4a08014a#32 = some (.logicalShift .W32 .EOR .x10 .x10 .x8 .LSL 0) := by decide
      have hr10 : rbA.readReg .W32 .x10 = (b.zeroExtend 32).zeroExtend 64 := by
        change ((b.zeroExtend 64).truncate 32).zeroExtend 64 = _
        congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
      have hr8 : rbA.readReg .W32 .x8 = c.zeroExtend 64 := by
        change ((rb.x8).truncate 32).zeroExtend 64 = _; rw [hx8, trunc32_zext64]
      have hval : ((b.zeroExtend 32).zeroExtend 64 ^^^ Arm64.shiftVal .W32 (c.zeroExtend 64) ShiftType.LSL 0).truncate 32 =
          b.zeroExtend 32 ^^^ c := by
        simp only [Arm64.shiftVal, Arm64.shift32, trunc32_zext64]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hr10, hr8, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he6
    -- 0x1c: and x10, x10, #0xff
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 7, 0x10103f4#64, cw7
    let idx8 : BitVec 8 := (c ^^^ b.zeroExtend 32).truncate 8
    let rbB : MachineRegs := { rbA with x10 := (b.zeroExtend 32 ^^^ c).zeroExtend 64 }
    have he7 : evalPureWord? 0x10103f4#64 0x92401d4a#32 rbB =
        some (0x10103f8#64, { rbA with x10 := idx8.zeroExtend 64 }) := by
      have hdec : Arm64.decode 0x92401d4a#32 = some (.logicalImm .W64 .AND .x10 .x10 0xff#64) := by decide
      have hr10 : rbB.readReg .W64 .x10 = (b.zeroExtend 32 ^^^ c).zeroExtend 64 := rfl
      have hval : (b.zeroExtend 32 ^^^ c).zeroExtend 64 &&& 0xff#64 = idx8.zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [idx8, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
        by_cases h8 : i < 8
        · have hmask : Nat.testBit 255 i = true := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [h8, hi, hmask, show i < 32 by omega, Bool.xor_comm]
        · have hmask : Nat.testBit 255 i = false := Nat.testBit_lt_two_pow (by
            have : 256 ≤ 2 ^ i := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
            omega)
          simp [h8, hmask]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalImmPure, hr10, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg]
      rfl
    mt_step using he7
    -- 0x20: ldr w10, [x9, x10, lsl #2]
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 8, 0x10103f8#64, cw8
    have hIdxFin : idx8.toNat < 256 := idx8.isLt
    have hEntryEq : crc32TableEntry (BitVec.ofNat 8 idx8.toNat) = crc32TableEntry idx8 := by
      congr 1; exact BitVec.eq_of_toNat_eq (by simp)
    have hTblElem : crcTableRO (Extra := Extra) ⊢
        ptsTo32 (gCrcTblAddr + BitVec.ofNat 64 (4 * idx8.toNat)) .discard (crc32TableEntry idx8) := by
      rw [← hEntryEq]
      exact BI.forall_elim (⟨idx8.toNat, hIdxFin⟩ : Fin 256)
    mt_apply (entails_cut hTblElem); mt_splitl []; (focus mt_exact hTbl); mt_intro #hEntryPts
    have hea : rb.x9 + (idx8.zeroExtend 64 <<< 2) = gCrcTblAddr + BitVec.ofNat 64 (4 * idx8.toNat) := by
      rw [hx9]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
    have hLdr32 := wpOneStep_ldr32_regOff2 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
      (pc := 0x10103f8#64) (ea := gCrcTblAddr + BitVec.ofNat 64 (4 * idx8.toNat))
      (word := 0xb86a792a#32) (v := crc32TableEntry idx8)
      (rn := .x9) (rm := .x10) (rt := .x10) (dq := .discard)
      (rb := { rbA with x10 := idx8.zeroExtend 64 })
      (by decide) (by decide) (by decide) hea
    mt_apply (wpStop_step_run_ipm hLdr32)
    mt_splitl [hR]; (focus mt_frame)
    mt_intro ⟨hR, _⟩
    -- 0x24: eor w8, w10, w8, lsr #8
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 9, 0x10103fc#64, cw9
    let rbC : MachineRegs := { rbA with x10 := (crc32TableEntry idx8).zeroExtend 64 }
    have he9 : evalPureWord? 0x10103fc#64 0x4a482148#32 rbC =
        some (0x1010400#64, { rbC with x8 := (crc32TableStep c b).zeroExtend 64 }) := by
      have hdec : Arm64.decode 0x4a482148#32 = some (.logicalShift .W32 .EOR .x8 .x10 .x8 .LSR 8) := by decide
      have hr10 : rbC.readReg .W32 .x10 = (crc32TableEntry idx8).zeroExtend 64 := by
        change (((crc32TableEntry idx8).zeroExtend 64).truncate 32).zeroExtend 64 = _; rw [trunc32_zext64]
      have hr8 : rbC.readReg .W32 .x8 = c.zeroExtend 64 := by
        change ((rb.x8).truncate 32).zeroExtend 64 = _; rw [hx8, trunc32_zext64]
      have hval : ((crc32TableEntry idx8).zeroExtend 64 ^^^
          Arm64.shiftVal .W32 (c.zeroExtend 64) ShiftType.LSR 8).truncate 32 = crc32TableStep c b := by
        simp [Arm64.shiftVal, Arm64.shift32, crc32TableStep, idx8]
        rw [BitVec.xor_comm (c >>> 8)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 8 + i < 64 by omega]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hr10, hr8, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he9
    -- 0x28: b.ne 0x10103e8
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 10, 0x1010400#64, cw10
    have he10 := eval_b_ne_cond 0x1010400#64 0x54ffff41#32 (-24#64)
      { rbC with x8 := (crc32TableStep c b).zeroExtend 64 } (by decide)
    have hpsC : ({ rbC with x8 := (crc32TableStep c b).zeroExtend 64 }).pstate.z = decide (rest.length = 0) := hpsz
    rw [hpsC] at he10
    mt_step using he10
    cases rest with
    | nil =>
      simp only [List.length_nil, decide_true, ↓reduceIte, List.foldl_cons, List.foldl_nil] at *
      -- 0x2c: mvn w0, w8
      mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 11, 0x1010404#64, cw11
      let rbD : MachineRegs := { rbC with x8 := (crc32TableStep c b).zeroExtend 64 }
      have he11 : evalPureWord? 0x1010404#64 0x2a2803e0#32 rbD =
          some (0x1010408#64, { rbD with x0 := (~~~ crc32TableStep c b).zeroExtend 64 }) := by
        have hdec : Arm64.decode 0x2a2803e0#32 = some (.logicalShift .W32 .ORN .x0 .xzr .x8 .LSL 0) := by decide
        have hrz : rbD.readReg .W32 .xzr = 0#64 := rfl
        have hr8 : rbD.readReg .W32 .x8 = (crc32TableStep c b).zeroExtend 64 := by
          change (((crc32TableStep c b).zeroExtend 64).truncate 32).zeroExtend 64 = _; rw [trunc32_zext64]
        have hval : (0#64 ||| ~~~Arm64.shiftVal .W32 ((crc32TableStep c b).zeroExtend 64) ShiftType.LSL 0).truncate 32 =
            ~~~ crc32TableStep c b := by
          simp only [Arm64.shiftVal, Arm64.shift32, trunc32_zext64, BitVec.zero_or]
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
        simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
          AtomSep.evalLogicalShiftPure, hrz, hr8, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
          MachineRegs.writeReg, trunc32_zext64]
        rfl
      mt_step using he11
      -- 0x30: ret
      mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 12, 0x1010408#64, cw12
      mt_step
      let rbEnd : MachineRegs := { rbD with x0 := (~~~ crc32TableStep c b).zeroExtend 64 }
      have hpair0 : rbEnd.x0 = (~~~ crc32TableStep c b).zeroExtend 64 ∧ PreservesCalleeRegs rb rbEnd :=
        ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      mt_apply (entails_cut (pure_emp (Extra := Extra) hpair0)); mt_splitl []; (focus mt_frame); mt_intro hPair
      mt_specialize hK with %rbEnd hPair hR
      mt_apply hK
      mt_frame
    | cons b2 rest2 =>
      simp only [List.length_cons, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at *
      have hpc_eq : (0x1010400#64 : BitVec 64) + (-24#64) = crc32TableUpdatePc + 0x10#64 := by decide
      rw [hpc_eq]
      mt_apply (ih (by simp) (by simp at hlen; omega) (buf + 1#64) (crc32TableStep c b)
        { rbC with x8 := (crc32TableStep c b).zeroExtend 64 } rfl rfl rfl hx9)
      mt_frame
      mt_intro %rb1 %hpair hR1 hBufRest1
      rcases hpair with ⟨hx0, hcal⟩
      have hpair' : rb1.x0 = (~~~ ((b :: b2 :: rest2).foldl crc32TableStep c)).zeroExtend 64 ∧
          PreservesCalleeRegs rb rb1 := ⟨by simpa [List.foldl_cons] using hx0, hcal⟩
      mt_apply (entails_cut (pure_emp (Extra := Extra) hpair')); mt_splitl []; (focus mt_frame); mt_intro hPair
      mt_specialize hK with %rb1 hPair hR1
      mt_apply hK
      mt_frame

/-- Specification of `crc32_table_update`: computes `crc32Update crc bs` using persistent
    `crcTableRO` (via `crc32TableUpdate_eq`), preserving all callee-saved registers. -/
public theorem crc32_table_update_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {buf : BitVec 64} {dq : DFrac} {crc : BitVec 32} {bs : List (BitVec 8)} {rb : MachineRegs}
    (hlen : bs.length < 2 ^ 64)
    (hx0 : rb.x0 = crc.zeroExtend 64)
    (hx1 : rb.x1 = buf)
    (hx2 : rb.x2 = BitVec.ofNat 64 bs.length) :
    iprop(codeWords (Extra := Extra) crc32TableUpdatePc crc32TableUpdateWords ∗
          crcTableRO ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bs ∗
          (∀ rb1 : MachineRegs,
            ⌜rb1.x0 = (crc32Update crc bs).zeroExtend 64 ∧ PreservesCalleeRegs rb rb1⌝ -∗
            regsOwnAt tid rb1 -∗ ptsToBytes buf dq bs -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E crc32TableUpdatePc := by
  mt_start as ⟨#hCode, ⟨#hTbl, ⟨#hEr, ⟨hR, ⟨hBuf, hK⟩⟩⟩⟩⟩
  -- 0x00: cbz x2, 0x1010408
  mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 0, 0x10103d8#64, cw0
  have he0 := eval_cbz_x2 0x10103d8#64 rb bs.length hx2 hlen
  mt_step using he0
  cases bs with
  | nil =>
    simp only [List.length_nil, ↓reduceIte] at *
    have hpc : (0x10103d8#64 : BitVec 64) + 0x30#64 = 0x1010408#64 := by decide
    rw [hpc]
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 12, 0x1010408#64, cw12
    mt_step
    have hpair0 : rb.x0 = (crc32Update crc []).zeroExtend 64 ∧ PreservesCalleeRegs rb rb :=
      ⟨by simpa [crc32Update_nil] using hx0,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    mt_apply (entails_cut (pure_emp (Extra := Extra) hpair0)); mt_splitl []; (focus mt_frame); mt_intro hPair
    mt_specialize hK with %rb hPair hR hBuf
    mt_exact hK
  | cons b rest =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte] at *
    -- 0x04: mvn w8, w0
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 1, 0x10103dc#64, cw1
    have he1 : evalPureWord? 0x10103dc#64 0x2a2003e8#32 rb =
        some (0x10103e0#64, { rb with x8 := (~~~ crc).zeroExtend 64 }) := by
      have hdec : Arm64.decode 0x2a2003e8#32 = some (.logicalShift .W32 .ORN .x8 .xzr .x0 .LSL 0) := by decide
      have hrz : rb.readReg .W32 .xzr = 0#64 := rfl
      have hr0 : rb.readReg .W32 .x0 = crc.zeroExtend 64 := by
        change ((rb.x0).truncate 32).zeroExtend 64 = _; rw [hx0, trunc32_zext64]
      have hval : (0#64 ||| ~~~Arm64.shiftVal .W32 (crc.zeroExtend 64) ShiftType.LSL 0).truncate 32 = ~~~ crc := by
        simp only [Arm64.shiftVal, Arm64.shift32, trunc32_zext64, BitVec.zero_or]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
      simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
        AtomSep.evalLogicalShiftPure, hrz, hr0, AtomSep.evalLogicalPure, hval, AtomSep.applyOptPState,
        MachineRegs.writeReg, trunc32_zext64]
      rfl
    mt_step using he1
    -- 0x08: nop
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 2, 0x10103e0#64, cw2
    mt_step using (eval_nop 0x10103e0#64 _)
    -- 0x0c: adr x9, g_crc_tbl
    mt_fetch hCode, crc32TableUpdatePc, crc32TableUpdateWords, 3, 0x10103e4#64, cw3
    mt_step using (eval_adr 0x10103e4#64 0x10080ce9#32 .x9 0x1019c#64 gCrcTblAddr _ (by decide) (by decide))
    mt_apply (crc32_table_update_loop (dq := dq) (b :: rest) (by simp) hlen buf (~~~ crc)
      { rb with x8 := (~~~ crc).zeroExtend 64, x9 := gCrcTblAddr } hx1 hx2 rfl rfl)
    mt_frame
    mt_intro %rb1 %hpair hR1 hBuf1
    rcases hpair with ⟨hx0', hcal'⟩
    have heq : ~~~ ((b :: rest).foldl crc32TableStep (~~~ crc)) = crc32Update crc (b :: rest) := by
      rw [← crc32TableUpdate_eq]; rfl
    rw [heq] at hx0'
    have hpair1 : rb1.x0 = (crc32Update crc (b :: rest)).zeroExtend 64 ∧ PreservesCalleeRegs rb rb1 :=
      ⟨hx0', hcal'⟩
    mt_apply (entails_cut (pure_emp (Extra := Extra) hpair1)); mt_splitl []; (focus mt_frame); mt_intro hPair
    mt_specialize hK with %rb1 hPair hR1 hBuf1
    mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
