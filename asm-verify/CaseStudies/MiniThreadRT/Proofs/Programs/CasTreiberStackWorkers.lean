/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackOps
import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import Iris.BI.DerivedLaws
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Core.BV.FlagsCore
import ProofLib.Core.BV.Bitfield

/-!
# Push & Pop Worker Thread Specifications (`CasTreiberStackWorkers`)

Proves `push_worker_spec` (`0x10103b4`, 17 insns) and `pop_worker_spec` (`0x10103f8`, 39 insns)
strictly parametrically over an abstract `rt : MiniThreadRTIface Extra casTreiberAddrs`
(zero concrete runtime or camera coupling, zero `Generated.*` imports).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Linked Word Tables, Postconditions, & O(1) Local Stepping Helpers -/

public abbrev pushWorkerWords : List (BitVec 32) :=
  [ 0xf81e0ffe#32, 0xa9014ff4#32, 0xa940a014#32, 0xeb08029f#32
  , 0x54000102#32, 0xaa0003f3#32, 0x2a1403e0#32, 0x97ffffc9#32
  , 0xf9400a68#32, 0x91000694#32, 0xeb08029f#32, 0x54ffff63#32
  , 0xa9414ff4#32, 0xd503201f#32, 0x10181660#32, 0xf84207fe#32
  , 0x17ffff9a#32 ]

public abbrev popWorkerWords : List (BitVec 32) :=
  [ 0xa9bd5ffe#32, 0xa9024ff4#32, 0xf9400013#32, 0xa90157f6#32
  , 0x97ffffd0#32, 0x3100041f#32, 0x540001e0#32, 0xaa1f03f6#32
  , 0xaa1f03f5#32, 0xaa1f03f4#32, 0xd503201f#32, 0x100814b7#32
  , 0xd37c7c08#32, 0x910006d6#32, 0xf8686ae8#32, 0x8b150115#32
  , 0xca140114#32, 0x97ffffc3#32, 0x3100041f#32, 0x54ffff21#32
  , 0x14000004#32, 0xaa1f03f4#32, 0xaa1f03f5#32, 0xaa1f03f6#32
  , 0xd503201f#32, 0x10181328#32, 0xd503201f#32, 0x101815e0#32
  , 0xf8337916#32, 0xd503201f#32, 0x10181388#32, 0xf8337915#32
  , 0xd503201f#32, 0x10181428#32, 0xf8337914#32, 0xa9424ff4#32
  , 0xa94157f6#32, 0xa8c35ffe#32, 0x17ffff73#32 ]

/-- Exposed persistent frozen `WorkerArg` struct (`{id, start, end}`) at `argAddr`. -/
@[expose] public def workerArgPts {Extra : Nat → Iris.GFunctor}
    (argAddr : BitVec 64) (w lo hi : Nat) : MtIPropFor Extra :=
  iprop(ptsTo64 argAddr .discard (BitVec.ofNat 64 w) ∗
        ptsTo64 (argAddr + 8#64) .discard (BitVec.ofNat 64 lo) ∗
        ptsTo64 (argAddr + 16#64) .discard (BitVec.ofNat 64 hi))

public instance instPersistentWorkerArgPts {Extra : Nat → Iris.GFunctor}
    (argAddr : BitVec 64) (w lo hi : Nat) :
    Persistent (workerArgPts (Extra := Extra) argAddr w lo hi) := by
  unfold workerArgPts; infer_instance

/-- Per-worker WaitGroup postcondition for `g_wg_pop`. -/
public def PopWorkerPost {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (g : CasGhost) (vals : List (BitVec 64)) (w : Fin g.workers) : MtIPropFor Extra :=
  iprop(∃ (popped : List Nat) (nexts : List (BitVec 32)),
    ⌜∀ k ∈ popped, k < g.n⌝ ∗
    ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 popped.length) ∗
    ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 (popped.map (fun k => vals.getD k 0#64))) ∗
    ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 (popped.map (fun k => vals.getD k 0#64))) ∗
    ghostHalf (g.γWcnt w) popped.length ∗
    sepBigMt (popped.map (setElem g.γPopped)) ∗
    shot g.γFrozen nexts ∗ shot g.γEmpty ())

public theorem PopWorkerPost_eq {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (g : CasGhost) (vals : List (BitVec 64)) (w : Fin g.workers) :
    PopWorkerPost (Extra := Extra) g vals w =
      iprop(∃ (popped : List Nat) (nexts : List (BitVec 32)),
        ⌜∀ k ∈ popped, k < g.n⌝ ∗
        ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (BitVec.ofNat 64 popped.length) ∗
        ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (sumU64 (popped.map (fun k => vals.getD k 0#64))) ∗
        ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) (xorU64 (popped.map (fun k => vals.getD k 0#64))) ∗
        ghostHalf (g.γWcnt w) popped.length ∗
        sepBigMt (popped.map (setElem g.γPopped)) ∗
        shot g.γFrozen nexts ∗ shot g.γEmpty ()) := by rfl

private theorem bv64_add_add (a b c d : BitVec 64) (h : b + c = d := by decide) :
    a + b + c = a + d := by rw [BitVec.add_assoc, h]

private theorem bv64_sub_sub (a b c d : BitVec 64) (h : b + c = d := by decide) :
    a - b - c = a - d := by rw [BitVec.sub_sub, h]

private theorem bv64_sub_add_sub (a b c d : BitVec 64) (h : b - c = d := by decide) :
    a - b + c = a - d := by
  rw [← h]; bv_omega

private theorem mod16_sub_const {sp c : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hc : c.toNat % 16 = 0 := by decide) : (sp - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

private theorem bigSepRange_snoc {Extra : Nat → Iris.GFunctor}
    (lo mid : Nat) (P : Nat → MtIPropFor Extra) (h : lo ≤ mid) :
    iprop(bigSepRange (Extra := Extra) lo mid P ∗ P mid) ⊢
      bigSepRange (Extra := Extra) lo (mid + 1) P := by
  have h1 : P mid ⊢ bigSepRange (Extra := Extra) mid (mid + 1) P := by
    refine BI.sep_emp.mpr.trans ?_
    rw [← bigSepRange_empty (lo := mid + 1) (hi := mid + 1) P (Nat.le_refl _)]
    exact bigSepRange_cons_mpr (lo := mid) (hi := mid + 1) P (by omega)
  exact (BI.sep_mono_right h1).trans (bigSepRange_join (a := lo) (b := mid) (c := mid + 1) P h (by omega))

private theorem wpStop_cw_pure {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {word : BitVec 32}
    {rb rb' : MachineRegs} (idx : Nat)
    (hget : ws[idx]? = some word)
    (hpc : pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc :=
  (BI.sep_mono_left (codeWords_lookup idx hget hpc)).trans (wpStop_pure_step halign heval)

private theorem wpStop_cw_pure_later {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {word : BitVec 32}
    {rb rb' : MachineRegs} (idx : Nat)
    (hget : ws[idx]? = some word)
    (hpc : pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ▷ (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  refine (BI.sep_mono_left (codeWords_lookup idx hget hpc)).trans ?_
  have h := wpStop_pure_step_later (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (E := E)
    (L := iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) halign heval
  refine Entails.trans ?_ h
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, hL⟩⟩⟩
  mt_splitl []; · mt_exact hcw
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hL]; · mt_exact hL
  mt_intro hK hreg'
  mt_specialize hK with hreg'
  mt_exact hK

local macro "cw_step " hCW:ident "," htr:ident "," hreg:ident "," base:term "," ws:term "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure (base := $base) (ws := $ws) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_intro $hregPat))

local macro "cw_step_later " hCW:ident "," htr:ident "," hreg:ident "," base:term "," ws:term "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure_later (base := $base) (ws := $ws) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_next
    mt_intro $hregPat))

local macro "pw_step " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step $hCW, $htr, $hreg, pushWorkerPc, pushWorkerWords, $idx, $hev)

local macro "qw_step " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step $hCW, $htr, $hreg, popWorkerPc, popWorkerWords, $idx, $hev)

local macro "qw_step_later " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step_later $hCW, $htr, $hreg, popWorkerPc, popWorkerWords, $idx, $hev)

private theorem ev_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) rfl rfl

private theorem ev_mov64 (pc : BitVec 64) (word : BitVec 32) (rd rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      readReg_W64, writeReg_W64, readReg64_xzr, BitVec.zero_or]
    simp)

private theorem ev_mov_zero (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr .xzr .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd 0#64) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      readReg_W64, writeReg_W64, readReg64_xzr, BitVec.zero_or]
    simp)

private theorem ev_mov32 (pc : BitVec 64) (word : BitVec 32) (rd rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W32 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (((rb.readReg64 rm).truncate 32).zeroExtend 64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift32,
      readReg_W32, writeReg_W32, readReg64_xzr]
    simp)

private theorem ev_adr (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (imm target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr false rd imm))
    (htgt : pc + imm = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, Bool.false_eq_true, ↓reduceIte, htgt])

private theorem ev_add_imm1 (pc : BitVec 64) (word : BitVec 32) (r : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .ADD r r 1#12 false)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 r (rb.readReg64 r + 1#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W64, writeReg_W64]
    rfl)

private theorem ev_add64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .ADD rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_eor64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .EOR rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn ^^^ rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_bl (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl off)) (htgt : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb.writeReg64 .x30 (pc + 4#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, htgt])

private theorem ev_b (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.b off)) (htgt : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, htgt])

private theorem ev_cmp_x20_x8 (pc : BitVec 64) (rb : MachineRegs) (a b : Nat)
    (ha : rb.x20 = BitVec.ofNat 64 a) (hb : rb.x8 = BitVec.ofNat 64 b)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64) :
    ∃ ps : PState, ps.c = decide (b ≤ a) ∧
      evalPureWord? pc 0xeb08029f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0xeb08029f#32 = some (.addSubShift .W64 .SUBS .xzr .x20 .x8 .LSL 0) := by decide
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b), ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.subPState_c]
    have hiff : ((BitVec.ofNat 64 b : BitVec 64) ≤ BitVec.ofNat 64 a) ↔ b ≤ a := by
      rw [BitVec.le_def]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
    exact decide_eq_decide.mpr hiff
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, readReg64_x20, readReg64_x8,
      ha, hb, writeReg_W64, writeReg64_xzr]
    simp [AtomSep.subPState]

private theorem ev_bhs (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .CS off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.c then pc + off else pc + 4#64, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hc : rb.pstate.c <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hc, ↓reduceIte, Bool.false_eq_true])

private theorem ev_blo (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .CC off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.c then pc + 4#64 else pc + off, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hc : rb.pstate.c <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hc, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false])

private theorem ev_cmn_w0_1 (pc : BitVec 64) (rb : MachineRegs) :
    ∃ ps : PState, ps.z = decide (rb.x0.truncate 32 = tsEmpty) ∧
      evalPureWord? pc 0x3100041f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0x3100041f#32 = some (.addSubImm .W32 .ADDS .xzr .x0 1#12 false) := by decide
  refine ⟨AtomSep.addPState (rb.x0.truncate 32) 1#32, ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.addPState_z, cmn_w_1_z_iff]
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W32, readReg64_x0,
      writeReg_W32, writeReg64_xzr]
    simp [AtomSep.addPState]

private theorem ev_beq (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .EQ off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.z then pc + off else pc + 4#64, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hz : rb.pstate.z <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, ↓reduceIte, Bool.false_eq_true])

private theorem ev_bne (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .NE off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.z then pc + 4#64 else pc + off, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hz : rb.pstate.z <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false])

private theorem ev_ubfiz_x8_x0_4 (pc : BitVec 64) (rb : MachineRegs) (idx : Nat)
    (hx0 : rb.x0 = (BitVec.ofNat 32 idx).zeroExtend 64) (hidx : idx < 2 ^ 32) :
    evalPureWord? pc 0xd37c7c08#32 rb = some (pc + 4#64, rb.writeReg64 .x8 (BitVec.ofNat 64 (16 * idx))) := by
  have hdec : Arm64.decode 0xd37c7c08#32 = some (.bitfield .W64 .UBFM .x8 .x0 60 31) := by decide
  have hbf : AsmCore.evalBitfield .W64 .UBFM rb.x8 ((BitVec.ofNat 32 idx).zeroExtend 64) 60 31 =
      BitVec.ofNat 64 (16 * idx) := by
    rw [AtomSep.BV.evalBitfield_W64_UBFM_ubfiz rb.x8 _ 60 31 32 4 (by omega) (by omega) (by omega) rfl rfl]
    have hsw : (((BitVec.ofNat 32 idx).zeroExtend 64).setWidth 32).setWidth 64 =
        (BitVec.ofNat 32 idx).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    rw [hsw]
    exact bv64_uxtw4_eq idx hidx
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalBitfieldPure, readReg_W64, readReg64_x8,
      readReg64_x0, hx0, hbf, writeReg_W64])

-- Hoisted pure evaluation lemmas
private theorem ev_pw_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000102#32 rb = some (if rb.pstate.c then pc + 32#64 else pc + 4#64, rb) :=
  ev_bhs pc 0x54000102#32 32#64 rb (by decide)
private theorem ev_pw_5 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003f3#32 rb = some (pc + 4#64, rb.writeReg64 .x19 (rb.readReg64 .x0)) :=
  ev_mov64 pc 0xaa0003f3#32 .x19 .x0 rb (by decide)
private theorem ev_pw_6 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x2a1403e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (((rb.readReg64 .x20).truncate 32).zeroExtend 64)) :=
  ev_mov32 pc 0x2a1403e0#32 .x0 .x20 rb (by decide)
private theorem ev_pw_7 (rb : MachineRegs) :
    evalPureWord? 0x10103d0#64 0x97ffffc9#32 rb = some (treiberPushPc, rb.writeReg64 .x30 (0x10103d0#64 + 4#64)) :=
  ev_bl 0x10103d0#64 0x97ffffc9#32 (treiberPushPc - 0x10103d0#64) treiberPushPc rb (by decide) (by decide)
private theorem ev_pw_9 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000694#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x20 + 1#64)) :=
  ev_add_imm1 pc 0x91000694#32 .x20 rb (by decide)
private theorem ev_pw_11 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54ffff63#32 rb = some (if rb.pstate.c then pc + 4#64 else pc + (-20#64), rb) :=
  ev_blo pc 0x54ffff63#32 (-20#64) rb (by decide)
private theorem ev_pw_14 (rb : MachineRegs) :
    evalPureWord? 0x10103ec#64 0x10181660#32 rb = some (0x10103ec#64 + 4#64, rb.writeReg64 .x0 gWgPushAddr) :=
  ev_adr 0x10103ec#64 0x10181660#32 .x0 (gWgPushAddr - 0x10103ec#64) gWgPushAddr rb (by decide) (by decide)
private theorem ev_pw_16 (rb : MachineRegs) :
    evalPureWord? 0x10103f4#64 0x17ffff9a#32 rb = some (mtWgDonePc, rb) :=
  ev_b 0x10103f4#64 0x17ffff9a#32 (mtWgDonePc - 0x10103f4#64) mtWgDonePc rb (by decide) (by decide)

private theorem ev_qw_4 (rb : MachineRegs) :
    evalPureWord? 0x1010408#64 0x97ffffd0#32 rb = some (treiberPopPc, rb.writeReg64 .x30 (0x1010408#64 + 4#64)) :=
  ev_bl 0x1010408#64 0x97ffffd0#32 (treiberPopPc - 0x1010408#64) treiberPopPc rb (by decide) (by decide)
private theorem ev_qw_6 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x540001e0#32 rb = some (if rb.pstate.z then pc + 60#64 else pc + 4#64, rb) :=
  ev_beq pc 0x540001e0#32 60#64 rb (by decide)
private theorem ev_qw_7 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f6#32 rb = some (pc + 4#64, rb.writeReg64 .x22 0#64) :=
  ev_mov_zero pc 0xaa1f03f6#32 .x22 rb (by decide)
private theorem ev_qw_8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 0#64) :=
  ev_mov_zero pc 0xaa1f03f5#32 .x21 rb (by decide)
private theorem ev_qw_9 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f4#32 rb = some (pc + 4#64, rb.writeReg64 .x20 0#64) :=
  ev_mov_zero pc 0xaa1f03f4#32 .x20 rb (by decide)
private theorem ev_qw_11 (rb : MachineRegs) :
    evalPureWord? 0x1010424#64 0x100814b7#32 rb = some (0x1010424#64 + 4#64, rb.writeReg64 .x23 gNodesAddr) :=
  ev_adr 0x1010424#64 0x100814b7#32 .x23 (gNodesAddr - 0x1010424#64) gNodesAddr rb (by decide) (by decide)
private theorem ev_qw_13 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x910006d6#32 rb = some (pc + 4#64, rb.writeReg64 .x22 (rb.readReg64 .x22 + 1#64)) :=
  ev_add_imm1 pc 0x910006d6#32 .x22 rb (by decide)
private theorem ev_qw_15 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b150115#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x8 + rb.readReg64 .x21)) :=
  ev_add64 pc 0x8b150115#32 .x21 .x8 .x21 rb (by decide)
private theorem ev_qw_16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xca140114#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x8 ^^^ rb.readReg64 .x20)) :=
  ev_eor64 pc 0xca140114#32 .x20 .x8 .x20 rb (by decide)
private theorem ev_qw_17 (rb : MachineRegs) :
    evalPureWord? 0x101043c#64 0x97ffffc3#32 rb = some (treiberPopPc, rb.writeReg64 .x30 (0x101043c#64 + 4#64)) :=
  ev_bl 0x101043c#64 0x97ffffc3#32 (treiberPopPc - 0x101043c#64) treiberPopPc rb (by decide) (by decide)
private theorem ev_qw_19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54ffff21#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + (-28#64), rb) :=
  ev_bne pc 0x54ffff21#32 (-28#64) rb (by decide)
private theorem ev_qw_20 (rb : MachineRegs) :
    evalPureWord? 0x1010448#64 0x14000004#32 rb = some (0x1010458#64, rb) :=
  ev_b 0x1010448#64 0x14000004#32 16#64 0x1010458#64 rb (by decide) (by decide)
private theorem ev_qw_25 (rb : MachineRegs) :
    evalPureWord? 0x101045c#64 0x10181328#32 rb = some (0x101045c#64 + 4#64, rb.writeReg64 .x8 gPopCntAddr) :=
  ev_adr 0x101045c#64 0x10181328#32 .x8 (gPopCntAddr - 0x101045c#64) gPopCntAddr rb (by decide) (by decide)
private theorem ev_qw_27 (rb : MachineRegs) :
    evalPureWord? 0x1010464#64 0x101815e0#32 rb = some (0x1010464#64 + 4#64, rb.writeReg64 .x0 gWgPopAddr) :=
  ev_adr 0x1010464#64 0x101815e0#32 .x0 (gWgPopAddr - 0x1010464#64) gWgPopAddr rb (by decide) (by decide)
private theorem ev_qw_30 (rb : MachineRegs) :
    evalPureWord? 0x1010470#64 0x10181388#32 rb = some (0x1010470#64 + 4#64, rb.writeReg64 .x8 gPopSumAddr) :=
  ev_adr 0x1010470#64 0x10181388#32 .x8 (gPopSumAddr - 0x1010470#64) gPopSumAddr rb (by decide) (by decide)
private theorem ev_qw_33 (rb : MachineRegs) :
    evalPureWord? 0x101047c#64 0x10181428#32 rb = some (0x101047c#64 + 4#64, rb.writeReg64 .x8 gPopXorAddr) :=
  ev_adr 0x101047c#64 0x10181428#32 .x8 (gPopXorAddr - 0x101047c#64) gPopXorAddr rb (by decide) (by decide)
private theorem ev_qw_38 (rb : MachineRegs) :
    evalPureWord? 0x1010490#64 0x17ffff73#32 rb = some (mtWgDonePc, rb) :=
  ev_b 0x1010490#64 0x17ffff73#32 (mtWgDonePc - 0x1010490#64) mtWgDonePc rb (by decide) (by decide)

private theorem idx_ne_tsEmpty {idx n : Nat} (hidx : idx < n) (hn_bound : n < 2 ^ 32 - 1)
    {v : BitVec 64} (hv : v = (BitVec.ofNat 32 idx).zeroExtend 64) :
    v.truncate 32 ≠ tsEmpty := by
  rw [hv]; unfold tsEmpty
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)] at this
  omega

private theorem bv64_trunc32_ofNat_small {i : Nat} (hi : i < 2 ^ 32) :
    (((BitVec.ofNat 64 i).truncate 32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi]

/-! ## 2. Parametric `push_worker(void *arg)` Specification (`0x10103b4`) -/

private theorem push_worker_epilogue
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N_wg_push : AtomSep.MtIris.Namespace}
    {g : CasGhost} {γPush : rt.WgHandle}
    {Qpush : Fin g.workers → MtIPropFor Extra}
    {w : Fin g.workers} {lo hi : Nat} {stackTop : BitVec 64}
    {childRb rbE : MachineRegs}
    (hQpush : Qpush w = bigSepRange lo hi (setElem g.γPushed))
    (hsp32 : (stackTop - 32#64).toNat % 16 = 0)
    (hspE : rbE.sp = stackTop - 32#64) :
    iprop(rt.RuntimeCode ∗ codeWords pushWorkerPc pushWorkerWords ∗
          rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗ erasedTrace ∗
          (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop childTid ⊤ childRb.x30) ∗
          regsOwnAt childTid rbE ∗ exclMonAt childTid none ∗
          ptsTo64 (stackTop - 32#64) (.own 1) childRb.x30 ∗
          ptsTo64 (stackTop - 32#64 + 16#64) (.own 1) childRb.x20 ∗
          ptsTo64 (stackTop - 32#64 + 24#64) (.own 1) childRb.x19 ∗
          rt.WgWorkerTok γPush w.val ∗
          bigSepRange lo hi (setElem g.γPushed)) ⊢
      wpStop Program.pureMem stop childTid ⊤ 0x10103e4#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hwg, ⟨#htr, ⟨hRet, ⟨hreg, ⟨hex, ⟨hs0, ⟨hs2, ⟨hs3, ⟨hwtok, hdone⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10103e4: ldp x20, x19, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x10103e4#64) (word := 0xa9414ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 16#64) (ea := stackTop - 32#64 + 16#64)
    (dq := .own 1) (v1 := childRb.x20) (v2 := childRb.x19) (rb := rbE)
    (by decide) (by decide) (fun _ => by rw [hspE]; exact hsp32) (by reg_proj [hspE]))
  rw [bv64_add_add (stackTop - 32#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 12 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hs2 hs3
  let rb12 := (rbE.writeReg64 .x20 childRb.x20).writeReg64 .x19 childRb.x19
  -- 0x10103e8: nop ; 0x10103ec: adr x0, gWgPushAddr
  pw_step hCW, htr, hreg, 13, (ev_nop 0x10103e8#64 rb12)
  pw_step hCW, htr, hreg, 14, (ev_pw_14 rb12)
  let rb14 := rb12.writeReg64 .x0 gWgPushAddr
  -- 0x10103f0: ldr x30, [sp], #0x20
  apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x10103f0#64) (word := 0xf84207fe#32)
    (rt := .x30) (rn := .sp) (off := 32#64) (ea := stackTop - 32#64)
    (dq := .own 1) (v := childRb.x30) (rb := rb14)
    (by decide) (by decide) (fun _ => by reg_proj [rb14, rb12, hspE]; exact hsp32) (by reg_proj [rb14, rb12, hspE]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 15 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro hreg hs0
  let rb15 := (rb14.writeReg64 .sp (stackTop - 32#64 + 32#64)).writeReg64 .x30 childRb.x30
  -- 0x10103f4: b mt_wg_done (tail call)
  pw_step hCW, htr, hreg, 16, (ev_pw_16 rb15)
  apply MtEnvsEntails.apply_entails (rt.wg_done_spec (N := N_wg_push) (wg := gWgPushAddr) (γ := γPush)
    (M := g.workers) (i := w) (Q := Qpush) (rb := rb15) (r := none)
    rfl CoPset.subseteq_top (by reg_proj [rb15, rb14]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hwg
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hwtok]; · mt_exact hwtok
  mt_splitl [hdone]; · rw [hQpush]; mt_exact hdone
  mt_intro %rbFinal _ hreg _
  rw [show rb15.x30 = childRb.x30 by reg_proj [rb15]]
  mt_specialize hRet with %rbFinal
  mt_apply hRet
  mt_splitl [hreg]; · mt_exact hreg
  mt_exact htr

private theorem push_worker_loop
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N_head N_wg_push : AtomSep.MtIris.Namespace}
    {g : CasGhost} {γPush : rt.WgHandle}
    {Qpush : Fin g.workers → MtIPropFor Extra}
    {w : Fin g.workers} {lo hi : Nat} {argAddr stackTop : BitVec 64}
    {childRb : MachineRegs}
    (hgNodes : g.gNodes = gNodesAddr)
    (hQpush : Qpush w = bigSepRange lo hi (setElem g.γPushed))
    (hhi_le : hi ≤ g.n) (hn_bound : g.n < 2 ^ 32 - 1)
    (hsp32 : (stackTop - 32#64).toNat % 16 = 0) :
    ∀ (rem i : Nat) (rbL : MachineRegs) (cBs : List (BitVec 8)),
      lo ≤ i → i + rem + 1 = hi → cBs.length = 32 →
      rbL.sp = stackTop - 32#64 → rbL.x19 = argAddr → rbL.x20 = BitVec.ofNat 64 i →
      iprop(rt.RuntimeCode ∗ codeWords treiberPushPc treiberPushWords ∗
            codeWords pushWorkerPc pushWorkerWords ∗
            rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
            rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗
            ptsTo64 (argAddr + 16#64) .discard (BitVec.ofNat 64 hi) ∗
            erasedTrace ∗
            (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
                  wpStop Program.pureMem stop childTid ⊤ childRb.x30) ∗
            regsOwnAt childTid rbL ∗ exclMonAt childTid none ∗
            ptsToBytes (stackTop - 64#64) (.own 1) cBs ∗
            ptsTo64 (stackTop - 32#64) (.own 1) childRb.x30 ∗
            ptsTo64 (stackTop - 32#64 + 16#64) (.own 1) childRb.x20 ∗
            ptsTo64 (stackTop - 32#64 + 24#64) (.own 1) childRb.x19 ∗
            rt.WgWorkerTok γPush w.val ∗
            bigSepRange lo i (setElem g.γPushed) ∗
            bigSepRange i hi (fun k => ptsTo32 (nodeNextAddr g.gNodes k) (.own 1) (-1#32))) ⊢
        wpStop Program.pureMem stop childTid ⊤ 0x10103cc#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  haveI := rt.persistent_WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush
  intro rem
  induction rem with
  | zero =>
    intro i rbL cBs hloi heq hcLen hspL hx19L hx20L
    have hi_lt : i < hi := by omega
    have hi_n : i < g.n := by omega
    mt_start as ⟨#hrt, ⟨#hPushC, ⟨#hCW, ⟨#hatom, ⟨#hwg, ⟨#hargHi, ⟨#htr, ⟨hRet, ⟨hreg, ⟨hex, ⟨hCStk, ⟨hs0, ⟨hs2, ⟨hs3, ⟨hwtok, ⟨hpushed, hrem⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (bigSepRange_cons_mp (lo := i) (hi := hi) (fun k => ptsTo32 (nodeNextAddr g.gNodes k) (.own 1) (-1#32)) hi_lt))
    mt_splitl [hrem]; · mt_exact hrem
    mt_intro ⟨hnext_i, _⟩
    -- 0x10103cc: mov w0, w20 ; 0x10103d0: bl treiber_push
    pw_step hCW, htr, hreg, 6, (ev_pw_6 0x10103cc#64 rbL)
    let rb6 := rbL.writeReg64 .x0 (((rbL.readReg64 .x20).truncate 32).zeroExtend 64)
    pw_step hCW, htr, hreg, 7, (ev_pw_7 rb6)
    let rbCall := rb6.writeReg64 .x30 0x10103d4#64
    have hx0_call : rbCall.x0.truncate 32 = BitVec.ofNat 32 i := by
      reg_proj [rbCall, rb6, hx20L]; exact bv64_trunc32_ofNat_small (by omega)
    have hsp_sub : rbCall.sp - 32#64 = stackTop - 64#64 := by
      reg_proj [rbCall, rb6, hspL]; exact bv64_sub_sub stackTop 32#64 32#64 64#64
    rw [← hsp_sub]
    apply MtEnvsEntails.apply_entails (treiber_push_spec (N_head := N_head) (E := ⊤) (g := g) (idx := i) (oldNext := -1#32)
      (stkBs := cBs) (rb := rbCall) (r := none) rt CoPset.subseteq_top hgNodes
      (by reg_proj [rbCall, rb6, hspL]; exact hsp32) hcLen hx0_call hi_n hn_bound)
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPushC
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hCStk]; · mt_exact hCStk
    mt_splitl [hnext_i]; · mt_exact hnext_i
    mt_intro %rbP %hcalP hreg hex _ helem_i
    rw [show rbCall.x30 = 0x10103d4#64 by reg_proj [rbCall]]
    have hspP : rbP.sp = stackTop - 32#64 := by rw [hcalP.sp_eq]; reg_proj [rbCall, rb6, hspL]
    have hx19P : rbP.x19 = argAddr := by rw [hcalP.1]; reg_proj [rbCall, rb6, hx19L]
    have hx20P : rbP.x20 = BitVec.ofNat 64 i := by rw [hcalP.2.1]; reg_proj [rbCall, rb6, hx20L]
    mt_apply (entails_cut (bigSepRange_snoc lo i (setElem g.γPushed) hloi))
    mt_splitl [hpushed, helem_i]; · mt_splitl [hpushed]; · mt_exact hpushed
                                    mt_exact helem_i
    mt_intro hpushed'
    rw [show i + 1 = hi by omega]
    -- 0x10103d4: ldr x8, [x19, #0x10]
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_offset (Extra := Extra) (pc := 0x10103d4#64) (word := 0xf9400a68#32)
      (rt := .x8) (rn := .x19) (off := 16#64) (ea := argAddr + 16#64)
      (dq := .discard) (v := BitVec.ofNat 64 hi) (rb := rbP)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [hx19P]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 8 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl []; · mt_exact hargHi
    mt_intro hreg _
    let rb8 := rbP.writeReg64 .x8 (BitVec.ofNat 64 hi)
    -- 0x10103d8: add x20, x20, #1
    pw_step hCW, htr, hreg, 9, (ev_pw_9 0x10103d8#64 rb8)
    let rb9 := rb8.writeReg64 .x20 (rb8.readReg64 .x20 + 1#64)
    have hx20_inc : rb9.x20 = BitVec.ofNat 64 (i + 1) := by
      reg_proj [rb9, rb8, hx20P]; rw [BitVec.ofNat_add]
    obtain ⟨ps1, hps1, hevalCmp1⟩ := ev_cmp_x20_x8 0x10103dc#64 rb9 (i + 1) hi hx20_inc (by reg_proj [rb9, rb8]) (by omega) (by omega)
    pw_step hCW, htr, hreg, 10, hevalCmp1
    let rbBlo := rb9.setPState ps1
    -- 0x10103e0: b.lo 0x10103cc (NOT taken since `i + 1 = hi`)
    have hblo_f : evalPureWord? 0x10103e0#64 0x54ffff63#32 rbBlo = some (0x10103e4#64, rbBlo) := by
      rw [ev_pw_11 0x10103e0#64 rbBlo]
      have hc : rbBlo.pstate.c = true := by rw [show rbBlo.pstate = ps1 by reg_proj [rbBlo], hps1]; exact decide_eq_true (by omega)
      rw [hc]; rfl
    pw_step hCW, htr, hreg, 11, hblo_f
    apply MtEnvsEntails.apply_entails (push_worker_epilogue rt (stop := stop) (childTid := childTid)
      (N_wg_push := N_wg_push) (g := g) (γPush := γPush) (Qpush := Qpush) (w := w) (lo := lo) (hi := hi)
      (stackTop := stackTop) (childRb := childRb) (rbE := rbBlo) hQpush hsp32 (by reg_proj [rbBlo, rb9, rb8, hspP]))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact htr
    mt_splitl [hRet]; · mt_exact hRet
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hwtok]; · mt_exact hwtok
    mt_exact hpushed'
  | succ rem' ih =>
    intro i rbL cBs hloi heq hcLen hspL hx19L hx20L
    have hi_lt : i < hi := by omega
    have hi_n : i < g.n := by omega
    mt_start as ⟨#hrt, ⟨#hPushC, ⟨#hCW, ⟨#hatom, ⟨#hwg, ⟨#hargHi, ⟨#htr, ⟨hRet, ⟨hreg, ⟨hex, ⟨hCStk, ⟨hs0, ⟨hs2, ⟨hs3, ⟨hwtok, ⟨hpushed, hrem⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (bigSepRange_cons_mp (lo := i) (hi := hi) (fun k => ptsTo32 (nodeNextAddr g.gNodes k) (.own 1) (-1#32)) hi_lt))
    mt_splitl [hrem]; · mt_exact hrem
    mt_intro ⟨hnext_i, hrem'⟩
    -- 0x10103cc: mov w0, w20 ; 0x10103d0: bl treiber_push
    pw_step hCW, htr, hreg, 6, (ev_pw_6 0x10103cc#64 rbL)
    let rb6 := rbL.writeReg64 .x0 (((rbL.readReg64 .x20).truncate 32).zeroExtend 64)
    pw_step hCW, htr, hreg, 7, (ev_pw_7 rb6)
    let rbCall := rb6.writeReg64 .x30 0x10103d4#64
    have hx0_call : rbCall.x0.truncate 32 = BitVec.ofNat 32 i := by
      reg_proj [rbCall, rb6, hx20L]; exact bv64_trunc32_ofNat_small (by omega)
    have hsp_sub : rbCall.sp - 32#64 = stackTop - 64#64 := by
      reg_proj [rbCall, rb6, hspL]; exact bv64_sub_sub stackTop 32#64 32#64 64#64
    rw [← hsp_sub]
    apply MtEnvsEntails.apply_entails (treiber_push_spec (N_head := N_head) (E := ⊤) (g := g) (idx := i) (oldNext := -1#32)
      (stkBs := cBs) (rb := rbCall) (r := none) rt CoPset.subseteq_top hgNodes
      (by reg_proj [rbCall, rb6, hspL]; exact hsp32) hcLen hx0_call hi_n hn_bound)
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPushC
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hCStk]; · mt_exact hCStk
    mt_splitl [hnext_i]; · mt_exact hnext_i
    mt_intro %rbP %hcalP hreg hex ⟨%cBs', ⟨%hcLen', hCStk'⟩⟩ helem_i
    rw [show rbCall.x30 = 0x10103d4#64 by reg_proj [rbCall], hsp_sub]
    have hspP : rbP.sp = stackTop - 32#64 := by rw [hcalP.sp_eq]; reg_proj [rbCall, rb6, hspL]
    have hx19P : rbP.x19 = argAddr := by rw [hcalP.1]; reg_proj [rbCall, rb6, hx19L]
    have hx20P : rbP.x20 = BitVec.ofNat 64 i := by rw [hcalP.2.1]; reg_proj [rbCall, rb6, hx20L]
    mt_apply (entails_cut (bigSepRange_snoc lo i (setElem g.γPushed) hloi))
    mt_splitl [hpushed, helem_i]; · mt_splitl [hpushed]; · mt_exact hpushed
                                    mt_exact helem_i
    mt_intro hpushed'
    -- 0x10103d4: ldr x8, [x19, #0x10]
    apply MtEnvsEntails.apply_entails (wpStop_ldr64_offset (Extra := Extra) (pc := 0x10103d4#64) (word := 0xf9400a68#32)
      (rt := .x8) (rn := .x19) (off := 16#64) (ea := argAddr + 16#64)
      (dq := .discard) (v := BitVec.ofNat 64 hi) (rb := rbP)
      (by decide) (by decide) (fun h => by cases h) (by reg_proj [hx19P]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 8 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl []; · mt_exact hargHi
    mt_intro hreg _
    let rb8 := rbP.writeReg64 .x8 (BitVec.ofNat 64 hi)
    -- 0x10103d8: add x20, x20, #1 ; 0x10103dc: cmp x20, x8
    pw_step hCW, htr, hreg, 9, (ev_pw_9 0x10103d8#64 rb8)
    let rb9 := rb8.writeReg64 .x20 (rb8.readReg64 .x20 + 1#64)
    have hx20_inc : rb9.x20 = BitVec.ofNat 64 (i + 1) := by
      reg_proj [rb9, rb8, hx20P]; rw [BitVec.ofNat_add]
    obtain ⟨ps1, hps1, hevalCmp1⟩ := ev_cmp_x20_x8 0x10103dc#64 rb9 (i + 1) hi hx20_inc (by reg_proj [rb9, rb8]) (by omega) (by omega)
    pw_step hCW, htr, hreg, 10, hevalCmp1
    let rbBlo := rb9.setPState ps1
    -- 0x10103e0: b.lo 0x10103cc (TAKEN since `i + 1 < hi`)
    have hblo_t : evalPureWord? 0x10103e0#64 0x54ffff63#32 rbBlo = some (0x10103cc#64, rbBlo) := by
      rw [ev_pw_11 0x10103e0#64 rbBlo]
      have hc : rbBlo.pstate.c = false := by rw [show rbBlo.pstate = ps1 by reg_proj [rbBlo], hps1]; exact decide_eq_false (by omega)
      rw [hc]; rfl
    pw_step hCW, htr, hreg, 11, hblo_t
    apply MtEnvsEntails.apply_entails (ih (i + 1) rbBlo cBs' (by omega) (by omega) hcLen'
      (by reg_proj [rbBlo, rb9, rb8, hspP]) (by reg_proj [rbBlo, rb9, rb8, hx19P])
      (by reg_proj [rbBlo, hx20_inc]))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPushC
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact hargHi
    mt_splitl []; · mt_exact htr
    mt_splitl [hRet]; · mt_exact hRet
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hCStk']; · mt_exact hCStk'
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hwtok]; · mt_exact hwtok
    mt_splitl [hpushed']; · mt_exact hpushed'
    mt_exact hrem'

public theorem push_worker_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N_head N_wg_push : AtomSep.MtIris.Namespace}
    {g : CasGhost} {γPush : rt.WgHandle}
    {Qpush : Fin g.workers → MtIPropFor Extra}
    {w : Fin g.workers} {lo hi : Nat} {argAddr stackTop : BitVec 64}
    {stackBytes : List (BitVec 8)} {childRb : MachineRegs}
    (hgNodes : g.gNodes = gNodesAddr)
    (hQpush : Qpush w = bigSepRange lo hi (setElem g.γPushed))
    (hlo_le : lo ≤ hi) (hhi_le : hi ≤ g.n) (hn_bound : g.n < 2 ^ 32 - 1)
    (hsp_align : stackTop.toNat % 16 = 0)
    (hx0 : childRb.x0 = argAddr) (hsp : childRb.sp = stackTop)
    (hlen : stackBytes.length = 8192) :
    iprop(rt.RuntimeCode ∗
          codeWords treiberPushPc treiberPushWords ∗
          codeWords pushWorkerPc pushWorkerWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
          rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗
          workerArgPts argAddr w.val lo hi ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          rt.WgWorkerTok γPush w.val ∗
          bigSepRange lo hi (fun k => ptsTo32 (nodeNextAddr g.gNodes k) (.own 1) (-1#32))) ⊢
      wpStop Program.pureMem stop childTid ⊤ pushWorkerPc := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  haveI := rt.persistent_WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush
  have hstk_carve : ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) stackBytes ⊢
      iprop((∃ calleeBs : List (BitVec 8), ⌜calleeBs.length = 32⌝ ∗ ptsToBytes (stackTop - 64#64) (.own 1) calleeBs) ∗
            (∃ s0 s1 s2 s3 : BitVec 64,
              ptsTo64 (stackTop - 32#64) (.own 1) s0 ∗ ptsTo64 (stackTop - 32#64 + 8#64) (.own 1) s1 ∗
              ptsTo64 (stackTop - 32#64 + 16#64) (.own 1) s2 ∗ ptsTo64 (stackTop - 32#64 + 24#64) (.own 1) s3)) := by
    rw [ptsToBytes_split_at (stackTop - 8192#64) (.own 1) stackBytes 8128 (by omega) (by omega),
        bv64_sub_add_sub stackTop 8192#64 8128#64 64#64]
    refine sep_elim_right.trans ?_
    let top64 := stackBytes.drop 8128
    have ht64 : top64.length = 64 := by simp [top64, List.length_drop, hlen]
    rw [ptsToBytes_split_at (stackTop - 64#64) (.own 1) top64 32 (by omega) (by omega),
        bv64_sub_add_sub stackTop 64#64 32#64 32#64]
    refine BI.sep_mono ?_ (ptsToBytes_split_32 (stackTop - 32#64) (top64.drop 32) (by simp [List.length_drop, ht64]))
    mt_start as hC
    mt_exists (top64.take 32)
    mt_splitl []; · mt_pure; simp [ht64]
    mt_exact hC
  mt_start as ⟨#hrt, ⟨#hPushC, ⟨#hCW, ⟨#hatom, ⟨#hwg, ⟨#harg, ⟨#htr, ⟨#hRet, ⟨hStk, ⟨hreg, ⟨hex, ⟨hwtok, hnodes⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hstk_carve); mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨⟨%calleeBs, ⟨%hcalleeLen, hCalStk⟩⟩, ⟨%s0, ⟨%s1, ⟨%s2, ⟨%s3, ⟨hs0, ⟨hs1, ⟨hs2, hs3⟩⟩⟩⟩⟩⟩⟩⟩
  have hsp32 : (stackTop - 32#64).toNat % 16 = 0 := mod16_sub_const hsp_align
  -- Prologue: 0x10103b4 str x30, [sp, #-0x20]!
  apply MtEnvsEntails.apply_entails (wpStop_str64_preIdx (Extra := Extra) (pc := 0x10103b4#64) (word := 0xf81e0ffe#32)
    (rt := .x30) (rn := .sp) (off := -32#64) (ea := stackTop - 32#64)
    (rb := childRb) (r := none) (old := s0)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp_align) (by reg_proj [hsp, BitVec.add_neg_eq_sub]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 0 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro hreg hex hs0
  let rb0 := childRb.writeReg64 .sp (stackTop - 32#64)
  -- 0x10103b8: stp x20, x19, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10103b8#64) (word := 0xa9014ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 16#64) (ea := stackTop - 32#64 + 16#64)
    (rb := rb0) (r := none) (old1 := s2) (old2 := s3)
    (by decide) (by decide) (fun _ => by reg_proj [rb0]; exact hsp32) (by reg_proj [rb0]))
  rw [bv64_add_add (stackTop - 32#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 1 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hex hs2 hs3
  rw [show childRb.readReg64 .x30 = childRb.x30 by reg_proj [],
      show rb0.readReg64 .x20 = childRb.x20 by reg_proj [rb0],
      show rb0.readReg64 .x19 = childRb.x19 by reg_proj [rb0]]
  -- 0x10103bc: ldp x20, x8, [x0, #0x8] from persistent `workerArgPts`
  have harg_split : workerArgPts (Extra := Extra) argAddr w.val lo hi ⊢
      iprop(ptsTo64 (argAddr + 8#64) .discard (BitVec.ofNat 64 lo) ∗
            ptsTo64 (argAddr + 8#64 + 8#64) .discard (BitVec.ofNat 64 hi)) := by
    unfold workerArgPts
    rw [bv64_add_add argAddr 8#64 8#64 16#64]
    mt_start as ⟨_, ⟨ha1, ha2⟩⟩
    mt_splitl [ha1]; · mt_exact ha1
    mt_exact ha2
  mt_apply (entails_cut harg_split); mt_splitl []; · mt_exact harg
  mt_intro ⟨#hargLo, #hargHi⟩
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x10103bc#64) (word := 0xa940a014#32)
    (rt1 := .x20) (rt2 := .x8) (rn := .x0) (off := 8#64) (ea := argAddr + 8#64)
    (dq := .discard) (v1 := BitVec.ofNat 64 lo) (v2 := BitVec.ofNat 64 hi) (rb := rb0)
    (by decide) (by decide) (fun h => by cases h) (by reg_proj [rb0, hx0]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := pushWorkerPc) (ws := pushWorkerWords) 2 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl []; · mt_exact hargLo
  mt_splitl []; · mt_exact hargHi
  mt_intro hreg _ _
  let rb2 := (rb0.writeReg64 .x20 (BitVec.ofNat 64 lo)).writeReg64 .x8 (BitVec.ofNat 64 hi)
  -- 0x10103c0: cmp x20, x8
  obtain ⟨ps0, hps0, hevalCmp0⟩ := ev_cmp_x20_x8 0x10103c0#64 rb2 lo hi (by reg_proj [rb2]) (by reg_proj [rb2]) (by omega) (by omega)
  pw_step hCW, htr, hreg, 3, hevalCmp0
  let rbBhs := rb2.setPState ps0
  -- 0x10103c4: b.hs 0x10103e4
  by_cases hlt : lo < hi
  · have hbhs_f : evalPureWord? 0x10103c4#64 0x54000102#32 rbBhs = some (0x10103c8#64, rbBhs) := by
      rw [ev_pw_4 0x10103c4#64 rbBhs]
      have hc : rbBhs.pstate.c = false := by rw [show rbBhs.pstate = ps0 by reg_proj [rbBhs], hps0]; exact decide_eq_false (by omega)
      rw [hc]; rfl
    pw_step hCW, htr, hreg, 4, hbhs_f
    -- 0x10103c8: mov x19, x0
    pw_step hCW, htr, hreg, 5, (ev_pw_5 0x10103c8#64 rbBhs)
    let rb5 := rbBhs.writeReg64 .x19 (rbBhs.readReg64 .x0)
    rw [bv64_add_add argAddr 8#64 8#64 16#64]
    apply MtEnvsEntails.apply_entails (push_worker_loop rt (stop := stop) (childTid := childTid)
      (N_head := N_head) (N_wg_push := N_wg_push) (g := g) (γPush := γPush) (Qpush := Qpush)
      (w := w) (lo := lo) (hi := hi) (argAddr := argAddr) (stackTop := stackTop) (childRb := childRb)
      hgNodes hQpush hhi_le hn_bound hsp32 (hi - lo - 1) lo rb5 calleeBs (Nat.le_refl lo) (by omega) hcalleeLen
      (by reg_proj [rb5, rbBhs, rb2, rb0]) (by reg_proj [rb5, rbBhs, rb2, rb0, hx0]) (by reg_proj [rb5, rbBhs, rb2]))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPushC
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact hargHi
    mt_splitl []; · mt_exact htr
    mt_splitl []; · mt_exact hRet
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hCalStk]; · mt_exact hCalStk
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hwtok]; · mt_exact hwtok
    mt_splitl []; · rw [bigSepRange_empty (lo := lo) (hi := lo) _ (Nat.le_refl _)]; exact MtEnvsEntails.emp_intro
    mt_exact hnodes
  · have hbhs_t : evalPureWord? 0x10103c4#64 0x54000102#32 rbBhs = some (0x10103e4#64, rbBhs) := by
      rw [ev_pw_4 0x10103c4#64 rbBhs]
      have hc : rbBhs.pstate.c = true := by rw [show rbBhs.pstate = ps0 by reg_proj [rbBhs], hps0]; exact decide_eq_true (by omega)
      rw [hc]; rfl
    pw_step hCW, htr, hreg, 4, hbhs_t
    apply MtEnvsEntails.apply_entails (push_worker_epilogue rt (stop := stop) (childTid := childTid)
      (N_wg_push := N_wg_push) (g := g) (γPush := γPush) (Qpush := Qpush) (w := w) (lo := lo) (hi := hi)
      (stackTop := stackTop) (childRb := childRb) (rbE := rbBhs) hQpush hsp32 (by reg_proj [rbBhs, rb2, rb0]))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact htr
    mt_splitl []; · mt_exact hRet
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hwtok]; · mt_exact hwtok
    rw [bigSepRange_empty (lo := lo) (hi := hi) (setElem g.γPushed) (by omega)]
    mt_frame

/-! ## 3. Parametric `pop_worker(void *arg)` Specification (`0x10103f8`) -/

private theorem pop_worker_epilogue
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N_wg_pop : AtomSep.MtIris.Namespace}
    {g : CasGhost} {vals : List (BitVec 64)} {γPop : rt.WgHandle}
    {w : Fin g.workers} {stackTop oldCnt oldSum oldXor : BitVec 64}
    {childRb rbE : MachineRegs} {popped : List Nat} {nexts : List (BitVec 32)}
    (hsp48 : (stackTop - 48#64).toNat % 16 = 0)
    (hw_shl3 : (BitVec.ofNat 64 w.val <<< 3) = BitVec.ofNat 64 (8 * w.val))
    (hpopLt : ∀ k ∈ popped, k < g.n)
    (hspE : rbE.sp = stackTop - 48#64)
    (hx19E : rbE.x19 = BitVec.ofNat 64 w.val)
    (hx22E : rbE.x22 = BitVec.ofNat 64 popped.length)
    (hx21E : rbE.x21 = sumU64 (popped.map (fun k => vals.getD k 0#64)))
    (hx20E : rbE.x20 = xorU64 (popped.map (fun k => vals.getD k 0#64))) :
    iprop(rt.RuntimeCode ∗ codeWords popWorkerPc popWorkerWords ∗
          rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗ erasedTrace ∗
          (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop childTid ⊤ childRb.x30) ∗
          regsOwnAt childTid rbE ∗ exclMonAt childTid none ∗
          ptsTo64 (stackTop - 48#64) (.own 1) childRb.x30 ∗
          ptsTo64 (stackTop - 48#64 + 8#64) (.own 1) childRb.x23 ∗
          ptsTo64 (stackTop - 48#64 + 16#64) (.own 1) childRb.x22 ∗
          ptsTo64 (stackTop - 48#64 + 24#64) (.own 1) childRb.x21 ∗
          ptsTo64 (stackTop - 48#64 + 32#64) (.own 1) childRb.x20 ∗
          ptsTo64 (stackTop - 48#64 + 40#64) (.own 1) childRb.x19 ∗
          rt.WgWorkerTok γPop w.val ∗
          ghostHalf (g.γWcnt w) popped.length ∗
          sepBigMt (popped.map (setElem g.γPopped)) ∗
          shot (Extra := Extra) g.γFrozen nexts ∗ shot (Extra := Extra) g.γEmpty () ∗
          ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldCnt ∗
          ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldSum ∗
          ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldXor) ⊢
      wpStop Program.pureMem stop childTid ⊤ 0x1010458#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals)
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hwg, ⟨#htr, ⟨hRet, ⟨hreg, ⟨hex, ⟨hs0, ⟨hs1, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hwtok, ⟨hwk, ⟨hseps, ⟨#hshF, ⟨#hshE, ⟨hcnt, ⟨hsum, hxor⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010458..0x1010464: nop; adr x8, gPopCntAddr; nop; adr x0, gWgPopAddr
  qw_step hCW, htr, hreg, 24, (ev_nop 0x1010458#64 rbE)
  qw_step hCW, htr, hreg, 25, (ev_qw_25 rbE)
  let rb25 := rbE.writeReg64 .x8 gPopCntAddr
  qw_step hCW, htr, hreg, 26, (ev_nop 0x1010460#64 rb25)
  qw_step hCW, htr, hreg, 27, (ev_qw_27 rb25)
  let rb27 := rb25.writeReg64 .x0 gWgPopAddr
  -- 0x1010468: str x22, [x8, x19, lsl #3]
  apply MtEnvsEntails.apply_entails (wpStop_str64_regOff3 (Extra := Extra) (pc := 0x1010468#64) (word := 0xf8337916#32)
    (rt := .x22) (rn := .x8) (rm := .x19) (ea := gPopCntAddr + BitVec.ofNat 64 (8 * w.val))
    (old := oldCnt) (rb := rb27) (r := none)
    (by decide) (by decide) (by decide) (by reg_proj [rb27, rb25, hx19E, hw_shl3]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 28 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hcnt]; · mt_exact hcnt
  mt_intro hreg hex hcnt
  -- 0x101046c..0x1010470: nop; adr x8, gPopSumAddr
  qw_step hCW, htr, hreg, 29, (ev_nop 0x101046c#64 rb27)
  qw_step hCW, htr, hreg, 30, (ev_qw_30 rb27)
  let rb30 := rb27.writeReg64 .x8 gPopSumAddr
  -- 0x1010474: str x21, [x8, x19, lsl #3]
  apply MtEnvsEntails.apply_entails (wpStop_str64_regOff3 (Extra := Extra) (pc := 0x1010474#64) (word := 0xf8337915#32)
    (rt := .x21) (rn := .x8) (rm := .x19) (ea := gPopSumAddr + BitVec.ofNat 64 (8 * w.val))
    (old := oldSum) (rb := rb30) (r := none)
    (by decide) (by decide) (by decide) (by reg_proj [rb30, rb27, rb25, hx19E, hw_shl3]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 31 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hsum]; · mt_exact hsum
  mt_intro hreg hex hsum
  -- 0x1010478..0x101047c: nop; adr x8, gPopXorAddr
  qw_step hCW, htr, hreg, 32, (ev_nop 0x1010478#64 rb30)
  qw_step hCW, htr, hreg, 33, (ev_qw_33 rb30)
  let rb33 := rb30.writeReg64 .x8 gPopXorAddr
  -- 0x1010480: str x20, [x8, x19, lsl #3]
  apply MtEnvsEntails.apply_entails (wpStop_str64_regOff3 (Extra := Extra) (pc := 0x1010480#64) (word := 0xf8337914#32)
    (rt := .x20) (rn := .x8) (rm := .x19) (ea := gPopXorAddr + BitVec.ofNat 64 (8 * w.val))
    (old := oldXor) (rb := rb33) (r := none)
    (by decide) (by decide) (by decide) (by reg_proj [rb33, rb30, rb27, rb25, hx19E, hw_shl3]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 34 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hxor]; · mt_exact hxor
  mt_intro hreg hex hxor
  -- 0x1010484: ldp x20, x19, [sp, #0x20]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x1010484#64) (word := 0xa9424ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 32#64) (ea := stackTop - 48#64 + 32#64)
    (dq := .own 1) (v1 := childRb.x20) (v2 := childRb.x19) (rb := rb33)
    (by decide) (by decide) (fun _ => by reg_proj [rb33, rb30, rb27, rb25, hspE]; exact hsp48)
    (by reg_proj [rb33, rb30, rb27, rb25, hspE]))
  rw [bv64_add_add (stackTop - 48#64) 32#64 8#64 40#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 35 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_intro hreg hs4 hs5
  let rb35 := (rb33.writeReg64 .x20 childRb.x20).writeReg64 .x19 childRb.x19
  -- 0x1010488: ldp x22, x21, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x1010488#64) (word := 0xa94157f6#32)
    (rt1 := .x22) (rt2 := .x21) (rn := .sp) (off := 16#64) (ea := stackTop - 48#64 + 16#64)
    (dq := .own 1) (v1 := childRb.x22) (v2 := childRb.x21) (rb := rb35)
    (by decide) (by decide) (fun _ => by reg_proj [rb35, rb33, rb30, rb27, rb25, hspE]; exact hsp48)
    (by reg_proj [rb35, rb33, rb30, rb27, rb25, hspE]))
  rw [bv64_add_add (stackTop - 48#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 36 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hs2 hs3
  let rb36 := (rb35.writeReg64 .x22 childRb.x22).writeReg64 .x21 childRb.x21
  -- 0x101048c: ldp x30, x23, [sp], #0x30
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_postIdx (Extra := Extra) (pc := 0x101048c#64) (word := 0xa8c35ffe#32)
    (rt1 := .x30) (rt2 := .x23) (rn := .sp) (off := 48#64) (ea := stackTop - 48#64)
    (dq := .own 1) (v1 := childRb.x30) (v2 := childRb.x23) (rb := rb36)
    (by decide) (by decide) (fun _ => by reg_proj [rb36, rb35, rb33, rb30, rb27, rb25, hspE]; exact hsp48)
    (by reg_proj [rb36, rb35, rb33, rb30, rb27, rb25, hspE]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 37 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs1]; · mt_exact hs1
  mt_intro hreg hs0 hs1
  let rb37 := ((rb36.writeReg64 .sp (stackTop - 48#64 + 48#64)).writeReg64 .x30 childRb.x30).writeReg64 .x23 childRb.x23
  -- 0x1010490: b mt_wg_done (tail call)
  qw_step hCW, htr, hreg, 38, (ev_qw_38 rb37)
  apply MtEnvsEntails.apply_entails (rt.wg_done_spec (N := N_wg_pop) (wg := gWgPopAddr) (γ := γPop)
    (M := g.workers) (i := w) (Q := PopWorkerPost g vals) (rb := rb37) (r := none)
    rfl CoPset.subseteq_top (by reg_proj [rb37, rb36, rb35, rb33, rb30, rb27]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hwg
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hwtok]; · mt_exact hwtok
  mt_splitl [hcnt, hsum, hxor, hwk, hseps]
  · unfold PopWorkerPost
    mt_exists popped, nexts
    mt_splitl []; · mt_pure; exact hpopLt
    rw [show rb27.readReg64 .x22 = BitVec.ofNat 64 popped.length by reg_proj [rb27, rb25, hx22E],
        show rb30.readReg64 .x21 = sumU64 (popped.map (fun k => vals.getD k 0#64)) by reg_proj [rb30, rb27, rb25, hx21E],
        show rb33.readReg64 .x20 = xorU64 (popped.map (fun k => vals.getD k 0#64)) by reg_proj [rb33, rb30, rb27, rb25, hx20E]]
    mt_splitl [hcnt]; · mt_exact hcnt
    mt_splitl [hsum]; · mt_exact hsum
    mt_splitl [hxor]; · mt_exact hxor
    mt_splitl [hwk]; · mt_exact hwk
    mt_splitl [hseps]; · mt_exact hseps
    mt_splitl []; · mt_exact hshF
    mt_exact hshE
  mt_intro %rbFinal _ hreg _
  rw [show rb37.x30 = childRb.x30 by reg_proj [rb37]]
  mt_specialize hRet with %rbFinal
  mt_apply hRet
  mt_splitl [hreg]; · mt_exact hreg
  mt_exact htr

private theorem pop_worker_loop
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N_head N_handoff N_wg_pop : AtomSep.MtIris.Namespace}
    {g : CasGhost} {vals : List (BitVec 64)} {γPop : rt.WgHandle}
    {w : Fin g.workers} {stackTop oldCnt oldSum oldXor : BitVec 64}
    {childRb : MachineRegs}
    (hsub_ho : N_handoff.mask ⊆ (⊤ : CoPset) \ N_head.mask)
    (hgNodes : g.gNodes = gNodesAddr)
    (hn_pos : 0 < g.n) (hn_bound : g.n < 2 ^ 32 - 1)
    (hsp48 : (stackTop - 48#64).toNat % 16 = 0)
    (hw_shl3 : (BitVec.ofNat 64 w.val <<< 3) = BitVec.ofNat 64 (8 * w.val)) :
    iprop(rt.RuntimeCode ∗ codeWords treiberPopPc treiberPopWords ∗
          codeWords popWorkerPc popWorkerWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ inv N_handoff.mask (handoffInv g) ∗
          nodesValFrozen g.gNodes g.n vals ∗
          rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗
          erasedTrace) ⊢
      iprop(∀ (rbL : MachineRegs) (popped : List Nat) (curIdx : Nat) (cBs : List (BitVec 8)),
        ⌜(∀ k ∈ popped, k < g.n) ∧ curIdx < g.n ∧ cBs.length = 48 ∧
         rbL.sp = stackTop - 48#64 ∧ rbL.x19 = BitVec.ofNat 64 w.val ∧
         rbL.x23 = gNodesAddr ∧
         rbL.x0 = (BitVec.ofNat 32 curIdx).zeroExtend 64 ∧
         rbL.x22 = BitVec.ofNat 64 popped.length ∧
         rbL.x21 = sumU64 (popped.map (fun k => vals.getD k 0#64)) ∧
         rbL.x20 = xorU64 (popped.map (fun k => vals.getD k 0#64))⌝ -∗
        regsOwnAt childTid rbL -∗ exclMonAt childTid none -∗
        ptsToBytes (stackTop - 96#64) (.own 1) cBs -∗
        ptsTo64 (stackTop - 48#64) (.own 1) childRb.x30 -∗
        ptsTo64 (stackTop - 48#64 + 8#64) (.own 1) childRb.x23 -∗
        ptsTo64 (stackTop - 48#64 + 16#64) (.own 1) childRb.x22 -∗
        ptsTo64 (stackTop - 48#64 + 24#64) (.own 1) childRb.x21 -∗
        ptsTo64 (stackTop - 48#64 + 32#64) (.own 1) childRb.x20 -∗
        ptsTo64 (stackTop - 48#64 + 40#64) (.own 1) childRb.x19 -∗
        rt.WgWorkerTok γPop w.val -∗
        ghostHalf (g.γWcnt w) (popped.length + 1) -∗
        setElem g.γPopped curIdx -∗
        sepBigMt (popped.map (setElem g.γPopped)) -∗
        ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldCnt -∗
        ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldSum -∗
        ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldXor -∗
        (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
              wpStop Program.pureMem stop childTid ⊤ childRb.x30) -∗
        wpStop Program.pureMem stop childTid ⊤ 0x1010428#64) := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  haveI := rt.persistent_WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals)
  mt_start as ⟨#hrt, ⟨#hPopC, ⟨#hCW, ⟨#hatom, ⟨#hho, ⟨#hvals, ⟨#hwg, #htr⟩⟩⟩⟩⟩⟩⟩
  mt_loeb as hIH
  mt_intro %rbL %popped %curIdx %cBs %hinvL hreg hex hCStk hs0 hs1 hs2 hs3 hs4 hs5 hwtok hwk helem hseps hcnt hsum hxor hRet
  obtain ⟨hpopLt, hcurLt, hcLen, hspL, hx19L, hx23L, hx0L, hx22L, hx21L, hx20L⟩ := hinvL
  -- 0x1010428: ubfiz x8, x0, #4, #32
  qw_step hCW, htr, hreg, 12, (ev_ubfiz_x8_x0_4 0x1010428#64 rbL curIdx hx0L (by omega))
  let rb12 := rbL.writeReg64 .x8 (BitVec.ofNat 64 (16 * curIdx))
  -- 0x101042c: add x22, x22, #1
  qw_step hCW, htr, hreg, 13, (ev_qw_13 0x101042c#64 rb12)
  let rb13 := rb12.writeReg64 .x22 (rb12.readReg64 .x22 + 1#64)
  -- 0x1010430: ldr x8, [x23, x8] from persistent `nodesValFrozen_lookup curIdx hcurLt`
  have hval_ea : rb13.readReg64 .x23 + rb13.readReg64 .x8 = nodeValAddr g.gNodes curIdx := by
    reg_proj [rb13, rb12, hx23L]; rw [← hgNodes]; rfl
  apply MtEnvsEntails.apply_entails (wpStop_ldr64_regOff0 (Extra := Extra) (pc := 0x1010430#64) (word := 0xf8686ae8#32)
    (rt := .x8) (rn := .x23) (rm := .x8) (ea := nodeValAddr g.gNodes curIdx)
    (dq := .discard) (v := vals.getD curIdx 0#64) (rb := rb13)
    (by decide) (by decide) (by decide) hval_ea)
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 14 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl []; · apply MtEnvsEntails.apply_entails (nodesValFrozen_lookup curIdx hcurLt); mt_exact hvals
  mt_intro hreg _
  let rb14 := rb13.writeReg64 .x8 (vals.getD curIdx 0#64)
  -- 0x1010434: add x21, x8, x21 ; 0x1010438: eor x20, x8, x20 ; 0x101043c: bl treiber_pop
  qw_step hCW, htr, hreg, 15, (ev_qw_15 0x1010434#64 rb14)
  let rb15 := rb14.writeReg64 .x21 (rb14.readReg64 .x8 + rb14.readReg64 .x21)
  qw_step hCW, htr, hreg, 16, (ev_qw_16 0x1010438#64 rb15)
  let rb16 := rb15.writeReg64 .x20 (rb15.readReg64 .x8 ^^^ rb15.readReg64 .x20)
  qw_step hCW, htr, hreg, 17, (ev_qw_17 rb16)
  let rbCall := rb16.writeReg64 .x30 0x1010440#64
  let popped' : List Nat := curIdx :: popped
  have hpopLt' : ∀ k ∈ popped', k < g.n := fun k hk => by
    cases List.mem_cons.mp hk with
    | inl heq => subst heq; exact hcurLt
    | inr hmem => exact hpopLt k hmem
  have hx22' : rbCall.x22 = BitVec.ofNat 64 popped'.length := by
    reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hx22L]; simp only [popped', List.length_cons, BitVec.ofNat_add]
  have hx21' : rbCall.x21 = sumU64 (popped'.map (fun k => vals.getD k 0#64)) := by
    reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hx21L]; simp only [popped', List.map_cons, sumU64_cons]
  have hx20' : rbCall.x20 = xorU64 (popped'.map (fun k => vals.getD k 0#64)) := by
    reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hx20L]; simp only [popped', List.map_cons, xorU64_cons]
  have hsp_sub' : rbCall.sp - 48#64 = stackTop - 96#64 := by
    reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hspL]; exact bv64_sub_sub stackTop 48#64 48#64 96#64
  rw [← hsp_sub']
  apply MtEnvsEntails.apply_entails (treiber_pop_spec (N_head := N_head) (N_handoff := N_handoff) (E := ⊤)
    (g := g) (w := w) (k := popped'.length) (stkBs := cBs) (rb := rbCall) (r := none)
    rt CoPset.subseteq_top hsub_ho hgNodes (by reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hspL]; exact hsp48) hcLen hn_pos hn_bound)
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hPopC
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact hho
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hCStk]; · mt_exact hCStk
  mt_splitl [hwk]; · exact_mod_cast (by mt_exact hwk)
  mt_intro %rbP %hcalP hreg hex ⟨%cBs', ⟨%hcLen', hCStk'⟩⟩ hresP
  rw [show rbCall.x30 = 0x1010440#64 by reg_proj [rbCall], hsp_sub']
  have hspP : rbP.sp = stackTop - 48#64 := by rw [hcalP.sp_eq]; reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hspL]
  have hx19P : rbP.x19 = BitVec.ofNat 64 w.val := by rw [hcalP.1]; reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hx19L]
  have hx20P : rbP.x20 = xorU64 (popped'.map (fun k => vals.getD k 0#64)) := hcalP.2.1.trans hx20'
  have hx21P : rbP.x21 = sumU64 (popped'.map (fun k => vals.getD k 0#64)) := hcalP.2.2.1.trans hx21'
  have hx22P : rbP.x22 = BitVec.ofNat 64 popped'.length := hcalP.2.2.2.1.trans hx22'
  have hx23P : rbP.x23 = gNodesAddr := by rw [hcalP.2.2.2.2.1]; reg_proj [rbCall, rb16, rb15, rb14, rb13, rb12, hx23L]
  -- 0x1010440: cmn w0, #0x1
  obtain ⟨psP, hpsP, hevalCmnP⟩ := ev_cmn_w0_1 0x1010440#64 rbP
  qw_step hCW, htr, hreg, 18, hevalCmnP
  let rbBne := rbP.setPState psP
  mt_cases hresP as (hEmptyP | hSomeP)
  · -- Stack empty: `b.ne 0x1010428` NOT taken -> `b 0x1010458` -> `pop_worker_epilogue`
    mt_cases hEmptyP as ⟨%hx0_e, ⟨hwk', ⟨%nexts, ⟨#hshF, #hshE⟩⟩⟩⟩
    have hbne_f : evalPureWord? 0x1010444#64 0x54ffff21#32 rbBne = some (0x1010448#64, rbBne) := by
      rw [ev_qw_19 0x1010444#64 rbBne]
      have hz : rbBne.pstate.z = true := by rw [show rbBne.pstate = psP by reg_proj [rbBne], hpsP, hx0_e]; rfl
      rw [hz]; rfl
    qw_step hCW, htr, hreg, 19, hbne_f
    qw_step hCW, htr, hreg, 20, (ev_qw_20 rbBne)
    apply MtEnvsEntails.apply_entails (pop_worker_epilogue rt (stop := stop) (childTid := childTid)
      (N_wg_pop := N_wg_pop) (g := g) (vals := vals) (γPop := γPop) (w := w)
      (stackTop := stackTop) (oldCnt := oldCnt) (oldSum := oldSum) (oldXor := oldXor)
      (childRb := childRb) (rbE := rbBne) (popped := popped') (nexts := nexts)
      hsp48 hw_shl3 hpopLt' (by reg_proj [rbBne, hspP]) (by reg_proj [rbBne, hx19P])
      (by reg_proj [rbBne, hx22P]) (by reg_proj [rbBne, hx21P]) (by reg_proj [rbBne, hx20P]))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact htr
    mt_splitl [hRet]; · mt_exact hRet
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs1]; · mt_exact hs1
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hs4]; · mt_exact hs4
    mt_splitl [hs5]; · mt_exact hs5
    mt_splitl [hwtok]; · mt_exact hwtok
    mt_splitl [hwk']; · mt_exact hwk'
    mt_splitl [helem, hseps]
    · dsimp only [popped']; rw [List.map_cons, sepBigMt_cons]
      mt_splitl [helem]; · mt_exact helem
      mt_exact hseps
    mt_splitl []; · mt_exact hshF
    mt_splitl []; · mt_exact hshE
    mt_splitl [hcnt]; · mt_exact hcnt
    mt_splitl [hsum]; · mt_exact hsum
    mt_exact hxor
  · -- Another node popped: `b.ne 0x1010428` TAKEN stripping `▷ PopLoop`
    mt_cases hSomeP as ⟨%nextIdx, ⟨%hnextPair, ⟨hwk1, helem'⟩⟩⟩
    obtain ⟨hnextLt, hx0_next⟩ := hnextPair
    have hne_next : rbP.x0.truncate 32 ≠ tsEmpty := idx_ne_tsEmpty hnextLt hn_bound hx0_next
    have hbne_t : evalPureWord? 0x1010444#64 0x54ffff21#32 rbBne = some (0x1010428#64, rbBne) := by
      rw [ev_qw_19 0x1010444#64 rbBne]
      have hz : rbBne.pstate.z = false := by rw [show rbBne.pstate = psP by reg_proj [rbBne], hpsP]; exact decide_eq_false hne_next
      rw [hz]; rfl
    qw_step_later hCW, htr, hreg, 19, hbne_t
    have hinv_next : (∀ k ∈ popped', k < g.n) ∧ nextIdx < g.n ∧ cBs'.length = 48 ∧
        rbBne.sp = stackTop - 48#64 ∧ rbBne.x19 = BitVec.ofNat 64 w.val ∧
        rbBne.x23 = gNodesAddr ∧
        rbBne.x0 = (BitVec.ofNat 32 nextIdx).zeroExtend 64 ∧
        rbBne.x22 = BitVec.ofNat 64 popped'.length ∧
        rbBne.x21 = sumU64 (popped'.map (fun k => vals.getD k 0#64)) ∧
        rbBne.x20 = xorU64 (popped'.map (fun k => vals.getD k 0#64)) :=
      ⟨hpopLt', hnextLt, hcLen', by reg_proj [rbBne, hspP], by reg_proj [rbBne, hx19P],
       by reg_proj [rbBne, hx23P], by reg_proj [rbBne, hx0_next], by reg_proj [rbBne, hx22P],
       by reg_proj [rbBne, hx21P], by reg_proj [rbBne, hx20P]⟩
    mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hinv_next))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hInvN
    mt_apply (entails_cut (show iprop(setElem (Extra := Extra) g.γPopped curIdx ∗
        sepBigMt (popped.map (setElem g.γPopped))) ⊢
        sepBigMt (popped'.map (setElem g.γPopped)) from .rfl))
    mt_splitl [helem, hseps]; · mt_splitl [helem]; · mt_exact helem
                                mt_exact hseps
    mt_intro hseps'
    mt_specialize hIH with %rbBne %popped' %nextIdx %cBs' hInvN hreg hex hCStk' hs0 hs1 hs2 hs3 hs4 hs5 hwtok hwk1 helem' hseps' hcnt hsum hxor hRet
    mt_frame

public theorem pop_worker_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} {N_head N_handoff N_wg_pop : AtomSep.MtIris.Namespace}
    {g : CasGhost} {vals : List (BitVec 64)} {γPop : rt.WgHandle}
    {w : Fin g.workers} {lo hi : Nat} {argAddr stackTop : BitVec 64}
    {oldCnt oldSum oldXor : BitVec 64}
    {stackBytes : List (BitVec 8)} {childRb : MachineRegs}
    (hsub_ho : N_handoff.mask ⊆ (⊤ : CoPset) \ N_head.mask)
    (hgNodes : g.gNodes = gNodesAddr)
    (hn_pos : 0 < g.n) (hn_bound : g.n < 2 ^ 32 - 1)
    (hw_bound : g.workers ≤ 4)
    (hsp_align : stackTop.toNat % 16 = 0)
    (hx0 : childRb.x0 = argAddr) (hsp : childRb.sp = stackTop)
    (hlen : stackBytes.length = 8192) :
    iprop(rt.RuntimeCode ∗
          codeWords treiberPopPc treiberPopWords ∗
          codeWords popWorkerPc popWorkerWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
          inv N_handoff.mask (handoffInv g) ∗
          nodesValFrozen g.gNodes g.n vals ∗
          rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗
          workerArgPts argAddr w.val lo hi ∗
          erasedTrace ∗
          (□ (∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
                wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
          ptsToBytes (stackTop - 8192#64) (.own 1) stackBytes ∗
          regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗
          rt.WgWorkerTok γPop w.val ∗
          ghostHalf (g.γWcnt w) 0 ∗
          ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldCnt ∗
          ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldSum ∗
          ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldXor) ⊢
      wpStop Program.pureMem stop childTid ⊤ popWorkerPc := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  haveI := rt.persistent_WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals)
  have hstk_carve : ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) stackBytes ⊢
      iprop((∃ calleeBs : List (BitVec 8), ⌜calleeBs.length = 48⌝ ∗ ptsToBytes (stackTop - 96#64) (.own 1) calleeBs) ∗
            (∃ s0 s1 s2 s3 s4 s5 : BitVec 64,
              ptsTo64 (stackTop - 48#64) (.own 1) s0 ∗ ptsTo64 (stackTop - 48#64 + 8#64) (.own 1) s1 ∗
              ptsTo64 (stackTop - 48#64 + 16#64) (.own 1) s2 ∗ ptsTo64 (stackTop - 48#64 + 24#64) (.own 1) s3 ∗
              ptsTo64 (stackTop - 48#64 + 32#64) (.own 1) s4 ∗ ptsTo64 (stackTop - 48#64 + 40#64) (.own 1) s5)) := by
    rw [ptsToBytes_split_at (stackTop - 8192#64) (.own 1) stackBytes 8096 (by omega) (by omega),
        bv64_sub_add_sub stackTop 8192#64 8096#64 96#64]
    refine sep_elim_right.trans ?_
    let top96 := stackBytes.drop 8096
    have ht96 : top96.length = 96 := by simp [top96, List.length_drop, hlen]
    rw [ptsToBytes_split_at (stackTop - 96#64) (.own 1) top96 48 (by omega) (by omega),
        bv64_sub_add_sub stackTop 96#64 48#64 48#64]
    refine BI.sep_mono ?_ (ptsToBytes_split_48 (stackTop - 48#64) (top96.drop 48) (by simp [List.length_drop, ht96]))
    mt_start as hC
    mt_exists (top96.take 48)
    mt_splitl []; · mt_pure; simp [ht96]
    mt_exact hC
  mt_start as ⟨#hrt, ⟨#hPopC, ⟨#hCW, ⟨#hatom, ⟨#hho, ⟨#hvals, ⟨#hwg, ⟨#harg, ⟨#htr, ⟨#hRet, ⟨hStk, ⟨hreg, ⟨hex, ⟨hwtok, ⟨hw0, ⟨hcnt, ⟨hsum, hxor⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hstk_carve); mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨⟨%calleeBs, ⟨%hcalleeLen, hCalStk⟩⟩, ⟨%s0, ⟨%s1, ⟨%s2, ⟨%s3, ⟨%s4, ⟨%s5, ⟨hs0, ⟨hs1, ⟨hs2, ⟨hs3, ⟨hs4, hs5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hsp48 : (stackTop - 48#64).toNat % 16 = 0 := mod16_sub_const hsp_align
  have hw_shl3 : (BitVec.ofNat 64 w.val <<< 3) = BitVec.ofNat 64 (8 * w.val) := by
    have hwlt : w.val < 4 := by have := w.isLt; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : w.val < 2 ^ 64), Nat.shiftLeft_eq, Nat.mul_comm w.val 8]
  -- Prologue: 0x10103f8 stp x30, x23, [sp, #-0x30]!
  apply MtEnvsEntails.apply_entails (wpStop_stp64_preIdx (Extra := Extra) (pc := 0x10103f8#64) (word := 0xa9bd5ffe#32)
    (rt1 := .x30) (rt2 := .x23) (rn := .sp) (off := -48#64) (ea := stackTop - 48#64)
    (rb := childRb) (r := none) (old1 := s0) (old2 := s1)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp_align) (by reg_proj [hsp, BitVec.add_neg_eq_sub]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 0 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs1]; · mt_exact hs1
  mt_intro hreg hex hs0 hs1
  let rb0 := childRb.writeReg64 .sp (stackTop - 48#64)
  -- 0x10103fc: stp x20, x19, [sp, #0x20]
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10103fc#64) (word := 0xa9024ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 32#64) (ea := stackTop - 48#64 + 32#64)
    (rb := rb0) (r := none) (old1 := s4) (old2 := s5)
    (by decide) (by decide) (fun _ => by reg_proj [rb0]; exact hsp48) (by reg_proj [rb0]))
  rw [bv64_add_add (stackTop - 48#64) 32#64 8#64 40#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 1 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_intro hreg hex hs4 hs5
  -- 0x1010400: ldr x19, [x0] from persistent `workerArgPts`
  have hargW_proj : workerArgPts (Extra := Extra) argAddr w.val lo hi ⊢
      ptsTo64 argAddr .discard (BitVec.ofNat 64 w.val) := by
    unfold workerArgPts; mt_start as ⟨h0, _⟩; mt_exact h0
  apply MtEnvsEntails.apply_entails (wpStop_ldr64_offset (Extra := Extra) (pc := 0x1010400#64) (word := 0xf9400013#32)
    (rt := .x19) (rn := .x0) (off := 0#64) (ea := argAddr)
    (dq := .discard) (v := BitVec.ofNat 64 w.val) (rb := rb0)
    (by decide) (by decide) (fun h => by cases h) (by reg_proj [rb0, hx0, BitVec.add_zero]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 2 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl []; · apply MtEnvsEntails.apply_entails hargW_proj; mt_exact harg
  mt_intro hreg _
  let rb2 := rb0.writeReg64 .x19 (BitVec.ofNat 64 w.val)
  -- 0x1010404: stp x22, x21, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x1010404#64) (word := 0xa90157f6#32)
    (rt1 := .x22) (rt2 := .x21) (rn := .sp) (off := 16#64) (ea := stackTop - 48#64 + 16#64)
    (rb := rb2) (r := none) (old1 := s2) (old2 := s3)
    (by decide) (by decide) (fun _ => by reg_proj [rb2, rb0]; exact hsp48) (by reg_proj [rb2, rb0]))
  rw [bv64_add_add (stackTop - 48#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := popWorkerPc) (ws := popWorkerWords) 3 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hex hs2 hs3
  rw [show childRb.readReg64 .x30 = childRb.x30 by reg_proj [],
      show childRb.readReg64 .x23 = childRb.x23 by reg_proj [],
      show rb0.readReg64 .x20 = childRb.x20 by reg_proj [rb0],
      show rb0.readReg64 .x19 = childRb.x19 by reg_proj [rb0],
      show rb2.readReg64 .x22 = childRb.x22 by reg_proj [rb2, rb0],
      show rb2.readReg64 .x21 = childRb.x21 by reg_proj [rb2, rb0]]
  -- 0x1010408: bl treiber_pop (first pop, k = 0)
  qw_step hCW, htr, hreg, 4, (ev_qw_4 rb2)
  let rbCall0 := rb2.writeReg64 .x30 0x101040c#64
  have hsp_sub : rbCall0.sp - 48#64 = stackTop - 96#64 := by
    reg_proj [rbCall0, rb2, rb0]; exact bv64_sub_sub stackTop 48#64 48#64 96#64
  rw [← hsp_sub]
  apply MtEnvsEntails.apply_entails (treiber_pop_spec (N_head := N_head) (N_handoff := N_handoff) (E := ⊤)
    (g := g) (w := w) (k := 0) (stkBs := calleeBs) (rb := rbCall0) (r := none)
    rt CoPset.subseteq_top hsub_ho hgNodes (by reg_proj [rbCall0, rb2, rb0]; exact hsp48) hcalleeLen hn_pos hn_bound)
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hPopC
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact hho
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hCalStk]; · mt_exact hCalStk
  mt_splitl [hw0]; · mt_exact hw0
  mt_intro %rbP0 %hcal0 hreg hex ⟨%cBs0, ⟨%hcLen0, hCStk0⟩⟩ hres0
  rw [show rbCall0.x30 = 0x101040c#64 by reg_proj [rbCall0], hsp_sub]
  have hspP0 : rbP0.sp = stackTop - 48#64 := by rw [hcal0.sp_eq]; reg_proj [rbCall0, rb2, rb0]
  have hx19P0 : rbP0.x19 = BitVec.ofNat 64 w.val := by rw [hcal0.1]; reg_proj [rbCall0, rb2]
  -- 0x101040c: cmn w0, #0x1
  obtain ⟨ps0, hps0, hevalCmn0⟩ := ev_cmn_w0_1 0x101040c#64 rbP0
  qw_step hCW, htr, hreg, 5, hevalCmn0
  let rbBeq0 := rbP0.setPState ps0
  mt_cases hres0 as (hEmpty0 | hSome0)
  · -- Empty on first pop: `b.eq 0x101044c` TAKEN -> zero x20/x21/x22 -> `pop_worker_epilogue` with `popped = []`
    mt_cases hEmpty0 as ⟨%hx0_e, ⟨hw0', ⟨%nexts, ⟨#hshF, #hshE⟩⟩⟩⟩
    have hbeq0_t : evalPureWord? 0x1010410#64 0x540001e0#32 rbBeq0 = some (0x101044c#64, rbBeq0) := by
      rw [ev_qw_6 0x1010410#64 rbBeq0]
      have hz : rbBeq0.pstate.z = true := by rw [show rbBeq0.pstate = ps0 by reg_proj [rbBeq0], hps0, hx0_e]; rfl
      rw [hz]; rfl
    qw_step hCW, htr, hreg, 6, hbeq0_t
    -- 0x101044c..0x1010454: mov x20, xzr; mov x21, xzr; mov x22, xzr
    qw_step hCW, htr, hreg, 21, (ev_qw_9 0x101044c#64 rbBeq0)
    let rb21 := rbBeq0.writeReg64 .x20 0#64
    qw_step hCW, htr, hreg, 22, (ev_qw_8 0x1010450#64 rb21)
    let rb22 := rb21.writeReg64 .x21 0#64
    qw_step hCW, htr, hreg, 23, (ev_qw_7 0x1010454#64 rb22)
    let rbE0 := rb22.writeReg64 .x22 0#64
    apply MtEnvsEntails.apply_entails (pop_worker_epilogue rt (stop := stop) (childTid := childTid)
      (N_wg_pop := N_wg_pop) (g := g) (vals := vals) (γPop := γPop) (w := w)
      (stackTop := stackTop) (oldCnt := oldCnt) (oldSum := oldSum) (oldXor := oldXor)
      (childRb := childRb) (rbE := rbE0) (popped := []) (nexts := nexts)
      hsp48 hw_shl3 (fun _ h => nomatch h)
      (by reg_proj [rbE0, rb22, rb21, rbBeq0, hspP0])
      (by reg_proj [rbE0, rb22, rb21, rbBeq0, hx19P0])
      (by reg_proj [rbE0]; rfl) (by reg_proj [rbE0, rb22]; rfl) (by reg_proj [rbE0, rb22, rb21]; rfl))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact htr
    mt_splitl []; · mt_exact hRet
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs1]; · mt_exact hs1
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hs4]; · mt_exact hs4
    mt_splitl [hs5]; · mt_exact hs5
    mt_splitl [hwtok]; · mt_exact hwtok
    mt_splitl [hw0']; · mt_exact hw0'
    mt_splitl []; · dsimp only [List.map, sepBigMt]; exact MtEnvsEntails.emp_intro
    mt_splitl []; · mt_exact hshF
    mt_splitl []; · mt_exact hshE
    mt_splitl [hcnt]; · mt_exact hcnt
    mt_splitl [hsum]; · mt_exact hsum
    mt_exact hxor
  · -- Non-empty on first pop: `b.eq 0x101044c` NOT taken -> enter `pop_worker_loop` at `0x1010428`
    mt_cases hSome0 as ⟨%idx0, ⟨%hidx0Pair, ⟨hw1, helem0⟩⟩⟩
    obtain ⟨hidx0, hx0_0⟩ := hidx0Pair
    have hne0 : rbP0.x0.truncate 32 ≠ tsEmpty := idx_ne_tsEmpty hidx0 hn_bound hx0_0
    have hbeq0_f : evalPureWord? 0x1010410#64 0x540001e0#32 rbBeq0 = some (0x1010414#64, rbBeq0) := by
      rw [ev_qw_6 0x1010410#64 rbBeq0]
      have hz : rbBeq0.pstate.z = false := by rw [show rbBeq0.pstate = ps0 by reg_proj [rbBeq0], hps0]; exact decide_eq_false hne0
      rw [hz]; rfl
    qw_step hCW, htr, hreg, 6, hbeq0_f
    -- 0x1010414..0x1010424: mov x22, 0; mov x21, 0; mov x20, 0; nop; adr x23, gNodesAddr
    qw_step hCW, htr, hreg, 7, (ev_qw_7 0x1010414#64 rbBeq0)
    let rb7 := rbBeq0.writeReg64 .x22 0#64
    qw_step hCW, htr, hreg, 8, (ev_qw_8 0x1010418#64 rb7)
    let rb8 := rb7.writeReg64 .x21 0#64
    qw_step hCW, htr, hreg, 9, (ev_qw_9 0x101041c#64 rb8)
    let rb9 := rb8.writeReg64 .x20 0#64
    qw_step hCW, htr, hreg, 10, (ev_nop 0x1010420#64 rb9)
    qw_step hCW, htr, hreg, 11, (ev_qw_11 rb9)
    let rbL0 := rb9.writeReg64 .x23 gNodesAddr
    have hinv0 : (∀ k ∈ ([] : List Nat), k < g.n) ∧ idx0 < g.n ∧ cBs0.length = 48 ∧
        rbL0.sp = stackTop - 48#64 ∧ rbL0.x19 = BitVec.ofNat 64 w.val ∧
        rbL0.x23 = gNodesAddr ∧
        rbL0.x0 = (BitVec.ofNat 32 idx0).zeroExtend 64 ∧
        rbL0.x22 = BitVec.ofNat 64 ([] : List Nat).length ∧
        rbL0.x21 = sumU64 (([] : List Nat).map (fun k => vals.getD k 0#64)) ∧
        rbL0.x20 = xorU64 (([] : List Nat).map (fun k => vals.getD k 0#64)) :=
      ⟨(fun _ h => nomatch h), hidx0, hcLen0,
       by reg_proj [rbL0, rb9, rb8, rb7, rbBeq0, hspP0],
       by reg_proj [rbL0, rb9, rb8, rb7, rbBeq0, hx19P0],
       by reg_proj [rbL0],
       by reg_proj [rbL0, rb9, rb8, rb7, rbBeq0, hx0_0],
       by reg_proj [rbL0, rb9, rb8, rb7]; rfl,
       by reg_proj [rbL0, rb9, rb8]; rfl,
       by reg_proj [rbL0, rb9]; rfl⟩
    mt_apply (entails_cut (pop_worker_loop rt (stop := stop) (childTid := childTid)
      (N_head := N_head) (N_handoff := N_handoff) (N_wg_pop := N_wg_pop)
      (g := g) (vals := vals) (γPop := γPop) (w := w)
      (stackTop := stackTop) (oldCnt := oldCnt) (oldSum := oldSum) (oldXor := oldXor)
      (childRb := childRb) hsub_ho hgNodes hn_pos hn_bound hsp48 hw_shl3))
    mt_splitl []
    · mt_splitl []; · mt_exact hrt
      mt_splitl []; · mt_exact hPopC
      mt_splitl []; · mt_exact hCW
      mt_splitl []; · mt_exact hatom
      mt_splitl []; · mt_exact hho
      mt_splitl []; · mt_exact hvals
      mt_splitl []; · mt_exact hwg
      mt_exact htr
    mt_intro hLoop
    mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hinv0))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hInv0
    mt_apply (entails_cut (show iprop(emp : MtIPropFor Extra) ⊢ sepBigMt (([] : List Nat).map (setElem g.γPopped)) from .rfl))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hseps0
    mt_apply (entails_cut (show iprop(∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
        wpStop Program.pureMem stop childTid ⊤ childRb.x30) ⊢
        iprop(∀ rb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid rb' ∗ erasedTrace) -∗
          wpStop Program.pureMem stop childTid ⊤ childRb.x30) from .rfl))
    mt_splitl []; · mt_exact hRet
    mt_intro hRetS
    mt_specialize hLoop with %rbL0 %([] : List Nat) %idx0 %cBs0 hInv0 hreg hex hCStk0 hs0 hs1 hs2 hs3 hs4 hs5 hwtok hw1 helem0 hseps0 hcnt hsum hxor hRetS
    mt_exact hLoop

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
