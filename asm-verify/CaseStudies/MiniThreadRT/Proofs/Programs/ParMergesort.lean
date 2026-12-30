/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.ParMergesortAtoms
import CaseStudies.MiniThreadRT.Generated.ParMergesortPlacement
import CaseStudies.MiniThreadRT.Proofs.Pure.Models
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesortHelpers
import CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesortCore
import ProofLib.Core.Process.FastElfCore
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import Iris.BI.DerivedLaws
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-!
# End-to-End Whole-Binary Multi-Threaded Proof for `par_mergesort`

Proves `CaseStudies.MiniThreadRT.ParMergesortPanicFreeStmt` (`ElfPartialRunsTo` on the frozen
static AArch64 `ET_EXEC` binary `par_mergesort_c.elf` under unmodified `Program.pureMem` with
`oom := fun _ _ => False` and `MtPanicFreePost`).

All program-level specifications (`par_mergesort_spec` in `ParMergesortCore.lean` and
`c_main_spec` below) are proved **parametrically over an abstract `rt : MiniThreadRTIface Extra
addrs`** from `Proofs.Runtime.Interface`, without unfolding `rt`'s predicates or importing any
internal runtime proof modules. Only the final whole-binary `ElfBridge` link theorem
`parMergesort_panicFree` instantiates `rt := miniThreadRTImpl parMergesortAddrs` and discharges
`rt.RuntimeCode` via `runtimeCode_of_atoms`, `mtRuntimeCodeFromAtoms_eq`, and the
`mt*Slot_of_codeAtom` bridges from `Proofs.Runtime.Impl`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs fragCodeAt fragSigAltStack fragSigMask fragStdin fragStdout fragStderr fragFsEntries)
open AtomSep.MtIris
open Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.ParMergesort
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Concrete ELF Layout & `ParMergesortEnv` -/

private abbrev mtReadStdinLimitPc : BitVec 64 := 0x10101d4#64
private abbrev startPc : BitVec 64 := 0x1010210#64
private abbrev mtMergeU64Pc : BitVec 64 := 0x1010220#64
private abbrev mtSortU64Pc : BitVec 64 := 0x10102bc#64
private abbrev mtWgInitPc : BitVec 64 := 0x1010340#64
private abbrev mtWgAddPc : BitVec 64 := 0x1010348#64
private abbrev mtWgDonePc : BitVec 64 := 0x1010350#64
private abbrev mtWgWaitPc : BitVec 64 := 0x1010374#64
private abbrev mtSpawnPc : BitVec 64 := 0x10103a0#64
private abbrev parSortWorkerPc : BitVec 64 := 0x10103e8#64
private abbrev parMergesortPc : BitVec 64 := 0x101040c#64
private abbrev isSortedU64Pc : BitVec 64 := 0x1010560#64
private abbrev eqU64Pc : BitVec 64 := 0x1010598#64
private abbrev cMainPc : BitVec 64 := 0x10105c4#64

private abbrev gWgsAddr : BitVec 64 := 0x10206a0#64
private abbrev gArgsAddr : BitVec 64 := 0x10206e0#64
private abbrev gStacksAddr : BitVec 64 := 0x1020940#64
private abbrev gDataAddr : BitVec 64 := 0x103e940#64
private abbrev gParAddr : BitVec 64 := 0x104e940#64
private abbrev gRefAddr : BitVec 64 := 0x105e940#64
private abbrev gTmpAddr : BitVec 64 := 0x106e940#64
private abbrev gRefTmpAddr : BitVec 64 := 0x107e940#64

private def concreteEnv : ParMergesortEnv where
  workerPc := parSortWorkerPc
  parSortPc := parMergesortPc
  sortPc := mtSortU64Pc
  mergePc := mtMergeU64Pc
  wgInitPc := mtWgInitPc
  wgAddPc := mtWgAddPc
  wgDonePc := mtWgDonePc
  wgWaitPc := mtWgWaitPc
  spawnPc := mtSpawnPc
  gWgs := gWgsAddr
  gArgs := gArgsAddr
  gStacks := gStacksAddr
  wWorkerCall := 0x94000004#32
  wWorkerDone := 0x17ffffd2#32
  wAdrpWgs := 0xd503201f#32
  wAddWgs := 0x10081188#32
  wBlWgInit := 0x97ffffb1#32
  wBlWgAdd := 0x97ffffb0#32
  wAdrpArgs := 0xd503201f#32
  wAddArgs := 0x10081269#32
  wAdrpStacks := 0xd503201f#32
  wAddStacks := 0x10082509#32
  wAdrpWorker := 0xd503201f#32
  wAddWorker := 0x10fff9a0#32
  wBlSpawn := 0x97ffffb5#32
  wBlSelf := 0x97ffffc9#32
  wBlWgWait := 0x97ffffa1#32
  wBlSort1 := 0x97ffff6e#32
  wBlSort2 := 0x97ffff69#32
  wBlMerge := 0x97ffff3c#32

private theorem bv_add_eq {p a b c : BitVec 64} (h : a + b = c) : p + a + b = p + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_sub_add_sub_eq {p a b c : BitVec 64} (h : a - b = c) : p - a + b = p - c := by
  subst h
  calc p - a + b = p + (-a) + b := by rw [BitVec.sub_eq_add_neg]
    _ = p + (b + (-a)) := by rw [BitVec.add_assoc, BitVec.add_comm (-a) b]
    _ = p + (b - a) := by rw [← BitVec.sub_eq_add_neg]
    _ = p + -(a - b) := by rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm b (-a)]
    _ = p - (a - b) := by rw [← BitVec.sub_eq_add_neg]

private theorem bv_sub_sub_eq {p a b c : BitVec 64} (h : a + b = c) : p - a - b = p - c := by
  subst h
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.neg_add, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem bv_add_neg_eq (p c : BitVec 64) : p + (-c) = p - c := by
  rw [BitVec.sub_eq_add_neg]

private theorem mod16_sub_const {x c : BitVec 64}
    (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) : (x - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

private theorem adrPairAt_nop_adr {pc target : BitVec 64} {w1 : BitVec 32} {rd : Reg}
    (h1 : Arm64.decode w1 = some (.adr false rd (target - (pc + 4#64)))) :
    AdrPairAt pc 0xd503201f#32 w1 rd target :=
  Or.inr ⟨by decide, target - (pc + 4#64), h1, by rw [BitVec.add_comm (pc + 4#64), BitVec.sub_add_cancel]⟩

private theorem cMainPc_align : cMainPc.toNat % 4 = 0 := by decide
private theorem cMainPc_off_align (k : Nat) :
    (cMainPc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 :=
  mod4_add cMainPc_align (by rw [BitVec.toNat_ofNat]; omega)

private theorem writeReg64_ow_x0  (rb : MachineRegs) (v1 v2 : BitVec 64) : (rb.writeReg64 .x0  v1).writeReg64 .x0  v2 = rb.writeReg64 .x0  v2 := by cases rb; rfl
private theorem writeReg64_ow_x1  (rb : MachineRegs) (v1 v2 : BitVec 64) : (rb.writeReg64 .x1  v1).writeReg64 .x1  v2 = rb.writeReg64 .x1  v2 := by cases rb; rfl
private theorem writeReg64_ow_x8  (rb : MachineRegs) (v1 v2 : BitVec 64) : (rb.writeReg64 .x8  v1).writeReg64 .x8  v2 = rb.writeReg64 .x8  v2 := by cases rb; rfl
private theorem writeReg64_ow_x9  (rb : MachineRegs) (v1 v2 : BitVec 64) : (rb.writeReg64 .x9  v1).writeReg64 .x9  v2 = rb.writeReg64 .x9  v2 := by cases rb; rfl
private theorem writeReg64_ow_x10 (rb : MachineRegs) (v1 v2 : BitVec 64) : (rb.writeReg64 .x10 v1).writeReg64 .x10 v2 = rb.writeReg64 .x10 v2 := by cases rb; rfl
private theorem writeReg64_ow_x20 (rb : MachineRegs) (v1 v2 : BitVec 64) : (rb.writeReg64 .x20 v1).writeReg64 .x20 v2 = rb.writeReg64 .x20 v2 := by cases rb; rfl

private theorem entails_cut_pure {Extra : Nat → Iris.GFunctor} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ) : iprop(⌜φ⌝ -∗ Q) ⊢ Q := by
  mt_start as hK; mt_apply hK; mt_pure; exact h

private theorem mt_sep_emp_eq {Extra : Nat → Iris.GFunctor} (A : MtIPropFor Extra) :
    iprop(A ∗ emp) = A := by
  rw [mtIProp_eq_of_bientails sep_comm, mt_emp_sep_eq]

private theorem evalPureWord_mov64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rm : Reg}
    {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hrm : rb.readReg64 rm = v) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    Arm64.shiftVal, Arm64.shift64, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    readReg_W64, writeReg_W64, readReg64_xzr, hrm, Nat.zero_mod, BitVec.shiftLeft_zero,
    BitVec.zero_or, Bool.false_eq_true, hpc]

private theorem evalPureWord_zero32 {pc pc' : BitVec 64} {w : BitVec 32} {rd : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.logicalShift .W32 .ORR rd .xzr .xzr .LSL 0))
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd 0#64) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    Arm64.shiftVal, Arm64.shift32, AtomSep.evalLogicalPure, AtomSep.applyOptPState,
    readReg_W32, writeReg_W32, readReg64_xzr, Bool.false_eq_true, hpc]
  rfl

private theorem evalPureWord_movz32_lsl16 {pc pc' : BitVec 64} {w : BitVec 32} {rd : Reg}
    {imm : BitVec 16} {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm 16))
    (hv : (((imm.zeroExtend 64) <<< 16).truncate 32).zeroExtend 64 = v) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    writeReg_W32, hv, hpc]

private theorem evalPureWord_subsImm64 {pc pc' : BitVec 64} {w : BitVec 32} {rd rn : Reg}
    {imm : BitVec 12} {rb : MachineRegs} (vn : BitVec 64)
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUBS rd rn imm false))
    (hrn : rb.readReg64 rn = vn) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', (rb.writeReg64 rd (vn - imm.zeroExtend 64)).setPState
      (AtomSep.subPState vn (imm.zeroExtend 64))) := by
  dsimp only [evalPureWord?]; rw [hdec]
  dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState]
  rw [readReg_W64, writeReg_W64, hrn, hpc]
  rfl

private theorem evalPureWord_bl {pc pc' imm tgt : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bl imm))
    (htgt : pc + imm = tgt) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (tgt, rb.writeReg64 .x30 pc') := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, htgt, hpc]

private theorem evalPureWord_ret {pc : BitVec 64} (tgt : BitVec 64) {w : BitVec 32}
    {rb : MachineRegs} (hdec : Arm64.decode w = some (.ret .x30)) (hx30 : rb.readReg64 .x30 = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hx30]

private theorem evalPureWord_bCond_false {pc pc' imm : BitVec 64} {w : BitVec 32}
    {cond} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cond imm))
    (hcond : AsmCore.ConditionHolds cond rb.pstate = false) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hcond, Bool.false_eq_true, hpc]

private theorem evalPureWord_bCond_true {pc tgt imm : BitVec 64} {w : BitVec 32}
    {cond} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.bCond cond imm))
    (hcond : AsmCore.ConditionHolds cond rb.pstate = true) (htgt : pc + imm = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hcond, htgt]

private theorem evalPureWord_cbz64_taken {pc tgt imm : BitVec 64} {w : BitVec 32} {rt : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.cbz .W64 false rt imm))
    (hrt : rb.readReg64 rt = 0#64) (htgt : pc + imm = tgt) :
    evalPureWord? pc w rb = some (tgt, rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, readReg_W64, hrt,
    beq_self_eq_true, Bool.false_eq_true, htgt]

private theorem evalPureWord_cbz64_notTaken {pc pc' imm : BitVec 64} {w : BitVec 32} {rt : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.cbz .W64 false rt imm))
    (hrt : rb.readReg64 rt ≠ 0#64) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, readReg_W64,
    beq_false_of_ne hrt, Bool.false_eq_true, hpc]

private theorem evalPureWord_cbz32_one {pc pc' imm : BitVec 64} {w : BitVec 32} {rt : Reg}
    {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.cbz .W32 false rt imm))
    (hrt : rb.readReg64 rt = 1#64) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  dsimp only [evalPureWord?]; rw [hdec]
  simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, readReg_W32, hrt, hpc]
  rfl

/-- Exact 52 linked machine words of `c_main` in `par_mergesort_c.elf`. -/
private def cMainWords : List (BitVec 32) :=
  [ 0xf81e0ffe#32, 0xd503201f#32, 0x10171ba0#32, 0x52a00021#32,
    0xa9014ff4#32, 0x97fffeff#32, 0xd343fc13#32, 0xb40004f3#32,
    0xd503201f#32, 0x10171ac8#32, 0xd503201f#32, 0x101f1a89#32,
    0xd503201f#32, 0x10271a4a#32, 0xaa1303eb#32, 0xf840850c#32,
    0xf100056b#32, 0xf800852c#32, 0xf800854c#32, 0x54ffff81#32,
    0xd503201f#32, 0x101f1954#32, 0xd503201f#32, 0x102f1901#32,
    0xaa1403e0#32, 0xaa1303e2#32, 0x2a1f03e3#32, 0x2a1f03e4#32,
    0x97ffff76#32, 0xd503201f#32, 0x10271820#32, 0xd503201f#32,
    0x103717e1#32, 0xaa1303e2#32, 0x97ffff1c#32, 0xaa1403e0#32,
    0xaa1303e1#32, 0x97ffffc2#32, 0x34000160#32, 0xd503201f#32,
    0x101f16e0#32, 0xd503201f#32, 0x102716a1#32, 0xaa1303e2#32,
    0x97ffffc9#32, 0x34000080#32, 0xa9414ff4#32, 0xf84207fe#32,
    0xd65f03c0#32, 0xd503201f#32, 0x10f7d660#32, 0x97fffebc#32 ]

local macro "cm_pure" hCode:ident hEr:ident hR:ident idx:term:max hev:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_pure_at cMainPc cMainWords $idx _ (cMainPc_off_align $idx) rfl $hev)
    mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

local macro "cm_adrp" hCode:ident hEr:ident hR:ident idx:term:max w1:term:max rd:term:max tgt:term:max rb:term:max ow:ident : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_adrPair cMainPc cMainWords $idx 0xd503201f#32 $w1 $rd $tgt $rb
      cMainPc_align rfl rfl (adrPairAt_nop_adr (by decide))
      (fun _ => by reg_proj []) ($ow $rb))
    mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

/-! ## 2. Pure, Epilogue & Copy-Loop Helpers for `c_main` -/

private theorem split_zero_buf_u64s {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (n : Nat) (hn : n ≤ 8192) :
    ptsToBytes (Extra := Extra) addr (.own 1) (List.replicate 65536 0#8) ⊢
      ptsToU64s addr (.own 1) (List.replicate n 0#64) := by
  have h1 : 65536 = 8 * n + (65536 - 8 * n) := by omega
  rw [h1, ptsToBytes_replicate_split addr (.own 1) 0#8 (8 * n) (65536 - 8 * n) (by omega),
      ptsToU64s_of_ptsToBytes_zero]
  exact sep_elim_left

private theorem split_data_buf_u64s {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (buf : List (BitVec 8)) (n : Nat)
    (hlen : buf.length = 65536) (hn : n ≤ 8192) :
    ptsToBytes (Extra := Extra) addr (.own 1) buf ⊢
      ptsToU64s addr (.own 1) (bytesToU64s (buf.take (8 * n))) := by
  rw [ptsToBytes_split_at addr (.own 1) buf (8 * n) (by omega) (by omega)]
  have h8 : (buf.take (8 * n)).length % 8 = 0 := by
    rw [List.length_take, hlen, Nat.min_eq_left (by omega)]; omega
  rw [ptsToU64s_of_ptsToBytes addr (.own 1) (buf.take (8 * n)) h8]
  exact sep_elim_left

private theorem c_main_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {sp0 retPc s19 s20 pad : BitVec 64} {rb : MachineRegs}
    (hsp : rb.sp = sp0 - 0x20#64) (hsp16 : sp0.toNat % 16 = 0) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          ptsTo64 (sp0 - 0x20#64) (.own 1) retPc ∗
          ptsTo64 (sp0 - 0x18#64) (.own 1) pad ∗
          ptsTo64 (sp0 - 0x10#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x08#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs,
            regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E retPc)) ⊢
      wpStop Program.pureMem stop tid E (cMainPc + 0xb8#64) := by
  have hsp'16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; exact mod16_sub_const hsp16 (by decide)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, hK⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_step_one (wpOneStep_ldp64_offset (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := cMainPc + 0xb8#64) (ea := sp0 - 0x10#64) (off := 0x10#64)
    (word := 0xa9414ff4#32) (v1 := s20) (v2 := s19) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (dq := .own 1) (rb := rb) (cMainPc_off_align 46) (by decide) (fun _ => hsp'16)
    (by rw [readReg64_sp, hsp]; exact bv_sub_add_sub_eq (a := 0x20#64) (b := 0x10#64) (c := 0x10#64) rfl)))
  mt_splitl [hR, hS2, hS3]
  · mt_splitl []
    · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 46 rfl rfl)
      mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hS2]; · mt_exact hS2
    rw [bv_sub_add_sub_eq (a := 0x10#64) (b := 8#64) (c := 0x08#64) rfl]; mt_exact hS3
  · mt_modintro; mt_intro ⟨hR, ⟨hS2, hS3⟩⟩
    let rb1 := (rb.writeReg64 .x20 s20).writeReg64 .x19 s19
    have hrb1Sp : rb1.sp = sp0 - 0x20#64 := by reg_proj [rb1, hsp]
    have hrb1Sp16 : rb1.sp.toNat % 16 = 0 := by rw [hrb1Sp]; exact mod16_sub_const hsp16 (by decide)
    mt_apply (wpStop_pc_eq (rfl : cMainPc + 0xb8#64 + 4#64 = cMainPc + 0xbc#64))
    mt_apply (wpStop_step_one (wpOneStep_ldr64_postIdx (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
      (pc := cMainPc + 0xbc#64) (ea := sp0 - 0x20#64) (off := 0x20#64)
      (word := 0xf84207fe#32) (v := retPc) (rn := .sp) (rt := .x30)
      (dq := .own 1) (rb := rb1) (cMainPc_off_align 47) (by decide) (fun _ => hrb1Sp16)
      (by rw [readReg64_sp, hrb1Sp])))
    mt_splitl [hR, hS0]
    · mt_splitl []
      · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 47 rfl rfl)
        mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_exact hS0
    · mt_modintro; mt_intro ⟨hR, hS0⟩
      let rb2 := (rb1.writeReg64 .sp (sp0 - 0x20#64 + 0x20#64)).writeReg64 .x30 retPc
      have hev48 := evalPureWord_ret retPc (pc := cMainPc + BitVec.ofNat 64 (4 * 48)) (rb := rb2)
        (by decide : Arm64.decode 0xd65f03c0#32 = some (.ret .x30)) (by reg_proj [rb2])
      mt_apply (wpStop_pc_eq (rfl : cMainPc + 0xbc#64 + 4#64 = cMainPc + BitVec.ofNat 64 (4 * 48)))
      cm_pure hCode hEr hR 48 hev48
      mt_specialize hK with %rb2 hR; mt_exact hK

/-- Copy loop (`c_main` `+0x3c .. +0x4c`): copies non-empty `xs` from `srcP` into both
    `dst1P` and `dst2P`, leaving `exclMon = none` and preserving callee-saved registers. -/
private theorem c_main_copy_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    (xs : List (BitVec 64)) :
    ∀ (dst1Old dst2Old : List (BitVec 64)) (srcP dst1P dst2P : BitVec 64)
      (rb : MachineRegs) (r : ExclRes),
      xs ≠ [] → dst1Old.length = xs.length → dst2Old.length = xs.length →
      8 * xs.length < 2 ^ 64 →
      rb.x8 = srcP → rb.x9 = dst1P → rb.x10 = dst2P →
      rb.x11 = BitVec.ofNat 64 xs.length →
      iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64s srcP (.own 1) xs ∗
            ptsToU64s dst1P (.own 1) dst1Old ∗
            ptsToU64s dst2P (.own 1) dst2Old ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64s srcP (.own 1) xs -∗
              ptsToU64s dst1P (.own 1) xs -∗
              ptsToU64s dst2P (.own 1) xs -∗
              wpStop Program.pureMem stop tid E (cMainPc + 0x50#64))) ⊢
        wpStop Program.pureMem stop tid E (cMainPc + 0x3c#64) := by
  induction xs with
  | nil => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
  | cons x rest ih =>
    intro dst1Old dst2Old srcP dst1P dst2P rb r _ hd1 hd2 hbound hx8 hx9 hx10 hx11
    cases dst1Old with
    | nil => simp at hd1
    | cons d1 rest1 =>
      cases dst2Old with
      | nil => simp at hd2
      | cons d2 rest2 =>
        have hlen1 : rest1.length = rest.length := by simp at hd1; omega
        have hlen2 : rest2.length = rest.length := by simp at hd2; omega
        have hboundR : 8 * (rest.length + 1) ≤ 2 ^ 64 := by simp at hbound; omega
        mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hSrc, ⟨hD1, ⟨hD2, hK⟩⟩⟩⟩⟩⟩⟩
        mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) srcP (.own 1) x rest hboundR)))
        mt_splitl [hSrc]; · mt_exact hSrc
        mt_intro ⟨hSrcH, hSrcT⟩
        mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) dst1P (.own 1) d1 rest1 (by omega))))
        mt_splitl [hD1]; · mt_exact hD1
        mt_intro ⟨hD1H, hD1T⟩
        mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) dst2P (.own 1) d2 rest2 (by omega))))
        mt_splitl [hD2]; · mt_exact hD2
        mt_intro ⟨hD2H, hD2T⟩
        mt_apply (wpStop_step_one (wpOneStep_ldr64_postIdx (prog := Program.pureMem) (stop := stop)
          (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
          (pc := cMainPc + 0x3c#64) (ea := srcP) (off := 8#64)
          (word := 0xf840850c#32) (v := x) (rn := .x8) (rt := .x12)
          (dq := .own 1) (rb := rb) (cMainPc_off_align 15) (by decide) (by intro h; cases h)
          (by rw [readReg64_x8, hx8])))
        mt_splitl [hR, hSrcH]
        · mt_splitl []
          · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 15 rfl rfl)
            mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_exact hSrcH
        · mt_modintro; mt_intro ⟨hR, hSrcH⟩
          let rb1 := (rb.writeReg64 .x8 (srcP + 8#64)).writeReg64 .x12 x
          have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
            rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
          let fl := AtomSep.subPState (BitVec.ofNat 64 (rest.length + 1)) 1#64
          let rb2 := (rb1.writeReg64 .x11 (BitVec.ofNat 64 rest.length)).setPState fl
          have hev16 : evalPureWord? (cMainPc + BitVec.ofNat 64 (4 * 16)) 0xf100056b#32 rb1 =
              some (cMainPc + 0x44#64, rb2) := by
            have h := evalPureWord_subsImm64 (BitVec.ofNat 64 (rest.length + 1))
              (pc := cMainPc + BitVec.ofNat 64 (4 * 16)) (pc' := cMainPc + 0x44#64) (rb := rb1)
              (by decide : Arm64.decode 0xf100056b#32 = some (.addSubImm .W64 .SUBS .x11 .x11 1#12 false))
              (by reg_proj [rb1, hx11]; rfl) rfl
            simpa only [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl, hsub1] using h
          mt_apply (wpStop_pc_eq (rfl : cMainPc + 0x3c#64 + 4#64 = cMainPc + BitVec.ofNat 64 (4 * 16)))
          cm_pure hCode hEr hR 16 hev16
          mt_apply (wpStop_step_one (wpOneStep_str64_postIdx (prog := Program.pureMem) (stop := stop)
            (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
            (pc := cMainPc + 0x44#64) (ea := dst1P) (off := 8#64)
            (word := 0xf800852c#32) (old := d1) (rn := .x9) (rt := .x12)
            (rb := rb2) (r := r) (cMainPc_off_align 17) (by decide) (by intro h; cases h)
            (by reg_proj [rb2, rb1, hx9])))
          mt_splitl [hR, hEx, hD1H]
          · mt_splitl []
            · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 17 rfl rfl)
              mt_exact hCode
            mt_splitl []; · mt_exact hEr
            mt_splitl [hR]; · mt_exact hR
            mt_splitl [hEx]; · mt_exact hEx
            mt_exact hD1H
          · mt_modintro; mt_intro ⟨hR, ⟨hEx, hD1H⟩⟩
            rw [show rb2.readReg64 .x12 = x by reg_proj [rb2, rb1]]
            let rb3 := rb2.writeReg64 .x9 (dst1P + 8#64)
            mt_apply (wpStop_pc_eq (rfl : cMainPc + 0x44#64 + 4#64 = cMainPc + 0x48#64))
            mt_apply (wpStop_step_one (wpOneStep_str64_postIdx (prog := Program.pureMem) (stop := stop)
              (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
              (pc := cMainPc + 0x48#64) (ea := dst2P) (off := 8#64)
              (word := 0xf800854c#32) (old := d2) (rn := .x10) (rt := .x12)
              (rb := rb3) (r := none) (cMainPc_off_align 18) (by decide) (by intro h; cases h)
              (by reg_proj [rb3, rb2, rb1, hx10])))
            mt_splitl [hR, hEx, hD2H]
            · mt_splitl []
              · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 18 rfl rfl)
                mt_exact hCode
              mt_splitl []; · mt_exact hEr
              mt_splitl [hR]; · mt_exact hR
              mt_splitl [hEx]; · mt_exact hEx
              mt_exact hD2H
            · mt_modintro; mt_intro ⟨hR, ⟨hEx, hD2H⟩⟩
              rw [show rb3.readReg64 .x12 = x by reg_proj [rb3, rb2, rb1]]
              let rb4 := rb3.writeReg64 .x10 (dst2P + 8#64)
              have hPcrStep : PreservesCalleeRegs rb rb4 := by
                reg_proj [PreservesCalleeRegs, rb4, rb3, rb2, rb1]
              have hps4 : rb4.pstate = fl := by reg_proj [rb4, rb3, rb2]
              cases rest with
              | nil =>
                have hflZ : AsmCore.ConditionHolds .NE rb4.pstate = false := by
                  rw [hps4]; simp [AsmCore.ConditionHolds, fl, AtomSep.subPState_z]
                have hev19 := evalPureWord_bCond_false (pc := cMainPc + BitVec.ofNat 64 (4 * 19))
                  (pc' := cMainPc + 0x50#64) (rb := rb4)
                  (by decide : Arm64.decode 0x54ffff81#32 = some (.bCond .NE (BitVec.ofInt 64 (-16))))
                  hflZ rfl
                mt_apply (wpStop_pc_eq (rfl : cMainPc + 0x48#64 + 4#64 = cMainPc + BitVec.ofNat 64 (4 * 19)))
                cm_pure hCode hEr hR 19 hev19
                mt_specialize hK with %rb4
                mt_apply (entails_cut_pure hPcrStep)
                mt_intro hP; mt_specialize hK with hP hR hEx
                have hEmpty1 : rest1 = [] := List.eq_nil_of_length_eq_zero hlen1
                have hEmpty2 : rest2 = [] := List.eq_nil_of_length_eq_zero hlen2
                subst hEmpty1; subst hEmpty2
                mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) srcP (.own 1) x [] (by decide)).symm))
                mt_splitl [hSrcH, hSrcT]
                · mt_splitl [hSrcH]; · mt_exact hSrcH
                  mt_exact hSrcT
                mt_intro hSrc'
                mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) dst1P (.own 1) x [] (by decide)).symm))
                mt_splitl [hD1H, hD1T]
                · mt_splitl [hD1H]; · mt_exact hD1H
                  mt_exact hD1T
                mt_intro hD1'
                mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) dst2P (.own 1) x [] (by decide)).symm))
                mt_splitl [hD2H, hD2T]
                · mt_splitl [hD2H]; · mt_exact hD2H
                  mt_exact hD2T
                mt_intro hD2'
                mt_specialize hK with hSrc' hD1' hD2'; mt_exact hK
              | cons y ys =>
                have hne1 : BitVec.ofNat 64 (ys.length + 1 + 1) ≠ 1#64 := fun heq => by
                  have h := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hbound; omega)] at h
                  change ys.length + 1 + 1 = 1 at h; omega
                have hflNZ : AsmCore.ConditionHolds .NE rb4.pstate = true := by
                  rw [hps4]
                  simp only [AsmCore.ConditionHolds, fl, AtomSep.subPState_z, List.length_cons,
                    beq_false_of_ne hne1, Bool.not_false]
                have hev19 := evalPureWord_bCond_true (pc := cMainPc + BitVec.ofNat 64 (4 * 19))
                  (tgt := cMainPc + 0x3c#64) (rb := rb4)
                  (by decide : Arm64.decode 0x54ffff81#32 = some (.bCond .NE (BitVec.ofInt 64 (-16))))
                  hflNZ rfl
                mt_apply (wpStop_pc_eq (rfl : cMainPc + 0x48#64 + 4#64 = cMainPc + BitVec.ofNat 64 (4 * 19)))
                cm_pure hCode hEr hR 19 hev19
                mt_apply (ih rest1 rest2 (srcP + 8#64) (dst1P + 8#64) (dst2P + 8#64) rb4 none
                  (List.cons_ne_nil _ _) hlen1 hlen2 (by simp at hbound ⊢; omega)
                  (by reg_proj [rb4, rb3, rb2, rb1])
                  (by reg_proj [rb4, rb3])
                  (by reg_proj [rb4])
                  (by reg_proj [rb4, rb3, rb2]))
                mt_splitl []; · mt_exact hCode
                mt_splitl []; · mt_exact hEr
                mt_splitl [hR]; · mt_exact hR
                mt_splitl [hEx]; · mt_exact hEx
                mt_splitl [hSrcT]; · mt_exact hSrcT
                mt_splitl [hD1T]; · mt_exact hD1T
                mt_splitl [hD2T]; · mt_exact hD2T
                mt_intro %rb' %hcs' hR' hEx' hSrcT' hD1T' hD2T'
                mt_specialize hK with %rb'
                mt_apply (entails_cut_pure (PreservesCalleeRegs.trans hPcrStep hcs'))
                mt_intro hP; mt_specialize hK with hP hR' hEx'
                mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) srcP (.own 1) x (y :: ys) hboundR).symm))
                mt_splitl [hSrcH, hSrcT']
                · mt_splitl [hSrcH]; · mt_exact hSrcH
                  mt_exact hSrcT'
                mt_intro hSrc'
                mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) dst1P (.own 1) x (y :: ys) hboundR).symm))
                mt_splitl [hD1H, hD1T']
                · mt_splitl [hD1H]; · mt_exact hD1H
                  mt_exact hD1T'
                mt_intro hD1'
                mt_apply (entails_cut (entails_of_eq (ptsToU64s_cons (Extra := Extra) dst2P (.own 1) x (y :: ys) hboundR).symm))
                mt_splitl [hD2H, hD2T']
                · mt_splitl [hD2H]; · mt_exact hD2H
                  mt_exact hD2T'
                mt_intro hD2'
                mt_specialize hK with hSrc' hD1' hD2'; mt_exact hK

/-! ## 3. Runtime-Parametric `c_main` Specification (Split into 2 Semantic Stages) -/

/-- Stage 3C (`c_main` `+0x8c .. +0xc0`): verify `is_sorted_u64` and `eq_u64` on the sorted
    outputs, then return via `c_main_epilogue`. -/
private theorem c_main_check_sorted_eq {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {sp0 retPc s19 s20 : BitVec 64} {rbS : MachineRegs}
    {xs : List (BitVec 64)}
    (hsp16 : sp0.toNat % 16 = 0) (hnLe : xs.length ≤ 8192)
    (hrbSSp : rbS.sp = sp0 - 0x20#64)
    (hrbSX19 : rbS.x19 = BitVec.ofNat 64 xs.length)
    (hrbSX20 : rbS.x20 = gParAddr) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗
          codeWords isSortedU64Pc isSortedU64Words ∗
          codeWords eqU64Pc eqU64Words ∗
          erasedTrace ∗ regsOwnAt mainTid rbS ∗
          ptsToU64s gParAddr (.own 1) (sortU64 xs) ∗
          ptsToU64s gRefAddr (.own 1) (sortU64 xs) ∗
          ptsTo64 (sp0 - 0x20#64) (.own 1) retPc ∗
          ptsTo64 (sp0 - 0x18#64) (.own 1) 0#64 ∗
          ptsTo64 (sp0 - 0x10#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x08#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs,
            regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0x8c#64) := by
  let sp' := sp0 - 0x20#64
  let n := xs.length
  have hsortLen : (sortU64 xs).length = n := sortU64_length xs
  mt_start as ⟨#hMainCode, ⟨#hSortedCode, ⟨#hEqCode, ⟨#hEr, ⟨hR, ⟨hParSorted, ⟨hRefSorted,
    ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hev35 := evalPureWord_mov64 gParAddr (pc := cMainPc + BitVec.ofNat 64 (4 * 35))
    (pc' := cMainPc + 0x90#64) (rb := rbS)
    (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0))
    (by reg_proj [hrbSX20]) rfl
  cm_pure hMainCode hEr hR 35 hev35
  let rb21 := rbS.writeReg64 .x0 gParAddr
  have hev36 := evalPureWord_mov64 (BitVec.ofNat 64 n) (pc := cMainPc + BitVec.ofNat 64 (4 * 36))
    (pc' := cMainPc + 0x94#64) (rb := rb21)
    (by decide : Arm64.decode 0xaa1303e1#32 = some (.logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0))
    (by reg_proj [rb21, hrbSX19, n]) rfl
  cm_pure hMainCode hEr hR 36 hev36
  let rb22 := rb21.writeReg64 .x1 (BitVec.ofNat 64 n)
  have hev37 := evalPureWord_bl (pc := cMainPc + BitVec.ofNat 64 (4 * 37))
    (pc' := cMainPc + 0x98#64) (tgt := isSortedU64Pc) (rb := rb22)
    (by decide : Arm64.decode 0x97ffffc2#32 = some (.bl (isSortedU64Pc - (cMainPc + BitVec.ofNat 64 (4 * 37)))))
    rfl rfl
  cm_pure hMainCode hEr hR 37 hev37
  let rb23 := rb22.writeReg64 .x30 (cMainPc + 0x98#64)
  mt_apply (is_sorted_u64_spec (Extra := Extra) (prog := Program.pureMem)
    (stop := stop) (tid := mainTid) (E := ⊤)
    (fnAddr := isSortedU64Pc) (a := gParAddr) (dq := .own 1) (xs := sortU64 xs) (rb := rb23)
    (by decide) (by omega) (isSortedU64_sortU64 xs)
    (by reg_proj [rb23, rb22, rb21])
    (by reg_proj [rb23, rb22, hsortLen]))
  mt_splitl []; · mt_exact hSortedCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hParSorted]; · mt_exact hParSorted
  mt_intro %rbI %hpI hR hParSorted
  obtain ⟨hcsI, hx0I⟩ := hpI
  have hrbISp : rbI.sp = sp' := hcsI.sp_eq.trans (by reg_proj [rb23, rb22, rb21, hrbSSp, sp'])
  have hrbIX19 : rbI.x19 = BitVec.ofNat 64 n := hcsI.x19_eq.trans (by reg_proj [rb23, rb22, rb21, hrbSX19, n])
  mt_apply (wpStop_pc_eq (by reg_proj [rb23] : rb23.x30 = cMainPc + BitVec.ofNat 64 (4 * 38)))
  have hev38 := evalPureWord_cbz32_one (pc := cMainPc + BitVec.ofNat 64 (4 * 38))
    (pc' := cMainPc + 0x9c#64) (rb := rbI)
    (by decide : Arm64.decode 0x34000160#32 = some (.cbz .W32 false .x0 0x2c#64))
    (by rw [readReg64_x0, hx0I]) rfl
  cm_pure hMainCode hEr hR 38 hev38
  cm_adrp hMainCode hEr hR 39 0x101f16e0#32 .x0 gParAddr rbI writeReg64_ow_x0
  let rb24 := rbI.writeReg64 .x0 gParAddr
  cm_adrp hMainCode hEr hR 41 0x102716a1#32 .x1 gRefAddr rb24 writeReg64_ow_x1
  let rb25 := rb24.writeReg64 .x1 gRefAddr
  have hev43 := evalPureWord_mov64 (BitVec.ofNat 64 n) (pc := cMainPc + BitVec.ofNat 64 (4 * 43))
    (pc' := cMainPc + 0xb0#64) (rb := rb25)
    (by decide : Arm64.decode 0xaa1303e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0))
    (by reg_proj [rb25, rb24, hrbIX19]) rfl
  cm_pure hMainCode hEr hR 43 hev43
  let rb26 := rb25.writeReg64 .x2 (BitVec.ofNat 64 n)
  have hev44 := evalPureWord_bl (pc := cMainPc + BitVec.ofNat 64 (4 * 44))
    (pc' := cMainPc + 0xb4#64) (tgt := eqU64Pc) (rb := rb26)
    (by decide : Arm64.decode 0x97ffffc9#32 = some (.bl (eqU64Pc - (cMainPc + BitVec.ofNat 64 (4 * 44)))))
    rfl rfl
  cm_pure hMainCode hEr hR 44 hev44
  let rb27 := rb26.writeReg64 .x30 (cMainPc + 0xb4#64)
  mt_apply (eq_u64_spec (Extra := Extra) (prog := Program.pureMem)
    (stop := stop) (tid := mainTid) (E := ⊤)
    (fnAddr := eqU64Pc) (a := gParAddr) (b := gRefAddr) (dq1 := .own 1) (dq2 := .own 1)
    (xs := sortU64 xs) (rb := rb27)
    (by decide) (by omega)
    (by reg_proj [rb27, rb26, rb25, rb24])
    (by reg_proj [rb27, rb26, rb25])
    (by reg_proj [rb27, rb26, hsortLen]))
  mt_splitl []; · mt_exact hEqCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hParSorted]; · mt_exact hParSorted
  mt_splitl [hRefSorted]; · mt_exact hRefSorted
  mt_intro %rbE %hpE hR _ _
  obtain ⟨hcsE, hx0E⟩ := hpE
  have hrbESp : rbE.sp = sp' := hcsE.sp_eq.trans (by reg_proj [rb27, rb26, rb25, rb24, hrbISp])
  mt_apply (wpStop_pc_eq (by reg_proj [rb27] : rb27.x30 = cMainPc + BitVec.ofNat 64 (4 * 45)))
  have hev45 := evalPureWord_cbz32_one (pc := cMainPc + BitVec.ofNat 64 (4 * 45))
    (pc' := cMainPc + 0xb8#64) (rb := rbE)
    (by decide : Arm64.decode 0x34000080#32 = some (.cbz .W32 false .x0 0x10#64))
    (by rw [readReg64_x0, hx0E]) rfl
  cm_pure hMainCode hEr hR 45 hev45
  mt_apply (c_main_epilogue (sp0 := sp0) (retPc := retPc) (s19 := s19) (s20 := s20)
    (pad := 0#64) (rb := rbE) hrbESp hsp16)
  mt_splitl []; · mt_exact hMainCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS2]; · mt_exact hS2
  mt_splitl [hS3]; · mt_exact hS3
  mt_exact hK

/-- Stage 3B (`c_main` `+0x50 .. +0x8c`): run `par_mergesort` and reference `mt_sort_u64`,
    then dispatch to `c_main_check_sorted_eq`. -/
private theorem c_main_sort_and_verify {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {sp0 retPc s19 s20 : BitVec 64} {rbC : MachineRegs}
    {xs : List (BitVec 64)}
    (henv : concreteEnv.Valid addrs)
    (hsp16 : sp0.toNat % 16 = 0)
    (hnLe : xs.length ≤ 8192)
    (hrbCSp : rbC.sp = sp0 - 0x20#64)
    (hrbCX19 : rbC.x19 = BitVec.ofNat 64 xs.length) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗
          codeWords isSortedU64Pc isSortedU64Words ∗
          codeWords eqU64Pc eqU64Words ∗
          ParMergesortCode rt concreteEnv ∗
          rt.RuntimeCode ∗ erasedTrace ∗
          singleThread (.own 1) ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          regsOwnAt mainTid rbC ∗ exclMonAt mainTid none ∗
          ptsToU64s gParAddr (.own 1) xs ∗
          ptsToU64s gRefAddr (.own 1) xs ∗
          ptsToU64s gTmpAddr (.own 1) (List.replicate xs.length 0#64) ∗
          ptsToU64s gRefTmpAddr (.own 1) (List.replicate xs.length 0#64) ∗
          slotBundle gWgsAddr gArgsAddr gStacksAddr 0 15 ∗
          ptsToBytes ((sp0 - 0x20#64) - 2016#64) (.own 1) (List.replicate 2016 0#8) ∗
          ptsTo64 (sp0 - 0x20#64) (.own 1) retPc ∗
          ptsTo64 (sp0 - 0x18#64) (.own 1) 0#64 ∗
          ptsTo64 (sp0 - 0x10#64) (.own 1) s20 ∗
          ptsTo64 (sp0 - 0x08#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs,
            regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0x50#64) := by
  let sp' := sp0 - 0x20#64
  let n := xs.length
  have hsp'16 : sp'.toNat % 16 = 0 := mod16_sub_const hsp16 (by decide)
  mt_start as ⟨#hMainCode, ⟨#hSortedCode, ⟨#hEqCode, ⟨#hParCode, ⟨#hRt, ⟨#hEr,
    ⟨hSingle, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hR, ⟨hEx,
    ⟨hParU, ⟨hRefU, ⟨hTmpU, ⟨hRefTmpU, ⟨hSlots, ⟨hStkLo, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  cm_adrp hMainCode hEr hR 20 0x101f1954#32 .x20 gParAddr rbC writeReg64_ow_x20
  let rb10 := rbC.writeReg64 .x20 gParAddr
  cm_adrp hMainCode hEr hR 22 0x102f1901#32 .x1 gTmpAddr rb10 writeReg64_ow_x1
  let rb11 := rb10.writeReg64 .x1 gTmpAddr
  have hev24 := evalPureWord_mov64 gParAddr (pc := cMainPc + BitVec.ofNat 64 (4 * 24))
    (pc' := cMainPc + 0x64#64) (rb := rb11)
    (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0))
    (by reg_proj [rb11, rb10]) rfl
  cm_pure hMainCode hEr hR 24 hev24
  let rb12 := rb11.writeReg64 .x0 gParAddr
  have hev25 := evalPureWord_mov64 (BitVec.ofNat 64 n) (pc := cMainPc + BitVec.ofNat 64 (4 * 25))
    (pc' := cMainPc + 0x68#64) (rb := rb12)
    (by decide : Arm64.decode 0xaa1303e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0))
    (by reg_proj [rb12, rb11, rb10, hrbCX19, n]) rfl
  cm_pure hMainCode hEr hR 25 hev25
  let rb13 := rb12.writeReg64 .x2 (BitVec.ofNat 64 n)
  have hev26 := evalPureWord_zero32 (pc := cMainPc + BitVec.ofNat 64 (4 * 26))
    (pc' := cMainPc + 0x6c#64) (rb := rb13)
    (by decide : Arm64.decode 0x2a1f03e3#32 = some (.logicalShift .W32 .ORR .x3 .xzr .xzr .LSL 0)) rfl
  cm_pure hMainCode hEr hR 26 hev26
  let rb14 := rb13.writeReg64 .x3 0#64
  have hev27 := evalPureWord_zero32 (pc := cMainPc + BitVec.ofNat 64 (4 * 27))
    (pc' := cMainPc + 0x70#64) (rb := rb14)
    (by decide : Arm64.decode 0x2a1f03e4#32 = some (.logicalShift .W32 .ORR .x4 .xzr .xzr .LSL 0)) rfl
  cm_pure hMainCode hEr hR 27 hev27
  let rb15 := rb14.writeReg64 .x4 0#64
  have hev28 := evalPureWord_bl (pc := cMainPc + BitVec.ofNat 64 (4 * 28))
    (pc' := cMainPc + 0x74#64) (tgt := concreteEnv.parSortPc) (rb := rb15)
    (by decide : Arm64.decode 0x97ffff76#32 = some (.bl (concreteEnv.parSortPc - (cMainPc + BitVec.ofNat 64 (4 * 28)))))
    rfl rfl
  cm_pure hMainCode hEr hR 28 hev28
  let rb16 := rb15.writeReg64 .x30 (cMainPc + 0x74#64)
  have hrb16Sp : rb16.sp = sp' := by reg_proj [rb16, rb15, rb14, rb13, rb12, rb11, rb10, hrbCSp, sp']
  have hrb16Sp16 : rb16.sp.toNat % 16 = 0 := by rw [hrb16Sp]; exact hsp'16
  have hSortNeedLe : sortStackNeed xs.length ≤ 832 := by
    rw [← sortStackNeed_8192]; exact sortStackNeed_le_of_le (by omega)
  have hParNeedLe : parStackNeed xs.length 0 ≤ 2016 := by unfold parStackNeed; omega
  mt_apply (par_mergesort_spec rt (stop := stop) (tid := mainTid)
    (env := concreteEnv) (a := gParAddr) (tmp := gTmpAddr) (xs := xs)
    (tmpOld := List.replicate n 0#64) (depth := 0) (slot := 0) (stkCap := 2016)
    (stkBytes := List.replicate 2016 0#8) (rb := rb16) (tp := 0#64) (sas := {}) (sm := 0#64)
    henv (by omega) (by simp [n]) (by decide) (by decide)
    hParNeedLe (by decide) (by simp) hrb16Sp16
    (by reg_proj [rb16, rb15, rb14, rb13, rb12])
    (by reg_proj [rb16, rb15, rb14, rb13, rb12, rb11])
    (by reg_proj [rb16, rb15, rb14, rb13, n])
    (by reg_proj [rb16, rb15, rb14])
    (by reg_proj [rb16, rb15]))
  mt_splitl []; · mt_exact hParCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_apply (BI.or_intro_l (Q := multiThreaded (Extra := Extra))); mt_exact hSingle
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hParU]; · mt_exact hParU
  mt_splitl [hTmpU]; · mt_exact hTmpU
  mt_splitl [hSlots]; · mt_exact hSlots
  mt_splitl [hStkLo]; · rw [hrb16Sp]; mt_exact hStkLo
  mt_intro %rbP %hcsP _ _ _ _ hR hEx hParSorted _ hStkLo'
  mt_cases hStkLo' as ⟨%stk1, ⟨%hstk1Len, hStkLo⟩⟩
  have hrbPSp : rbP.sp = sp' := hcsP.sp_eq.trans hrb16Sp
  have hrbPX19 : rbP.x19 = BitVec.ofNat 64 n :=
    hcsP.x19_eq.trans (by reg_proj [rb16, rb15, rb14, rb13, rb12, rb11, rb10, hrbCX19, n])
  have hrbPX20 : rbP.x20 = gParAddr :=
    hcsP.x20_eq.trans (by reg_proj [rb16, rb15, rb14, rb13, rb12, rb11, rb10])
  mt_apply (wpStop_pc_eq (by reg_proj [rb16] : rb16.x30 = cMainPc + BitVec.ofNat 64 (4 * 29)))
  cm_adrp hMainCode hEr hR 29 0x10271820#32 .x0 gRefAddr rbP writeReg64_ow_x0
  let rb17 := rbP.writeReg64 .x0 gRefAddr
  cm_adrp hMainCode hEr hR 31 0x103717e1#32 .x1 gRefTmpAddr rb17 writeReg64_ow_x1
  let rb18 := rb17.writeReg64 .x1 gRefTmpAddr
  have hev33 := evalPureWord_mov64 (BitVec.ofNat 64 n) (pc := cMainPc + BitVec.ofNat 64 (4 * 33))
    (pc' := cMainPc + 0x88#64) (rb := rb18)
    (by decide : Arm64.decode 0xaa1303e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0))
    (by reg_proj [rb18, rb17, hrbPX19]) rfl
  cm_pure hMainCode hEr hR 33 hev33
  let rb19 := rb18.writeReg64 .x2 (BitVec.ofNat 64 n)
  have hev34 := evalPureWord_bl (pc := cMainPc + BitVec.ofNat 64 (4 * 34))
    (pc' := cMainPc + 0x8c#64) (tgt := concreteEnv.sortPc) (rb := rb19)
    (by decide : Arm64.decode 0x97ffff1c#32 = some (.bl (concreteEnv.sortPc - (cMainPc + BitVec.ofNat 64 (4 * 34)))))
    rfl rfl
  cm_pure hMainCode hEr hR 34 hev34
  let rb20 := rb19.writeReg64 .x30 (cMainPc + 0x8c#64)
  have hrb20Sp : rb20.sp = sp' := by reg_proj [rb20, rb19, rb18, rb17, hrbPSp]
  have hrb20Sp16 : rb20.sp.toNat % 16 = 0 := by rw [hrb20Sp]; exact hsp'16
  mt_apply (rt.sort_u64_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (pc := concreteEnv.sortPc) (a := gRefAddr) (tmp := gRefTmpAddr)
    (xs := xs) (tmpOld := List.replicate n 0#64) (stkCap := 2016) (stkBytes := stk1)
    (rb := rb20) (r := none)
    henv.hSortAddr (by simp [n]) (by omega) (by omega) (by decide) hstk1Len hrb20Sp16
    (by reg_proj [rb20, rb19, rb18, rb17])
    (by reg_proj [rb20, rb19, rb18])
    (by reg_proj [rb20, rb19, n]))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hRefU]; · mt_exact hRefU
  mt_splitl [hRefTmpU]; · mt_exact hRefTmpU
  mt_splitl [hStkLo]; · rw [hrb20Sp, ← hrb16Sp]; mt_exact hStkLo
  mt_intro %rbS %hcsS hR hEx hRefSorted _ _
  have hrbSSp : rbS.sp = sp' := hcsS.sp_eq.trans hrb20Sp
  have hrbSX19 : rbS.x19 = BitVec.ofNat 64 n :=
    hcsS.x19_eq.trans (by reg_proj [rb20, rb19, rb18, rb17, hrbPX19])
  have hrbSX20 : rbS.x20 = gParAddr :=
    hcsS.x20_eq.trans (by reg_proj [rb20, rb19, rb18, rb17, hrbPX20])
  mt_apply (wpStop_pc_eq (by reg_proj [rb20] : rb20.x30 = cMainPc + 0x8c#64))
  mt_apply (c_main_check_sorted_eq (sp0 := sp0) (retPc := retPc) (s19 := s19) (s20 := s20)
    (rbS := rbS) (xs := xs) hsp16 hnLe hrbSSp hrbSX19 hrbSX20)
  mt_splitl []; · mt_exact hMainCode
  mt_splitl []; · mt_exact hSortedCode
  mt_splitl []; · mt_exact hEqCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hParSorted]; · mt_exact hParSorted
  mt_splitl [hRefSorted]; · mt_exact hRefSorted
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS2]; · mt_exact hS2
  mt_splitl [hS3]; · mt_exact hS3
  mt_exact hK

/-- Stage 3A+3B: Full runtime-parametric `c_main` specification (`+0x00 .. +0xc0`). -/
private theorem c_main_spec {Extra : Nat → Iris.GFunctor}
    {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (hreadAddr : addrs.readStdinLimitAddr = mtReadStdinLimitPc)
    (henv : concreteEnv.Valid addrs)
    (hsp16 : rb.sp.toNat % 16 = 0) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗
          codeWords isSortedU64Pc isSortedU64Words ∗
          codeWords eqU64Pc eqU64Words ∗
          ParMergesortCode rt concreteEnv ∗
          rt.RuntimeCode ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          regsOwnAt mainTid rb ∗
          exclMonAt mainTid none ∗
          ownMtFrag (atTid mainTid (fragStdin rem)) ∗
          ptsToBytes gDataAddr (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes gParAddr (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes gRefAddr (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes gTmpAddr (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes gRefTmpAddr (.own 1) (List.replicate 65536 0#8) ∗
          slotBundle gWgsAddr gArgsAddr gStacksAddr 0 15 ∗
          ptsToBytes (rb.sp - 2048#64) (.own 1) (List.replicate 2048 0#8) ∗
          (∀ rb' : MachineRegs,
            regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ cMainPc := by
  mt_start as ⟨#hMainCode, ⟨#hSortedCode, ⟨#hEqCode, ⟨#hParCode, ⟨#hRt,
    ⟨#hEr, ⟨hSingle, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hR, ⟨hEx, ⟨hStdin,
    ⟨hData, ⟨hPar, ⟨hRef, ⟨hTmp, ⟨hRefTmp, ⟨hSlots, ⟨hStk, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let sp' : BitVec 64 := rb.sp - 0x20#64
  have hsp'16 : sp'.toNat % 16 = 0 := mod16_sub_const hsp16 (by decide)
  have hStkSplit : ptsToBytes (Extra := Extra) (rb.sp - 2048#64) (.own 1) (List.replicate 2048 0#8) ⊢
      iprop(ptsToBytes (sp' - 2016#64) (.own 1) (List.replicate 2016 0#8) ∗
            ptsTo64 sp' (.own 1) 0#64 ∗
            ptsTo64 (rb.sp - 0x18#64) (.own 1) 0#64 ∗
            ptsTo64 (rb.sp - 0x10#64) (.own 1) 0#64 ∗
            ptsTo64 (rb.sp - 0x08#64) (.own 1) 0#64) := by
    rw [show (2048 : Nat) = 2016 + (8 + (8 + (8 + 8))) from rfl,
        ptsToBytes_replicate_split _ (.own 1) 0#8 2016 32 (by decide),
        ptsToBytes_replicate_split _ (.own 1) 0#8 8 24 (by decide),
        ptsToBytes_replicate_split _ (.own 1) 0#8 8 16 (by decide),
        ptsToBytes_replicate_split _ (.own 1) 0#8 8 8 (by decide),
        ptsTo64_zero_of_ptsToBytes_replicate8, ptsTo64_zero_of_ptsToBytes_replicate8,
        ptsTo64_zero_of_ptsToBytes_replicate8, ptsTo64_zero_of_ptsToBytes_replicate8]
    rw [show rb.sp - 2048#64 = sp' - 2016#64 from
          (bv_sub_sub_eq (p := rb.sp) (a := 0x20#64) (b := 2016#64) (c := 2048#64) rfl).symm,
        BitVec.sub_add_cancel sp' 2016#64,
        show sp' + 8#64 = rb.sp - 0x18#64 from
          bv_sub_add_sub_eq (p := rb.sp) (a := 0x20#64) (b := 8#64) (c := 0x18#64) rfl,
        bv_sub_add_sub_eq (p := rb.sp) (a := 0x18#64) (b := 8#64) (c := 0x10#64) rfl,
        bv_sub_add_sub_eq (p := rb.sp) (a := 0x10#64) (b := 8#64) (c := 0x08#64) rfl]
  mt_apply (entails_cut hStkSplit); mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨hStkLo, ⟨hS0, ⟨hS1, ⟨hS2, hS3⟩⟩⟩⟩
  mt_apply (wpStop_step_one (wpOneStep_str64_preIdx (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
    (pc := cMainPc) (ea := sp') (off := BitVec.ofInt 64 (-32))
    (word := 0xf81e0ffe#32) (old := 0#64) (rn := .sp) (rt := .x30)
    (rb := rb) (r := none) cMainPc_align (by decide) (fun _ => hsp16)
    (by rw [readReg64_sp]; exact bv_add_neg_eq rb.sp 0x20#64)))
  mt_splitl [hR, hEx, hS0]
  · mt_splitl []
    · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 0 rfl rfl)
      mt_exact hMainCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_exact hS0
  · mt_modintro; mt_intro ⟨hR, ⟨hEx, hS0⟩⟩
    rw [show rb.readReg64 .x30 = rb.x30 from rfl]
    let rb1 := rb.writeReg64 .sp sp'
    mt_apply (wpStop_pc_eq (rfl : cMainPc + 4#64 = cMainPc + BitVec.ofNat 64 (4 * 1)))
    cm_adrp hMainCode hEr hR 1 0x10171ba0#32 .x0 gDataAddr rb1 writeReg64_ow_x0
    let rb2 := rb1.writeReg64 .x0 gDataAddr
    have hev3 := evalPureWord_movz32_lsl16 0x10000#64 (pc := cMainPc + BitVec.ofNat 64 (4 * 3))
      (pc' := cMainPc + 0x10#64) (rb := rb2)
      (by decide : Arm64.decode 0x52a00021#32 = some (.moveWide .W32 .MOVZ .x1 1#16 16)) rfl rfl
    cm_pure hMainCode hEr hR 3 hev3
    let rb3 := rb2.writeReg64 .x1 0x10000#64
    mt_apply (wpStop_step_one (wpOneStep_stp64_offset (prog := Program.pureMem) (stop := stop)
      (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤)
      (pc := cMainPc + 0x10#64) (ea := rb.sp - 0x10#64) (off := 0x10#64)
      (word := 0xa9014ff4#32) (old1 := 0#64) (old2 := 0#64) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
      (rb := rb3) (r := none) (cMainPc_off_align 4) (by decide)
      (fun _ => by rw [show rb3.sp = sp' by reg_proj [rb3, rb2, rb1]]; exact hsp'16)
      (by rw [show rb3.readReg64 .sp = sp' by reg_proj [rb3, rb2, rb1]]
          exact bv_sub_add_sub_eq (p := rb.sp) (a := 0x20#64) (b := 0x10#64) (c := 0x10#64) rfl)))
    mt_splitl [hR, hEx, hS2, hS3]
    · mt_splitl []
      · mt_apply (codeWords_lookup (Extra := Extra) (pc := cMainPc) (ws := cMainWords) 4 rfl rfl)
        mt_exact hMainCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hS2]; · mt_exact hS2
      rw [bv_sub_add_sub_eq (p := rb.sp) (a := 0x10#64) (b := 8#64) (c := 0x08#64) rfl]; mt_exact hS3
    · mt_modintro; mt_intro ⟨hR, ⟨hEx, ⟨hS2, hS3⟩⟩⟩
      rw [bv_sub_add_sub_eq (p := rb.sp) (a := 0x10#64) (b := 8#64) (c := 0x08#64) rfl,
          show rb3.readReg64 .x20 = rb.x20 by reg_proj [rb3, rb2, rb1],
          show rb3.readReg64 .x19 = rb.x19 by reg_proj [rb3, rb2, rb1]]
      have hev5 := evalPureWord_bl (pc := cMainPc + BitVec.ofNat 64 (4 * 5))
        (pc' := cMainPc + 0x18#64) (tgt := mtReadStdinLimitPc) (rb := rb3)
        (by decide : Arm64.decode 0x97fffeff#32 = some (.bl (mtReadStdinLimitPc - (cMainPc + BitVec.ofNat 64 (4 * 5)))))
        rfl rfl
      mt_apply (wpStop_pc_eq (rfl : cMainPc + 0x10#64 + 4#64 = cMainPc + BitVec.ofNat 64 (4 * 5)))
      cm_pure hMainCode hEr hR 5 hev5
      let rb4 := rb3.writeReg64 .x30 (cMainPc + 0x18#64)
      rw [← hreadAddr]
      have hReadSpec := rt.read_stdin_limit_spec
        (stop := stop) (tid := mainTid) (E := ⊤)
        (buf := gDataAddr) (rb := rb4)
        (rem := rem) (oldBuf := List.replicate 65536 0#8) (limit := 65536) (r := none)
        (by reg_proj [rb4, rb3, rb2]) (by reg_proj [rb4, rb3])
        (by rw [List.length_replicate]) (by decide) (by rw [List.length_replicate]; decide)
      dsimp only at hReadSpec
      mt_apply hReadSpec
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hStdin]; · mt_exact hStdin
      mt_splitl [hData]; · mt_exact hData
      mt_splitl [hEx]; · mt_exact hEx
      mt_intro %rbR %hpR hR _ hData hEx
      obtain ⟨hcsR, hx0R⟩ := hpR
      let got := rem.take 65536
      have hgotLe : got.length ≤ 65536 := List.length_take_le 65536 rem
      let n := got.length / 8
      have hnLe : n ≤ 8192 := by omega
      have hrbRSp : rbR.sp = sp' := hcsR.sp_eq.trans (by reg_proj [rb4, rb3, rb2, rb1])
      have hlsr : Arm64.evalBitfield .W64 .UBFM rbR.x19 (BitVec.ofNat 64 got.length) 3 63 =
          BitVec.ofNat 64 n := by
        dsimp only [Arm64.evalBitfield]
        have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && 63 % 64 + 1 == 64) = true := by decide
        simp only [hcond, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : got.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        rfl
      have hev6 : evalPureWord? (cMainPc + BitVec.ofNat 64 (4 * 6)) 0xd343fc13#32 rbR =
          some (cMainPc + 0x1c#64, rbR.writeReg64 .x19 (BitVec.ofNat 64 n)) := by
        dsimp only [evalPureWord?]
        rw [(by decide : Arm64.decode 0xd343fc13#32 = some (.bitfield .W64 .UBFM .x19 .x0 3 63))]
        have hbf : Arm64.evalBitfield .W64 .UBFM rbR.x19 rbR.x0 3 63 = BitVec.ofNat 64 n := by
          rw [hx0R]; simpa [got, List.length_take] using hlsr
        simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalBitfieldPure,
          readReg_W64, writeReg_W64, readReg64_x19, readReg64_x0, hbf]
        rfl
      mt_apply (wpStop_pc_eq (by reg_proj [rb4] : rb4.x30 = cMainPc + BitVec.ofNat 64 (4 * 6)))
      cm_pure hMainCode hEr hR 6 hev6
      let rb5 := rbR.writeReg64 .x19 (BitVec.ofNat 64 n)
      by_cases hn0 : n = 0
      · have hev7 := evalPureWord_cbz64_taken (pc := cMainPc + BitVec.ofNat 64 (4 * 7))
          (tgt := cMainPc + 0xb8#64) (rb := rb5)
          (by decide : Arm64.decode 0xb40004f3#32 = some (.cbz .W64 false .x19 0x9c#64))
          (by reg_proj [rb5, hn0]) rfl
        cm_pure hMainCode hEr hR 7 hev7
        mt_apply (c_main_epilogue (sp0 := rb.sp) (retPc := rb.x30) (s19 := rb.x19) (s20 := rb.x20)
          (pad := 0#64) (rb := rb5) (by reg_proj [rb5, hrbRSp, sp']) hsp16)
        mt_splitl []; · mt_exact hMainCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hS0]; · mt_exact hS0
        mt_splitl [hS1]; · mt_exact hS1
        mt_splitl [hS2]; · mt_exact hS2
        mt_splitl [hS3]; · mt_exact hS3
        mt_exact hK
      · have hnNz : BitVec.ofNat 64 n ≠ 0#64 := fun heq => by
          have h := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at h
          exact hn0 h
        have hev7 := evalPureWord_cbz64_notTaken (pc := cMainPc + BitVec.ofNat 64 (4 * 7))
          (pc' := cMainPc + 0x20#64) (rb := rb5)
          (by decide : Arm64.decode 0xb40004f3#32 = some (.cbz .W64 false .x19 0x9c#64))
          (by rw [show rb5.readReg64 .x19 = BitVec.ofNat 64 n by reg_proj [rb5]]; exact hnNz) rfl
        cm_pure hMainCode hEr hR 7 hev7
        let dataBuf := got ++ (List.replicate 65536 0#8).drop got.length
        have hdataBufLen : dataBuf.length = 65536 := by
          simp only [dataBuf, List.length_append, List.length_drop, List.length_replicate]; omega
        let xs : List (BitVec 64) := bytesToU64s (dataBuf.take (8 * n))
        have hxsLen : xs.length = n := by
          simp only [xs, bytesToU64s_length, List.length_take, hdataBufLen, Nat.min_eq_left (by omega : 8 * n ≤ 65536)]
          omega
        have hxsNe : xs ≠ [] := fun h => by rw [h] at hxsLen; exact hn0 hxsLen.symm
        mt_apply (entails_cut (split_data_buf_u64s (Extra := Extra) gDataAddr dataBuf n hdataBufLen hnLe))
        mt_splitl [hData]; · mt_exact hData
        mt_intro hDataU
        mt_apply (entails_cut (split_zero_buf_u64s (Extra := Extra) gParAddr n hnLe))
        mt_splitl [hPar]; · mt_exact hPar
        mt_intro hParU
        mt_apply (entails_cut (split_zero_buf_u64s (Extra := Extra) gRefAddr n hnLe))
        mt_splitl [hRef]; · mt_exact hRef
        mt_intro hRefU
        mt_apply (entails_cut (split_zero_buf_u64s (Extra := Extra) gTmpAddr n hnLe))
        mt_splitl [hTmp]; · mt_exact hTmp
        mt_intro hTmpU
        mt_apply (entails_cut (split_zero_buf_u64s (Extra := Extra) gRefTmpAddr n hnLe))
        mt_splitl [hRefTmp]; · mt_exact hRefTmp
        mt_intro hRefTmpU
        cm_adrp hMainCode hEr hR 8 0x10171ac8#32 .x8 gDataAddr rb5 writeReg64_ow_x8
        let rb6 := rb5.writeReg64 .x8 gDataAddr
        cm_adrp hMainCode hEr hR 10 0x101f1a89#32 .x9 gParAddr rb6 writeReg64_ow_x9
        let rb7 := rb6.writeReg64 .x9 gParAddr
        cm_adrp hMainCode hEr hR 12 0x10271a4a#32 .x10 gRefAddr rb7 writeReg64_ow_x10
        let rb8 := rb7.writeReg64 .x10 gRefAddr
        have hev14 := evalPureWord_mov64 (BitVec.ofNat 64 n) (pc := cMainPc + BitVec.ofNat 64 (4 * 14))
          (pc' := cMainPc + 0x3c#64) (rb := rb8)
          (by decide : Arm64.decode 0xaa1303eb#32 = some (.logicalShift .W64 .ORR .x11 .xzr .x19 .LSL 0))
          (by reg_proj [rb8, rb7, rb6, rb5]) rfl
        cm_pure hMainCode hEr hR 14 hev14
        let rb9 := rb8.writeReg64 .x11 (BitVec.ofNat 64 n)
        mt_apply (c_main_copy_loop xs (List.replicate n 0#64) (List.replicate n 0#64)
          gDataAddr gParAddr gRefAddr rb9 none hxsNe (by simp [hxsLen]) (by simp [hxsLen])
          (by omega) (by reg_proj [rb9, rb8, rb7, rb6]) (by reg_proj [rb9, rb8, rb7])
          (by reg_proj [rb9, rb8]) (by reg_proj [rb9, hxsLen]))
        mt_splitl []; · mt_exact hMainCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hDataU]; · mt_exact hDataU
        mt_splitl [hParU]; · mt_exact hParU
        mt_splitl [hRefU]; · mt_exact hRefU
        mt_intro %rbC %hcsC hR hEx _ hParU hRefU
        have hrbCSp : rbC.sp = sp' := hcsC.sp_eq.trans (by reg_proj [rb9, rb8, rb7, rb6, rb5, hrbRSp])
        have hrbCX19 : rbC.x19 = BitVec.ofNat 64 xs.length := by
          rw [hxsLen]; exact hcsC.x19_eq.trans (by reg_proj [rb9, rb8, rb7, rb6, rb5])
        mt_apply (c_main_sort_and_verify rt (sp0 := rb.sp) (retPc := rb.x30) (s19 := rb.x19) (s20 := rb.x20)
          (rbC := rbC) (xs := xs) henv hsp16 (by omega) hrbCSp hrbCX19)
        mt_splitl []; · mt_exact hMainCode
        mt_splitl []; · mt_exact hSortedCode
        mt_splitl []; · mt_exact hEqCode
        mt_splitl []; · mt_exact hParCode
        mt_splitl []; · mt_exact hRt
        mt_splitl []; · mt_exact hEr
        mt_splitl [hSingle]; · mt_exact hSingle
        mt_splitl [hTp]; · mt_exact hTp
        mt_splitl [hSas]; · mt_exact hSas
        mt_splitl [hSm]; · mt_exact hSm
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hParU]; · mt_exact hParU
        mt_splitl [hRefU]; · mt_exact hRefU
        mt_splitl [hTmpU]; · rw [hxsLen]; mt_exact hTmpU
        mt_splitl [hRefTmpU]; · rw [hxsLen]; mt_exact hRefTmpU
        mt_splitl [hSlots]; · mt_exact hSlots
        mt_splitl [hStkLo]; · mt_exact hStkLo
        mt_splitl [hS0]; · mt_exact hS0
        mt_splitl [hS1]; · mt_exact hS1
        mt_splitl [hS2]; · mt_exact hS2
        mt_splitl [hS3]; · mt_exact hS3
        mt_exact hK

/-! ## 4. Concrete ELF Parsing, Slice Verification & `Impl` Runtime Provisioning -/

private def parMergesortAddrs : MtRuntimeAddrs where
  startAddr := startPc
  cMainAddr := cMainPc
  readStdinLimitAddr := mtReadStdinLimitPc
  spawnAddr := mtSpawnPc
  mergeU64Addr := some mtMergeU64Pc
  sortU64Addr := some mtSortU64Pc
  wgInitAddr := some mtWgInitPc
  wgAddAddr := some mtWgAddPc
  wgDoneAddr := some mtWgDonePc
  wgWaitAddr := some mtWgWaitPc

private theorem concreteEnv_valid : concreteEnv.Valid parMergesortAddrs where
  hWorkerAl := by decide
  hParSortAl := by decide
  hSortAddr := rfl
  hMergeAddr := rfl
  hWgInitAddr := rfl
  hWgAddAddr := rfl
  hWgDoneAddr := rfl
  hWgWaitAddr := rfl
  hSpawnAddr := rfl
  hWgsAl := by decide
  hWgsVa := by decide
  hStacksAl := by decide
  hStacksLo := by decide
  hStacksVa := by decide
  hDecWorkerCall := by decide
  hDecWorkerDone := by decide
  hDecBlWgInit := by decide
  hDecBlWgAdd := by decide
  hDecBlSpawn := by decide
  hDecBlSelf := by decide
  hDecBlWgWait := by decide
  hDecBlSort1 := by decide
  hDecBlSort2 := by decide
  hDecBlMerge := by decide
  hAdrpWgs := adrPairAt_nop_adr (by decide)
  hAdrpArgs := adrPairAt_nop_adr (by decide)
  hAdrpStacks := adrPairAt_nop_adr (by decide)
  hAdrpWorker := adrPairAt_nop_adr (by decide)

private def parMergesortFastDesc : FastElfCore.FastElfDesc :=
  { entry     := startPc
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3880
          padLen     := 216
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3880
          padLen     := 216
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0x6f000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x6f000
          nonAnonLen := 0 } ]
    brkStart  := 0x108f000#64 }

private theorem parMergesort_parse_ok :
    ∃ img, ElfImage.parse parMergesortBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := parMergesortBytes) (desc := parMergesortFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable abbrev parMergesortAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0, parMergesortHdrBytes)
  , (0x1d4, parMergesortMtReadStdinLimitSlice)
  , (0x210, parMergesortStartSlice)
  , (0x220, parMergesortMtMergeU64Slice)
  , (0x2bc, parMergesortMtSortU64Slice)
  , (0x340, parMergesortMtWgInitSlice)
  , (0x348, parMergesortMtWgAddSlice)
  , (0x350, parMergesortMtWgDoneSlice)
  , (0x374, parMergesortMtWgWaitSlice)
  , (0x3a0, parMergesortMtSpawnSlice)
  , (0x3e8, parMergesortParSortWorkerSlice)
  , (0x40c, parMergesortParMergesortSlice)
  , (0x560, parMergesortIsSortedU64Slice)
  , (0x598, parMergesortEqU64Slice)
  , (0x5c4, parMergesortCMainSlice) ]

private theorem parMergesort_allSlices_ok :
    FastElfCore.checkSortedSubslices parMergesortBytes parMergesortAllSlices = true := by
  exact_refl_true

private theorem parMergesort_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ parMergesortAllSlices) (hlen : sl.length = len) :
    sl = (parMergesortBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound parMergesort_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem parMergesort_hdr_eq :
    parMergesortHdrBytes = parMergesortBytes.take (64 + 56 * 5) := by
  simpa using parMergesort_slice_eq (off := 0) (sl := parMergesortHdrBytes) (len := 344)
    (by simp) (by decide)

private theorem parMergesort_read_slice_eq :
    parMergesortMtReadStdinLimitSlice =
      (parMergesortBytes.drop 0x1d4).take mt_read_stdin_limitAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_start_slice_eq :
    parMergesortStartSlice = (parMergesortBytes.drop 0x210).take startAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_merge_slice_eq :
    parMergesortMtMergeU64Slice = (parMergesortBytes.drop 0x220).take mt_merge_u64Atom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_sort_slice_eq :
    parMergesortMtSortU64Slice = (parMergesortBytes.drop 0x2bc).take mt_sort_u64Atom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_wgInit_slice_eq :
    parMergesortMtWgInitSlice = (parMergesortBytes.drop 0x340).take mt_wg_initAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_wgAdd_slice_eq :
    parMergesortMtWgAddSlice = (parMergesortBytes.drop 0x348).take mt_wg_addAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_wgDone_slice_eq :
    parMergesortMtWgDoneSlice = (parMergesortBytes.drop 0x350).take mt_wg_doneAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_wgWait_slice_eq :
    parMergesortMtWgWaitSlice = (parMergesortBytes.drop 0x374).take mt_wg_waitAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_spawn_slice_eq :
    parMergesortMtSpawnSlice = (parMergesortBytes.drop 0x3a0).take mt_spawnAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_worker_slice_eq :
    parMergesortParSortWorkerSlice =
      (parMergesortBytes.drop 0x3e8).take par_sort_workerAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_parSort_slice_eq :
    parMergesortParMergesortSlice =
      (parMergesortBytes.drop 0x40c).take par_mergesortAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_isSorted_slice_eq :
    parMergesortIsSortedU64Slice =
      (parMergesortBytes.drop 0x560).take is_sorted_u64Atom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_eqU64_slice_eq :
    parMergesortEqU64Slice = (parMergesortBytes.drop 0x598).take eq_u64Atom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_cMain_slice_eq :
    parMergesortCMainSlice = (parMergesortBytes.drop 0x5c4).take c_mainAtom.bytes.length :=
  parMergesort_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))

private theorem parMergesort_worker_words_eq :
    bytesToWords32 parMergesortParSortWorkerSlice = parSortWorkerWords concreteEnv :=
  beq_iff_eq.mp (by exact_refl_true)

private theorem parMergesort_parSort_words_eq :
    bytesToWords32 parMergesortParMergesortSlice = parMergesortWords concreteEnv :=
  beq_iff_eq.mp (by exact_refl_true)

private theorem parMergesort_isSorted_words_eq :
    bytesToWords32 parMergesortIsSortedU64Slice = isSortedU64Words :=
  beq_iff_eq.mp (by exact_refl_true)

private theorem parMergesort_eqU64_words_eq :
    bytesToWords32 parMergesortEqU64Slice = eqU64Words :=
  beq_iff_eq.mp (by exact_refl_true)

private theorem parMergesort_cMain_words_eq :
    bytesToWords32 parMergesortCMainSlice = cMainWords :=
  beq_iff_eq.mp (by exact_refl_true)

private abbrev parMergesortCarveIvs : List (BitVec 64 × Nat) :=
  [ (mtReadStdinLimitPc, 60)
  , (startPc, 16)
  , (mtMergeU64Pc, 156)
  , (mtSortU64Pc, 132)
  , (mtWgInitPc, 8)
  , (mtWgAddPc, 8)
  , (mtWgDonePc, 36)
  , (mtWgWaitPc, 44)
  , (mtSpawnPc, 72)
  , (parSortWorkerPc, 36)
  , (parMergesortPc, 340)
  , (isSortedU64Pc, 56)
  , (eqU64Pc, 44)
  , (cMainPc, 208)
  , (gWgsAddr, 60)
  , (gArgsAddr, 600)
  , (gStacksAddr, 122880)
  , (gDataAddr, 65536)
  , (gParAddr, 65536)
  , (gRefAddr, 65536)
  , (gTmpAddr, 65536)
  , (gRefTmpAddr, 65536) ]

private theorem parMergesort_carveIvs_disjoint :
    AtomSep.ObjLink.rangesDisjointIn parMergesortCarveIvs STACK_BASE_MIN = true := by decide

private theorem carve_code_atom {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {fileOff : Nat} {atom : AtomSep.ObjLink.CodeAtom} {slice : List (BitVec 8)}
    (pc : BitVec 64) (len : Nat) {ws : List (BitVec 32)}
    (hparse : ElfImage.parse parMergesortBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hslice : slice = (parMergesortBytes.drop fileOff).take atom.bytes.length)
    (hcheck : AtomSep.ObjLink.checkPhdrSliceCodeAtom parMergesortHdrBytes fileOff atom parMergesortPl slice = true)
    (ha : parMergesortPl.atomAddr atom.id = pc)
    (hl : atom.bytes.length = len)
    (hw : bytesToWords32 slice = ws) :
    ownMtFrag (Extra := MtDefaultExtra)
        (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom pc len))) ⊢
      codeWords pc ws := by
  have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
    hparse hload parMergesort_hdr_eq hslice hcheck
  rw [ha, hl, hw] at h
  exact h

private theorem carve_code_frag {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {fileOff : Nat} {atom : AtomSep.ObjLink.CodeAtom} {slice : List (BitVec 8)}
    (pc : BitVec 64) (len : Nat)
    (hparse : ElfImage.parse parMergesortBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hslice : slice = (parMergesortBytes.drop fileOff).take atom.bytes.length)
    (hcheck : AtomSep.ObjLink.checkPhdrSliceCodeAtom parMergesortHdrBytes fileOff atom parMergesortPl slice = true)
    (ha : parMergesortPl.atomAddr atom.id = pc)
    (hl : atom.bytes.length = len) :
    ownMtFrag (Extra := MtDefaultExtra)
        (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom pc len))) ⊢
      ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr atom.id) slice)) := by
  have h := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
    hparse hload parMergesort_hdr_eq hslice hcheck
  rw [← ha, ← hl, h]
  exact sep_elim_left

private theorem carve_bss_atom {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {atom : AtomSep.ObjLink.ObjDataAtom} (addr : BitVec 64) (len : Nat)
    (hparse : ElfImage.parse parMergesortBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hcheck : AtomSep.ObjLink.checkPhdrBssDataAtom parMergesortHdrBytes atom parMergesortPl = true)
    (ha : parMergesortPl.atomAddr atom.id = addr)
    (hl : atom.size = len) :
    ownMtFrag (Extra := MtDefaultExtra)
        (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom addr len))) ⊢
      ptsToBytes addr (.own 1) (List.replicate len 0#8) := by
  have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
    hparse hload parMergesort_hdr_eq hcheck
  rw [ha, hl] at h
  exact entails_of_eq h

private theorem realize_of_check {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {fileOff : Nat} {atom : AtomSep.ObjLink.CodeAtom} {slice : List (BitVec 8)}
    (_hparse : ElfImage.parse parMergesortBytes = .ok img)
    (_hload : img.loadState inputs cpu = .ok s0)
    (_hslice : slice = (parMergesortBytes.drop fileOff).take atom.bytes.length)
    (hcheck : AtomSep.ObjLink.checkPhdrSliceCodeAtom parMergesortHdrBytes fileOff atom parMergesortPl slice = true) :
    AtomSep.ObjLink.codeAtomRealizesSlice atom parMergesortPl slice = true := by
  unfold AtomSep.ObjLink.checkPhdrSliceCodeAtom at hcheck
  simp only [Bool.and_eq_true] at hcheck
  exact hcheck.2

private theorem parMergesort_carve_initial {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hparse : ElfImage.parse parMergesortBytes = .ok img)
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ⊢
      iprop(regsOwnAt mainTid (elfInitMachineRegs s0.sp) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdin inputs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            mtRuntimeCodeFromAtoms parMergesortAddrs ∗
            codeWords parSortWorkerPc (parSortWorkerWords concreteEnv) ∗
            codeWords parMergesortPc (parMergesortWords concreteEnv) ∗
            codeWords isSortedU64Pc isSortedU64Words ∗
            codeWords eqU64Pc eqU64Words ∗
            codeWords cMainPc cMainWords ∗
            ptsToBytes gWgsAddr (.own 1) (List.replicate 60 0#8) ∗
            ptsToBytes gArgsAddr (.own 1) (List.replicate 600 0#8) ∗
            ptsToBytes gStacksAddr (.own 1) (List.replicate 122880 0#8) ∗
            ptsToBytes gDataAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gParAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gRefAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gTmpAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gRefTmpAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes (s0.sp - 2048#64) (.own 1) (List.replicate 2048 0#8)) := by
  obtain ⟨_, _, _, _, hstkCap, _, _, _, _, _, _, _⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have hMainStk := loadState_mainStack_ptsToBytes (Extra := MtDefaultExtra) hvalid hbrk hload 2048 (by omega)
  have hLower := mtMemPool_carve_below (Extra := MtDefaultExtra) (m := s0.mem)
    (ivs := parMergesortCarveIvs) (bound := STACK_BASE_MIN) (by decide) parMergesort_carveIvs_disjoint
  have h1 := carve_code_frag mtReadStdinLimitPc 60 hparse hload parMergesort_read_slice_eq parMergesort_mt_read_stdin_limit_slice_ok (by decide) rfl
  have h2 := carve_code_frag startPc 16 hparse hload parMergesort_start_slice_eq parMergesort_start_slice_ok (by decide) rfl
  have h3 := carve_code_frag mtMergeU64Pc 156 hparse hload parMergesort_merge_slice_eq parMergesort_mt_merge_u64_slice_ok (by decide) rfl
  have h4 := carve_code_frag mtSortU64Pc 132 hparse hload parMergesort_sort_slice_eq parMergesort_mt_sort_u64_slice_ok (by decide) rfl
  have h5 := carve_code_frag mtWgInitPc 8 hparse hload parMergesort_wgInit_slice_eq parMergesort_mt_wg_init_slice_ok (by decide) rfl
  have h6 := carve_code_frag mtWgAddPc 8 hparse hload parMergesort_wgAdd_slice_eq parMergesort_mt_wg_add_slice_ok (by decide) rfl
  have h7 := carve_code_frag mtWgDonePc 36 hparse hload parMergesort_wgDone_slice_eq parMergesort_mt_wg_done_slice_ok (by decide) rfl
  have h8 := carve_code_frag mtWgWaitPc 44 hparse hload parMergesort_wgWait_slice_eq parMergesort_mt_wg_wait_slice_ok (by decide) rfl
  have h9 := carve_code_frag mtSpawnPc 72 hparse hload parMergesort_spawn_slice_eq parMergesort_mt_spawn_slice_ok (by decide) rfl
  have hReadSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_read_stdin_limitAtom.id) parMergesortMtReadStdinLimitSlice)) ⊢
      mtOptCode (some mtReadStdinLimitPc) MtImplWords.readStdinLimit := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.readStdinLimit)
      (realize_of_check hparse hload parMergesort_read_slice_eq parMergesort_mt_read_stdin_limit_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_read_stdin_limitAtom.id = mtReadStdinLimitPc)] at h
  have hStartSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr startAtom.id) parMergesortStartSlice)) ⊢
      mtStartSlot startPc cMainPc := by
    have h := mtStartSlot_of_codeAtom (Extra := MtDefaultExtra) (sym := "c_main")
      (realize_of_check hparse hload parMergesort_start_slice_eq parMergesort_start_slice_ok)
      (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
    rwa [(by decide : parMergesortPl.atomAddr startAtom.id = startPc),
         (by decide : parMergesortPl.symAddr "c_main" = cMainPc)] at h
  have hMergeSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_merge_u64Atom.id) parMergesortMtMergeU64Slice)) ⊢
      mtOptCode (some mtMergeU64Pc) MtImplWords.mergeU64 := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.mergeU64)
      (realize_of_check hparse hload parMergesort_merge_slice_eq parMergesort_mt_merge_u64_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_merge_u64Atom.id = mtMergeU64Pc)] at h
  have hSortSlot : iprop(ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_sort_u64Atom.id) parMergesortMtSortU64Slice)) ∗
        ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_merge_u64Atom.id) parMergesortMtMergeU64Slice))) ⊢
      mtOptSortU64Slot (some mtSortU64Pc) := by
    have h := mtSortU64Slot_of_codeAtom (Extra := MtDefaultExtra)
      (realize_of_check hparse hload parMergesort_sort_slice_eq parMergesort_mt_sort_u64_slice_ok)
      (realize_of_check hparse hload parMergesort_merge_slice_eq parMergesort_mt_merge_u64_slice_ok)
      (by decide) (by decide) (by decide) rfl (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_sort_u64Atom.id = mtSortU64Pc)] at h
  have hWgInitSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_initAtom.id) parMergesortMtWgInitSlice)) ⊢
      mtOptCode (some mtWgInitPc) MtImplWords.wgInit := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.wgInit)
      (realize_of_check hparse hload parMergesort_wgInit_slice_eq parMergesort_mt_wg_init_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_wg_initAtom.id = mtWgInitPc)] at h
  have hWgAddSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_addAtom.id) parMergesortMtWgAddSlice)) ⊢
      mtOptCode (some mtWgAddPc) MtImplWords.wgAdd := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.wgAdd)
      (realize_of_check hparse hload parMergesort_wgAdd_slice_eq parMergesort_mt_wg_add_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_wg_addAtom.id = mtWgAddPc)] at h
  have hWgDoneSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_doneAtom.id) parMergesortMtWgDoneSlice)) ⊢
      mtOptCode (some mtWgDonePc) MtImplWords.wgDone := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.wgDone)
      (realize_of_check hparse hload parMergesort_wgDone_slice_eq parMergesort_mt_wg_done_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_wg_doneAtom.id = mtWgDonePc)] at h
  have hWgWaitSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_waitAtom.id) parMergesortMtWgWaitSlice)) ⊢
      mtOptCode (some mtWgWaitPc) MtImplWords.wgWait := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.wgWait)
      (realize_of_check hparse hload parMergesort_wgWait_slice_eq parMergesort_mt_wg_wait_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_wg_waitAtom.id = mtWgWaitPc)] at h
  have hSpawnSlot : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_spawnAtom.id) parMergesortMtSpawnSlice)) ⊢
      mtOptCode (some mtSpawnPc) MtImplWords.spawn := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) (ws := MtImplWords.spawn)
      (realize_of_check hparse hload parMergesort_spawn_slice_eq parMergesort_mt_spawn_slice_ok)
      (by decide) rfl (by decide)
    rwa [(by decide : parMergesortPl.atomAddr mt_spawnAtom.id = mtSpawnPc)] at h
  have hRtBuild :
      iprop(ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_read_stdin_limitAtom.id) parMergesortMtReadStdinLimitSlice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr startAtom.id) parMergesortStartSlice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_merge_u64Atom.id) parMergesortMtMergeU64Slice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_sort_u64Atom.id) parMergesortMtSortU64Slice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_initAtom.id) parMergesortMtWgInitSlice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_addAtom.id) parMergesortMtWgAddSlice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_doneAtom.id) parMergesortMtWgDoneSlice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_wg_waitAtom.id) parMergesortMtWgWaitSlice)) ∗
            ownMtFrag (atTid mainTid (fragCodeAt (parMergesortPl.atomAddr mt_spawnAtom.id) parMergesortMtSpawnSlice))) ⊢
        mtRuntimeCodeFromAtoms parMergesortAddrs := by
    rw [mtRuntimeCodeFromAtoms_eq]
    simp only [parMergesortAddrs, mtOptCode_none, mtOptCodeBound_none, mtOptChanSendSlot_none,
      mtOptChanRecvSlot_none, mtOptChanCloseSlot_none, mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none,
      mt_emp_sep_eq, mt_sep_emp_eq]
    mt_start as ⟨#hF1, ⟨#hF2, ⟨#hF3, ⟨#hF4, ⟨#hF5, ⟨#hF6, ⟨#hF7, ⟨#hF8, #hF9⟩⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []
    · mt_splitl []; · mt_apply hStartSlot; mt_exact hF2
      mt_splitl []; · mt_apply hReadSlot; mt_exact hF1
      mt_splitl []; · mt_apply hSpawnSlot; mt_exact hF9
      mt_splitl []; · mt_apply hMergeSlot; mt_exact hF3
      mt_apply hSortSlot
      mt_splitl []; · mt_exact hF4
      mt_exact hF3
    · mt_splitl []; · mt_apply hWgInitSlot; mt_exact hF5
      mt_splitl []; · mt_apply hWgAddSlot; mt_exact hF6
      mt_splitl []; · mt_apply hWgDoneSlot; mt_exact hF7
      mt_apply hWgWaitSlot; mt_exact hF8
  have h10 := carve_code_atom parSortWorkerPc 36 hparse hload parMergesort_worker_slice_eq parMergesort_par_sort_worker_slice_ok (by decide) rfl parMergesort_worker_words_eq
  have h11 := carve_code_atom parMergesortPc 340 hparse hload parMergesort_parSort_slice_eq parMergesort_par_mergesort_slice_ok (by decide) rfl parMergesort_parSort_words_eq
  have h12 := carve_code_atom isSortedU64Pc 56 hparse hload parMergesort_isSorted_slice_eq parMergesort_is_sorted_u64_slice_ok (by decide) rfl parMergesort_isSorted_words_eq
  have h13 := carve_code_atom eqU64Pc 44 hparse hload parMergesort_eqU64_slice_eq parMergesort_eq_u64_slice_ok (by decide) rfl parMergesort_eqU64_words_eq
  have h14 := carve_code_atom cMainPc 208 hparse hload parMergesort_cMain_slice_eq parMergesort_c_main_slice_ok (by decide) rfl parMergesort_cMain_words_eq
  have h15 := carve_bss_atom gWgsAddr 60 hparse hload parMergesort_g_wgs_bss_ok (by decide) rfl
  have h16 := carve_bss_atom gArgsAddr 600 hparse hload parMergesort_g_args_bss_ok (by decide) rfl
  have h17 := carve_bss_atom gStacksAddr 122880 hparse hload parMergesort_g_stacks_bss_ok (by decide) rfl
  have h18 := carve_bss_atom gDataAddr 65536 hparse hload parMergesort_g_data_bss_ok (by decide) rfl
  have h19 := carve_bss_atom gParAddr 65536 hparse hload parMergesort_g_par_bss_ok (by decide) rfl
  have h20 := carve_bss_atom gRefAddr 65536 hparse hload parMergesort_g_ref_bss_ok (by decide) rfl
  have h21 := carve_bss_atom gTmpAddr 65536 hparse hload parMergesort_g_tmp_bss_ok (by decide) rfl
  have h22 := carve_bss_atom gRefTmpAddr 65536 hparse hload parMergesort_g_ref_tmp_bss_ok (by decide) rfl
  refine (loadState_fullStateFragAtConc_extract_with_stdin (Extra := MtDefaultExtra) .gib64 hvalid hbrk hload).trans ?_
  rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN]
  have hLowerConv : ownMtFrag (Extra := MtDefaultExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)))) ⊢
      iprop(mtRuntimeCodeFromAtoms parMergesortAddrs ∗
            codeWords parSortWorkerPc (parSortWorkerWords concreteEnv) ∗
            codeWords parMergesortPc (parMergesortWords concreteEnv) ∗
            codeWords isSortedU64Pc isSortedU64Words ∗
            codeWords eqU64Pc eqU64Words ∗
            codeWords cMainPc cMainWords ∗
            ptsToBytes gWgsAddr (.own 1) (List.replicate 60 0#8) ∗
            ptsToBytes gArgsAddr (.own 1) (List.replicate 600 0#8) ∗
            ptsToBytes gStacksAddr (.own 1) (List.replicate 122880 0#8) ∗
            ptsToBytes gDataAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gParAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gRefAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gTmpAddr (.own 1) (List.replicate 65536 0#8) ∗
            ptsToBytes gRefTmpAddr (.own 1) (List.replicate 65536 0#8)) := by
    refine hLower.trans ?_
    simp only [List.map, sepBigMt_cons, sepBigMt_nil]
    refine (sep_mono h1 <| sep_mono h2 <| sep_mono h3 <| sep_mono h4 <| sep_mono h5 <|
      sep_mono h6 <| sep_mono h7 <| sep_mono h8 <| sep_mono h9 <| sep_mono h10 <|
      sep_mono h11 <| sep_mono h12 <| sep_mono h13 <| sep_mono h14 <| sep_mono h15 <|
      sep_mono h16 <| sep_mono h17 <| sep_mono h18 <| sep_mono h19 <| sep_mono h20 <|
      sep_mono h21 <| (sep_mono h22 (by exact .rfl : iprop(emp : MtIPropFor MtDefaultExtra) ⊢ iprop(emp))).trans sep_elim_left).trans ?_
    mt_start as ⟨#hF1, ⟨#hF2, ⟨#hF3, ⟨#hF4, ⟨#hF5, ⟨#hF6, ⟨#hF7, ⟨#hF8, ⟨#hF9, hRest⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []
    · mt_apply hRtBuild
      mt_splitl []; · mt_exact hF1
      mt_splitl []; · mt_exact hF2
      mt_splitl []; · mt_exact hF3
      mt_splitl []; · mt_exact hF4
      mt_splitl []; · mt_exact hF5
      mt_splitl []; · mt_exact hF6
      mt_splitl []; · mt_exact hF7
      mt_splitl []; · mt_exact hF8
      mt_exact hF9
    · mt_exact hRest
  refine (sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl <|
    sep_elim_right.trans <| sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl <|
    sep_mono .rfl <| sep_mono hLowerConv hMainStk).trans ?_
  exact entails_of_eq (by simp only [mt_sep_assoc_eq])

/-! ## 5. Main Theorem (`parMergesort_panicFree`) -/

/-- End-to-end whole-binary multi-threaded panic-freedom for `par_mergesort_c.elf`. -/
public theorem parMergesort_panicFree : CaseStudies.MiniThreadRT.ParMergesortPanicFreeStmt := by
  unfold ParMergesortPanicFreeStmt MtPanicFreeStmt
  obtain ⟨img, hparse, hentry, hbrk⟩ := parMergesort_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := MtDefaultExtra) MtCpuPre .gib64 hparse hbrk
    fun cpu inputs s0 hcpu hvalid _hauxv hload => ?_
  rw [hentry]; simp only [MtPanicFreePost, and_true]
  obtain ⟨_, _, _, hsp16, _, _, _, _, _, _, _, _⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  let rt := miniThreadRTImpl (Extra := MtDefaultExtra) parMergesortAddrs
  have hCarve := parMergesort_carve_initial hparse hvalid hbrk hload
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_apply (entails_cut hCarve); mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStdin, ⟨hOut, ⟨hErr, ⟨hFs,
    ⟨hRtAtoms, ⟨#hWorkerCode, ⟨#hParSortCode, ⟨#hSortedCode, ⟨#hEqCode, ⟨#hMainCode,
    ⟨hWgs, ⟨hArgs, ⟨hStacks, ⟨hData, ⟨hPar, ⟨hRef, ⟨hTmp, ⟨hRefTmp, hMainStk⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (runtimeCode_of_atoms (Extra := MtDefaultExtra) parMergesortAddrs))
  mt_splitl [hRtAtoms]
  · mt_splitl []
    · mt_apply (mtCpuLse_of_profile (Extra := MtDefaultExtra) hcpu.2); mt_exact hCpu
    · mt_exact hRtAtoms
  mt_intro #hRt
  mt_apply (entails_cut (parMergesortCode_intro rt concreteEnv))
  mt_splitl []
  · mt_splitl []; · mt_exact hWorkerCode
    mt_splitl []; · mt_exact hParSortCode
    mt_exact hRt
  mt_intro #hParCode
  mt_apply (entails_cut (slotBundle_of_bss (Extra := MtDefaultExtra) gWgsAddr gArgsAddr gStacksAddr))
  mt_splitl [hWgs, hArgs, hStacks]
  · mt_splitl [hWgs]; · mt_exact hWgs
    mt_splitl [hArgs]; · mt_exact hArgs
    mt_exact hStacks
  mt_intro hSlots
  mt_modintro
  mt_apply (wpStop_mono (Extra := MtDefaultExtra) (prog := Program.pureMem)
    (stop1 := termStop MtPanicFreeExitPhi)
    (fun _ _ ⟨term, hterm, hphi⟩ => ⟨term, hterm, by cases term <;> exact hphi⟩) mainTid ⊤ startPc)
  mt_apply (rt.start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs hExit
  mt_apply (c_main_spec rt (stop := termStop MtPanicFreeExitPhi)
    (rb := { elfInitMachineRegs s0.sp with x30 := startPc + 4#64 }) (rem := inputs.stdin)
    rfl concreteEnv_valid
    (by simpa [elfInitMachineRegs, AtomSep.Process.initMachineRegs] using hsp16))
  mt_splitl []; · mt_exact hMainCode
  mt_splitl []; · mt_exact hSortedCode
  mt_splitl []; · mt_exact hEqCode
  mt_splitl []; · mt_exact hParCode
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStdin]; · mt_exact hStdin
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hPar]; · mt_exact hPar
  mt_splitl [hRef]; · mt_exact hRef
  mt_splitl [hTmp]; · mt_exact hTmp
  mt_splitl [hRefTmp]; · mt_exact hRefTmp
  mt_splitl [hSlots]; · mt_exact hSlots
  mt_splitl [hMainStk]; · mt_exact hMainStk
  mt_intro %rb' hRegs'
  mt_specialize hExit with %rb' %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hRegs' hOut hErr hFs
  mt_exact hExit

end CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort
