/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMainLoops
import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import Iris.BI.DerivedLaws
import ProofLib.Core.BV.Bitfield
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Core.BV.FlagsCore

/-!
# Parametric `c_main` Proof for `cas_treiber_stack` (`CasTreiberStackMain`)

Proves `c_main_push_spawn_loop_spec` (`0x1010560..0x10105a0`), `c_main_pop_spawn_loop_spec`
(`0x10105d4..0x10105fc`), and the top-level parametric `c_main_spec` (`0x1010494`) over an
abstract `rt : MiniThreadRTIface Extra casTreiberAddrs` (zero concrete runtime implementation,
camera layout, or `Generated.*` dependencies).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep (MachineRegs fragStdin fragSigAltStack fragSigMask)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. O(1) Local Stepping Macros, Modal Cut Helpers, & Pure-Instruction Evaluators -/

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

private theorem wpStop_cw_pure_lc {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {word : BitVec 32}
    {rb rb' : MachineRegs} (idx : Nat)
    (hget : ws[idx]? = some word)
    (hpc : pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (£ 1 -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc :=
  (BI.sep_mono_left (codeWords_lookup idx hget hpc)).trans (wpStop_pure_step_lc halign heval)

local macro "cm_step " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure (base := cMainPc) (ws := cMainWords) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_intro $hregPat))

local macro "cm_step_lc " hCW:ident "," htr:ident "," hreg:ident "," hlc:ident "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  let hlcPat ← `(mtPat| $hlc:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure_lc (base := cMainPc) (ws := cMainWords) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_intro $hlcPat $hregPat))

private theorem bv64_add_add (a b c d : BitVec 64) (h : b + c = d := by decide) :
    a + b + c = a + d := by rw [BitVec.add_assoc, h]

private theorem bv64_stride_add (base : BitVec 64) (s w : Nat) :
    base + BitVec.ofNat 64 (s * w) + BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * (w + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

private theorem bv64_stride_sub (base : BitVec 64) (s w : Nat) :
    base + BitVec.ofNat 64 (s * (w + 1)) - BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * w) := by
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show BitVec.ofNat 64 s + -BitVec.ofNat 64 s = 0#64 from by
        rw [← BitVec.sub_eq_add_neg, BitVec.sub_self],
      BitVec.add_zero]

private theorem mod16_sub_const {sp c : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hc : c.toNat % 16 = 0 := by decide) : (sp - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

private theorem wpStop_fupd_cut {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {A B : MtIPropFor Extra} (h : A ⊢ |={E, E}=> B) :
    iprop(A ∗ (B -∗ wpStop Program.pureMem stop tid E pc)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hw : iprop(B ∗ (B -∗ wpStop Program.pureMem stop tid E pc)) ⊢
      wpStop Program.pureMem stop tid E pc := by
    mt_start as ⟨hB, hK⟩; mt_apply hK; mt_exact hB
  exact ((BI.sep_mono_left h).trans Iris.fupd_frame_right).trans
    ((Iris.fupd_mono hw).trans wpStop_fupd)

private theorem wpStop_bupd_cut {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {A B : MtIPropFor Extra} (h : A ⊢ |==> B) :
    iprop(A ∗ (B -∗ wpStop Program.pureMem stop tid E pc)) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_fupd_cut (h.trans (bupd_fupd (E := E)))

private theorem ptsToBytes_to_ptsTo32 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 4) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v : BitVec 32, ptsTo32 addr (.own 1) v) := by
  match bs with
  | [b0, b1, b2, b3] =>
    mt_start as h
    mt_exists (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0)
    rw [← ptsTo32_of_ptsToBytes4]
    mt_exact h
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private theorem bv64_udiv_ofNat {a b : Nat} (ha : a < 2 ^ 64) (_hb_pos : 0 < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a) / (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hlt : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  rw [Nat.mod_eq_of_lt hlt]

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

private theorem ev_adr (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (imm target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr false rd imm))
    (htgt : pc + imm = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, Bool.false_eq_true, ↓reduceIte, htgt])

private theorem ev_adrp (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (imm target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr true rd imm))
    (htgt : (pc &&& 0xfffffffffffff000#64) + imm = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, ↓reduceIte, htgt])

private theorem ev_add_imm64 (pc : BitVec 64) (word : BitVec 32) (rd rn : Reg) (imm12 : BitVec 12)
    (sh : Bool) (val : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .ADD rd rn imm12 sh))
    (hval : (if sh then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = val) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + val)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, hval, readReg_W64, writeReg_W64])

private theorem ev_add64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .ADD rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_movz32 (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (imm16 : BitVec 16)
    (hw : Nat) (val : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.moveWide .W32 .MOVZ rd imm16 hw))
    (hval : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 imm16 <<< hw)) = val) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd val) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, writeReg_W32, hval])

private theorem ev_movn32_zero (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.moveWide .W32 .MOVN rd 0#16 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd 0xffffffff#64) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, writeReg_W32]
    rfl)

private theorem ev_bl (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl off)) (htgt : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb.writeReg64 .x30 (pc + 4#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, htgt])

private theorem ev_lsr_x24_x0_3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd343fc18#32 rb =
      some (pc + 4#64, rb.writeReg64 .x24 (rb.readReg64 .x0 >>> (3 : Nat))) :=
  evalPureWord?_of_dec (inst := .bitfield .W64 .UBFM .x24 .x0 3 63) (by decide) rfl
    (by
      simp only [AtomSep.evalPureInstr?, AtomSep.evalBitfieldPure, readReg_W64, writeReg_W64]
      rw [AtomSep.BV.evalBitfield_W64_UBFM_lsr _ _ 3 (by omega)])

private theorem ev_cbz_x24_taken (rb : MachineRegs) (h0 : rb.readReg64 .x24 = 0#64) :
    evalPureWord? 0x10104c0#64 0xb4000df8#32 rb = some (0x101067c#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x24 0x1bc#64) (by decide) rfl
    (by simp only [AtomSep.evalPureInstr?, readReg_W64, h0]; rfl)

private theorem ev_cbz_x24_notTaken (rb : MachineRegs) (hne : rb.readReg64 .x24 ≠ 0#64) :
    evalPureWord? 0x10104c0#64 0xb4000df8#32 rb = some (0x10104c4#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x24 0x1bc#64) (by decide) rfl
    (by simp only [AtomSep.evalPureInstr?, readReg_W64, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rfl)

private theorem ev_cmp_x19_32 (pc : BitVec 64) (rb : MachineRegs) (gotLen : Nat)
    (hx19 : rb.x19 = BitVec.ofNat 64 gotLen) (hgot : gotLen ≤ 65536) :
    ∃ ps : PState, ps.c = decide (32 ≤ gotLen) ∧
      evalPureWord? pc 0xf100827f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0xf100827f#32 = some (.addSubImm .W64 .SUBS .xzr .x19 32#12 false) := by decide
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 gotLen) 32#64, ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.subPState_c]
    have hiff : ((32#64 : BitVec 64) ≤ BitVec.ofNat 64 gotLen) ↔ 32 ≤ gotLen := by
      rw [BitVec.le_def]
      simp only [BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 by decide,
        Nat.mod_eq_of_lt (by omega : gotLen < 2 ^ 64)]
    exact decide_eq_decide.mpr hiff
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W64, readReg64_x19, hx19,
      writeReg_W64, writeReg64_xzr]
    simp [AtomSep.subPState]

private theorem ev_csel_x26_lo (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9a88331a#32 rb =
      some (pc + 4#64, rb.writeReg64 .x26 (if ConditionHolds .CC rb.pstate then rb.readReg64 .x24 else rb.readReg64 .x8)) :=
  evalPureWord?_of_dec (inst := .condSelect .W64 .CSEL .x26 .x24 .x8 .CC) (by decide) rfl
    (by simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, readReg_W64, writeReg_W64])

private theorem ev_udiv_x8 (pc : BitVec 64) (rb : MachineRegs) (hnz : rb.readReg64 .x26 ≠ 0#64) :
    evalPureWord? pc 0x9ada0b68#32 rb =
      some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x27 / rb.readReg64 .x26)) :=
  evalPureWord?_of_dec (inst := .dataProc2 .W64 .UDIV .x8 .x27 .x26) (by decide) rfl
    (by
      have hbeq : (rb.readReg64 .x26 == 0#64) = false := beq_eq_false_iff_ne.mpr hnz
      simp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, readReg_W64, writeReg_W64,
        hbeq, Bool.false_eq_true, ↓reduceIte])

private theorem ev_udiv_x9 (pc : BitVec 64) (rb : MachineRegs) (hnz : rb.readReg64 .x26 ≠ 0#64) :
    evalPureWord? pc 0x9ada0b69#32 rb =
      some (pc + 4#64, rb.writeReg64 .x9 (rb.readReg64 .x27 / rb.readReg64 .x26)) :=
  evalPureWord?_of_dec (inst := .dataProc2 .W64 .UDIV .x9 .x27 .x26) (by decide) rfl
    (by
      have hbeq : (rb.readReg64 .x26 == 0#64) = false := beq_eq_false_iff_ne.mpr hnz
      simp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, readReg_W64, writeReg_W64,
        hbeq, Bool.false_eq_true, ↓reduceIte])

private theorem ev_cmp_x26_x28 (pc : BitVec 64) (rb : MachineRegs) (a b : Nat)
    (ha : rb.x26 = BitVec.ofNat 64 a) (hb : rb.x28 = BitVec.ofNat 64 b)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (a = b) ∧
      evalPureWord? pc 0xeb1c035f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0xeb1c035f#32 = some (.addSubShift .W64 .SUBS .xzr .x26 .x28 .LSL 0) := by decide
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b), ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.subPState_z]
    cases h : decide (a = b)
    · simp only [decide_eq_false_iff_not] at h
      refine beq_eq_false_iff_ne.mpr fun heq => h ?_
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at this
      exact this
    · simp only [decide_eq_true_eq] at h; subst h; simp
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, readReg64_x26, readReg64_x28,
      ha, hb, writeReg_W64, writeReg64_xzr]
    simp [AtomSep.subPState]

private theorem ev_subs_x27_1 (pc : BitVec 64) (rb : MachineRegs) (k : Nat)
    (hk : rb.x27 = BitVec.ofNat 64 (k + 1)) (hlt : k + 1 < 2 ^ 64) :
    ∃ ps : PState, ps.z = decide (k = 0) ∧
      evalPureWord? pc 0xf100077b#32 rb =
        some (pc + 4#64, (rb.writeReg64 .x27 (BitVec.ofNat 64 k)).setPState ps) := by
  have hdec : Arm64.decode 0xf100077b#32 = some (.addSubImm .W64 .SUBS .x27 .x27 1#12 false) := by decide
  have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (1#64 : BitVec 64) + (-1#64) = 0#64 by decide, BitVec.add_zero]
  refine ⟨AtomSep.subPState (BitVec.ofNat 64 (k + 1)) 1#64, ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.subPState_z]
    cases k with
    | zero => decide
    | succ k' =>
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide,
        Nat.mod_eq_of_lt hlt] at this
      omega
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W64, readReg64_x27,
      hk, writeReg_W64]
    simp [AtomSep.subPState]; rw [hsub]

private theorem ev_bne (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .NE off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.z then pc + 4#64 else pc + off, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hz : rb.pstate.z <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false])

-- Hoisted pure evaluation lemmas for `c_main`
private theorem ev_cm_2 (rb : MachineRegs) :
    evalPureWord? 0x101049c#64 0x10181440#32 rb = some (0x101049c#64 + 4#64, rb.writeReg64 .x0 gDataAddr) :=
  ev_adr 0x101049c#64 0x10181440#32 .x0 (gDataAddr - 0x101049c#64) gDataAddr rb (by decide) (by decide)
private theorem ev_cm_3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52a00021#32 rb = some (pc + 4#64, rb.writeReg64 .x1 65536#64) :=
  ev_movz32 pc 0x52a00021#32 .x1 1#16 16 65536#64 rb (by decide) rfl
private theorem ev_cm_9 (rb : MachineRegs) :
    evalPureWord? 0x10104b8#64 0x97ffff49#32 rb = some (mtReadStdinPc, rb.writeReg64 .x30 (0x10104b8#64 + 4#64)) :=
  ev_bl 0x10104b8#64 0x97ffff49#32 (mtReadStdinPc - 0x10104b8#64) mtReadStdinPc rb (by decide) (by decide)
private theorem ev_cm_12 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003f3#32 rb = some (pc + 4#64, rb.writeReg64 .x19 (rb.readReg64 .x0)) :=
  ev_mov64 pc 0xaa0003f3#32 .x19 .x0 rb (by decide)
private theorem ev_cm_13 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f9#32 rb = some (pc + 4#64, rb.writeReg64 .x25 0#64) :=
  ev_mov_zero pc 0xaa1f03f9#32 .x25 rb (by decide)
private theorem ev_cm_14 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f7#32 rb = some (pc + 4#64, rb.writeReg64 .x23 0#64) :=
  ev_mov_zero pc 0xaa1f03f7#32 .x23 rb (by decide)
private theorem ev_cm_15 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x12800008#32 rb = some (pc + 4#64, rb.writeReg64 .x8 0xffffffff#64) :=
  ev_movn32_zero pc 0x12800008#32 .x8 rb (by decide)
private theorem ev_cm_17 (rb : MachineRegs) :
    evalPureWord? 0x10104d8#64 0x10181269#32 rb = some (0x10104d8#64 + 4#64, rb.writeReg64 .x9 gDataAddr) :=
  ev_adr 0x10104d8#64 0x10181269#32 .x9 (gDataAddr - 0x10104d8#64) gDataAddr rb (by decide) (by decide)
private theorem ev_cm_18 (rb : MachineRegs) :
    evalPureWord? 0x10104dc#64 0x9000008a#32 rb = some (0x10104dc#64 + 4#64, rb.writeReg64 .x10 0x1020000#64) :=
  ev_adrp 0x10104dc#64 0x9000008a#32 .x10 0x10000#64 0x1020000#64 rb (by decide) (by decide)
private theorem ev_cm_19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x911b014a#32 rb = some (pc + 4#64, rb.writeReg64 .x10 (rb.readReg64 .x10 + 0x6c0#64)) :=
  ev_add_imm64 pc 0x911b014a#32 .x10 .x10 0x6c0#12 false 0x6c0#64 rb (by decide) rfl
private theorem ev_cm_20 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1803eb#32 rb = some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x24)) :=
  ev_mov64 pc 0xaa1803eb#32 .x11 .x24 rb (by decide)
private theorem ev_cm_30 (rb : MachineRegs) :
    evalPureWord? 0x101050c#64 0x10080d20#32 rb = some (0x101050c#64 + 4#64, rb.writeReg64 .x0 gHeadAddr) :=
  ev_adr 0x101050c#64 0x10080d20#32 .x0 (gHeadAddr - 0x101050c#64) gHeadAddr rb (by decide) (by decide)
private theorem ev_cm_31 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x12800001#32 rb = some (pc + 4#64, rb.writeReg64 .x1 0xffffffff#64) :=
  ev_movn32_zero pc 0x12800001#32 .x1 rb (by decide)
private theorem ev_cm_32 (rb : MachineRegs) :
    evalPureWord? 0x1010514#64 0x97ffff45#32 rb = some (mtAtomicU64InitPc, rb.writeReg64 .x30 (0x1010514#64 + 4#64)) :=
  ev_bl 0x1010514#64 0x97ffff45#32 (mtAtomicU64InitPc - 0x1010514#64) mtAtomicU64InitPc rb (by decide) (by decide)
private theorem ev_cm_34 (rb : MachineRegs) :
    evalPureWord? 0x101051c#64 0x10180cf4#32 rb = some (0x101051c#64 + 4#64, rb.writeReg64 .x20 gWgPushAddr) :=
  ev_adr 0x101051c#64 0x10180cf4#32 .x20 (gWgPushAddr - 0x101051c#64) gWgPushAddr rb (by decide) (by decide)
private theorem ev_cm_35 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x20)) :=
  ev_mov64 pc 0xaa1403e0#32 .x0 .x20 rb (by decide)
private theorem ev_cm_36 (rb : MachineRegs) :
    evalPureWord? 0x1010524#64 0x97ffff4a#32 rb = some (mtWgInitPc, rb.writeReg64 .x30 (0x1010524#64 + 4#64)) :=
  ev_bl 0x1010524#64 0x97ffff4a#32 (mtWgInitPc - 0x1010524#64) mtWgInitPc rb (by decide) (by decide)
private theorem ev_cm_38 (rb : MachineRegs) :
    evalPureWord? 0x101052c#64 0x10180fa0#32 rb = some (0x101052c#64 + 4#64, rb.writeReg64 .x0 gWgPopAddr) :=
  ev_adr 0x101052c#64 0x10180fa0#32 .x0 (gWgPopAddr - 0x101052c#64) gWgPopAddr rb (by decide) (by decide)
private theorem ev_cm_39 (rb : MachineRegs) :
    evalPureWord? 0x1010530#64 0x97ffff47#32 rb = some (mtWgInitPc, rb.writeReg64 .x30 (0x1010530#64 + 4#64)) :=
  ev_bl 0x1010530#64 0x97ffff47#32 (mtWgInitPc - 0x1010530#64) mtWgInitPc rb (by decide) (by decide)
private theorem ev_cm_41 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800088#32 rb = some (pc + 4#64, rb.writeReg64 .x8 4#64) :=
  ev_movz32 pc 0x52800088#32 .x8 4#16 0 4#64 rb (by decide) rfl
private theorem ev_cm_42 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03fb#32 rb = some (pc + 4#64, rb.writeReg64 .x27 0#64) :=
  ev_mov_zero pc 0xaa1f03fb#32 .x27 rb (by decide)
private theorem ev_cm_43 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03fc#32 rb = some (pc + 4#64, rb.writeReg64 .x28 0#64) :=
  ev_mov_zero pc 0xaa1f03fc#32 .x28 rb (by decide)
private theorem ev_cm_45 (rb : MachineRegs) :
    evalPureWord? 0x1010548#64 0x10200f13#32 rb = some (0x1010548#64 + 4#64, rb.writeReg64 .x19 gArgsAddr) :=
  ev_adr 0x1010548#64 0x10200f13#32 .x19 (gArgsAddr - 0x1010548#64) gArgsAddr rb (by decide) (by decide)
private theorem ev_cm_46 (rb : MachineRegs) :
    evalPureWord? 0x101054c#64 0xd0000215#32 rb = some (0x101054c#64 + 4#64, rb.writeReg64 .x21 0x1052000#64) :=
  ev_adrp 0x101054c#64 0xd0000215#32 .x21 0x42000#64 0x1052000#64 rb (by decide) (by decide)
private theorem ev_cm_47 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x911e42b5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x21 + 0x790#64)) :=
  ev_add_imm64 pc 0x911e42b5#32 .x21 .x21 0x790#12 false 0x790#64 rb (by decide) rfl
private theorem ev_cm_50 (rb : MachineRegs) :
    evalPureWord? 0x101055c#64 0x10fff2d6#32 rb = some (0x101055c#64 + 4#64, rb.writeReg64 .x22 pushWorkerPc) :=
  ev_adr 0x101055c#64 0x10fff2d6#32 .x22 (pushWorkerPc - 0x101055c#64) pushWorkerPc rb (by decide) (by decide)
private theorem ev_cm_52 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b1b031b#32 rb = some (pc + 4#64, rb.writeReg64 .x27 (rb.readReg64 .x24 + rb.readReg64 .x27)) :=
  ev_add64 pc 0x8b1b031b#32 .x27 .x24 .x27 rb (by decide)
private theorem ev_cm_54 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800021#32 rb = some (pc + 4#64, rb.writeReg64 .x1 1#64) :=
  ev_movz32 pc 0x52800021#32 .x1 1#16 0 1#64 rb (by decide) rfl
private theorem ev_cm_57 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100079c#32 rb = some (pc + 4#64, rb.writeReg64 .x28 (rb.readReg64 .x28 + 1#64)) :=
  ev_add_imm64 pc 0x9100079c#32 .x28 .x28 1#12 false 1#64 rb (by decide) rfl
private theorem ev_cm_59 (rb : MachineRegs) :
    evalPureWord? 0x1010580#64 0x97ffff35#32 rb = some (mtWgAddPc, rb.writeReg64 .x30 (0x1010580#64 + 4#64)) :=
  ev_bl 0x1010580#64 0x97ffff35#32 (mtWgAddPc - 0x1010580#64) mtWgAddPc rb (by decide) (by decide)
private theorem ev_cm_60 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1603e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x22)) :=
  ev_mov64 pc 0xaa1603e0#32 .x0 .x22 rb (by decide)
private theorem ev_cm_61 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1303e1#32 rb = some (pc + 4#64, rb.writeReg64 .x1 (rb.readReg64 .x19)) :=
  ev_mov64 pc 0xaa1303e1#32 .x1 .x19 rb (by decide)
private theorem ev_cm_62 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1503e2#32 rb = some (pc + 4#64, rb.writeReg64 .x2 (rb.readReg64 .x21)) :=
  ev_mov64 pc 0xaa1503e2#32 .x2 .x21 rb (by decide)
private theorem ev_cm_63 (rb : MachineRegs) :
    evalPureWord? 0x1010590#64 0x97ffff47#32 rb = some (mtSpawnPc, rb.writeReg64 .x30 (0x1010590#64 + 4#64)) :=
  ev_bl 0x1010590#64 0x97ffff47#32 (mtSpawnPc - 0x1010590#64) mtSpawnPc rb (by decide) (by decide)
private theorem ev_cm_65 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91006273#32 rb = some (pc + 4#64, rb.writeReg64 .x19 (rb.readReg64 .x19 + 24#64)) :=
  ev_add_imm64 pc 0x91006273#32 .x19 .x19 24#12 false 24#64 rb (by decide) rfl
private theorem ev_cm_66 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91400ab5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x21 + 8192#64)) :=
  ev_add_imm64 pc 0x91400ab5#32 .x21 .x21 2#12 true 8192#64 rb (by decide) rfl
private theorem ev_cm_67 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54fffe01#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + (-64#64), rb) :=
  ev_bne pc 0x54fffe01#32 (-64#64) rb (by decide)
private theorem ev_cm_69 (rb : MachineRegs) :
    evalPureWord? 0x10105a8#64 0x10180880#32 rb = some (0x10105a8#64 + 4#64, rb.writeReg64 .x0 gWgPushAddr) :=
  ev_adr 0x10105a8#64 0x10180880#32 .x0 (gWgPushAddr - 0x10105a8#64) gWgPushAddr rb (by decide) (by decide)
private theorem ev_cm_70 (rb : MachineRegs) :
    evalPureWord? 0x10105ac#64 0x97ffff35#32 rb = some (mtWgWaitPc, rb.writeReg64 .x30 (0x10105ac#64 + 4#64)) :=
  ev_bl 0x10105ac#64 0x97ffff35#32 (mtWgWaitPc - 0x10105ac#64) mtWgWaitPc rb (by decide) (by decide)
private theorem ev_cm_72 (rb : MachineRegs) :
    evalPureWord? 0x10105b4#64 0x10200bb3#32 rb = some (0x10105b4#64 + 4#64, rb.writeReg64 .x19 gArgsAddr) :=
  ev_adr 0x10105b4#64 0x10200bb3#32 .x19 (gArgsAddr - 0x10105b4#64) gArgsAddr rb (by decide) (by decide)
private theorem ev_cm_73 (rb : MachineRegs) :
    evalPureWord? 0x10105b8#64 0xd0000254#32 rb = some (0x10105b8#64 + 4#64, rb.writeReg64 .x20 0x105a000#64) :=
  ev_adrp 0x10105b8#64 0xd0000254#32 .x20 0x4a000#64 0x105a000#64 rb (by decide) (by decide)
private theorem ev_cm_74 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x911e4294#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x20 + 0x790#64)) :=
  ev_add_imm64 pc 0x911e4294#32 .x20 .x20 0x790#12 false 0x790#64 rb (by decide) rfl
private theorem ev_cm_76 (rb : MachineRegs) :
    evalPureWord? 0x10105c4#64 0x10180af5#32 rb = some (0x10105c4#64 + 4#64, rb.writeReg64 .x21 gWgPopAddr) :=
  ev_adr 0x10105c4#64 0x10180af5#32 .x21 (gWgPopAddr - 0x10105c4#64) gWgPopAddr rb (by decide) (by decide)
private theorem ev_cm_78 (rb : MachineRegs) :
    evalPureWord? 0x10105cc#64 0x10fff176#32 rb = some (0x10105cc#64 + 4#64, rb.writeReg64 .x22 popWorkerPc) :=
  ev_adr 0x10105cc#64 0x10fff176#32 .x22 (popWorkerPc - 0x10105cc#64) popWorkerPc rb (by decide) (by decide)
private theorem ev_cm_79 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1a03fb#32 rb = some (pc + 4#64, rb.writeReg64 .x27 (rb.readReg64 .x26)) :=
  ev_mov64 pc 0xaa1a03fb#32 .x27 .x26 rb (by decide)
private theorem ev_cm_80 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1503e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x21)) :=
  ev_mov64 pc 0xaa1503e0#32 .x0 .x21 rb (by decide)
private theorem ev_cm_82 (rb : MachineRegs) :
    evalPureWord? 0x10105dc#64 0x97ffff1e#32 rb = some (mtWgAddPc, rb.writeReg64 .x30 (0x10105dc#64 + 4#64)) :=
  ev_bl 0x10105dc#64 0x97ffff1e#32 (mtWgAddPc - 0x10105dc#64) mtWgAddPc rb (by decide) (by decide)
private theorem ev_cm_85 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e2#32 rb = some (pc + 4#64, rb.writeReg64 .x2 (rb.readReg64 .x20)) :=
  ev_mov64 pc 0xaa1403e2#32 .x2 .x20 rb (by decide)
private theorem ev_cm_86 (rb : MachineRegs) :
    evalPureWord? 0x10105ec#64 0x97ffff30#32 rb = some (mtSpawnPc, rb.writeReg64 .x30 (0x10105ec#64 + 4#64)) :=
  ev_bl 0x10105ec#64 0x97ffff30#32 (mtSpawnPc - 0x10105ec#64) mtSpawnPc rb (by decide) (by decide)
private theorem ev_cm_89 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91400a94#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x20 + 8192#64)) :=
  ev_add_imm64 pc 0x91400a94#32 .x20 .x20 2#12 true 8192#64 rb (by decide) rfl
private theorem ev_cm_90 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54fffec1#32 rb = some (if rb.pstate.z then pc + 4#64 else pc + (-40#64), rb) :=
  ev_bne pc 0x54fffec1#32 (-40#64) rb (by decide)
private theorem ev_cm_92 (rb : MachineRegs) :
    evalPureWord? 0x1010604#64 0x101808e0#32 rb = some (0x1010604#64 + 4#64, rb.writeReg64 .x0 gWgPopAddr) :=
  ev_adr 0x1010604#64 0x101808e0#32 .x0 (gWgPopAddr - 0x1010604#64) gWgPopAddr rb (by decide) (by decide)
private theorem ev_cm_93 (rb : MachineRegs) :
    evalPureWord? 0x1010608#64 0x97ffff1e#32 rb = some (mtWgWaitPc, rb.writeReg64 .x30 (0x1010608#64 + 4#64)) :=
  ev_bl 0x1010608#64 0x97ffff1e#32 (mtWgWaitPc - 0x1010608#64) mtWgWaitPc rb (by decide) (by decide)

/-! ## 2. Push Worker Spawn Loop (`0x1010560..0x10105a0` -> `0x10105a4`) -/

private theorem c_main_push_spawn_loop_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : CasGhost} {γPush : rt.WgHandle}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hgNodes : g.gNodes = gNodesAddr)
    (hn_le : g.n ≤ 8192) (hW_pos : 0 < g.workers) (hW_le : g.workers ≤ 4) (_hW_le_n : g.workers ≤ g.n) :
    let Qpush : Fin g.workers → MtIPropFor Extra :=
      fun w => bigSepRange (chunkPt g.n g.workers w.val) (chunkPt g.n g.workers (w.val + 1)) (setElem g.γPushed)
    ∀ (rem w : Nat) (rb : MachineRegs) (r : ExclRes),
      1 ≤ rem → w + rem = g.workers →
      rb.x19 = gArgsAddr + BitVec.ofNat 64 (24 * w) →
      rb.x20 = gWgPushAddr →
      rb.x21 = gPushStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) →
      rb.x22 = pushWorkerPc →
      rb.x24 = BitVec.ofNat 64 g.n →
      rb.x26 = BitVec.ofNat 64 g.workers →
      rb.x27 = BitVec.ofNat 64 (w * g.n) →
      rb.x28 = BitVec.ofNat 64 w →
      iprop(rt.RuntimeCode ∗
            codeWords treiberPushPc treiberPushWords ∗
            codeWords pushWorkerPc pushWorkerWords ∗
            codeWords cMainPc cMainWords ∗
            rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
            rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗
            erasedTrace ∗
            (singleThread (.own 1) ∨ multiThreaded) ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            tpidrOwnAt tid dqTp tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            rt.WgAdder γPush w ∗
            bigSepFin rem (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
              ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val))) (.own 1) v0 ∗
              ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)) + 8#64) (.own 1) v1 ∗
              ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)) + 16#64) (.own 1) v2)) ∗
            bigSepFin rem (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
              ptsToBytes (gPushStacksAddr + BitVec.ofNat 64 (8192 * (w + i.val))) (.own 1) sbs)) ∗
            bigSepFin rem (fun i =>
              bigSepRange (chunkPt g.n g.workers (w + i.val)) (chunkPt g.n g.workers (w + i.val + 1))
                (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32))) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rb.sp ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
               rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26⌝ -∗
              multiThreaded -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              tpidrOwnAt tid dqTp tp -∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
              ownMtFrag (atTid tid (fragSigMask sm)) -∗
              rt.WgAdder γPush g.workers -∗
              bigSepFin rem (fun i =>
                workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)))
                  (w + i.val) (chunkPt g.n g.workers (w + i.val)) (chunkPt g.n g.workers (w + i.val + 1))) -∗
              wpStop Program.pureMem stop tid ⊤ 0x10105a4#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x1010560#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  dsimp only
  let Qpush : Fin g.workers → MtIPropFor Extra :=
    fun w => bigSepRange (chunkPt g.n g.workers w.val) (chunkPt g.n g.workers (w.val + 1)) (setElem g.γPushed)
  haveI := rt.persistent_WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro w rb r _ hwrem hx19 hx20 hx21 hx22 hx24 hx26 hx27 hx28
    have hw_lt : w < g.workers := by omega
    have hW_nz : rb.readReg64 .x26 ≠ 0#64 := by
      reg_proj [hx26]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 by decide,
        Nat.mod_eq_of_lt (by omega : g.workers < 2 ^ 64)] at this
      omega
    let argAddr : BitVec 64 := gArgsAddr + BitVec.ofNat 64 (24 * w)
    let stkTop : BitVec 64 := gPushStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))
    let lo : Nat := chunkPt g.n g.workers w
    let hi : Nat := chunkPt g.n g.workers (w + 1)
    have hlo_eq : BitVec.ofNat 64 (w * g.n) / BitVec.ofNat 64 g.workers = BitVec.ofNat 64 lo :=
      bv64_udiv_ofNat (by have : w * g.n ≤ 4 * 8192 := Nat.mul_le_mul (by omega) hn_le; omega) hW_pos (by omega)
    have hwn_add : BitVec.ofNat 64 g.n + BitVec.ofNat 64 (w * g.n) = BitVec.ofNat 64 ((w + 1) * g.n) := by
      rw [← BitVec.ofNat_add]; congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hhi_eq : BitVec.ofNat 64 ((w + 1) * g.n) / BitVec.ofNat 64 g.workers = BitVec.ofNat 64 hi :=
      bv64_udiv_ofNat (by have : (w + 1) * g.n ≤ 4 * 8192 := Nat.mul_le_mul (by omega) hn_le; omega) hW_pos (by omega)
    have hstk_align : stkTop.toNat % 16 = 0 := by
      simp only [stkTop, BitVec.toNat_add, gPushStacksAddr, BitVec.toNat_ofNat]; omega
    have hstk_ne16 : stkTop ≠ 16#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [stkTop, BitVec.toNat_add, gPushStacksAddr, BitVec.toNat_ofNat] at this; omega
    have hstk_sub : stkTop - 8192#64 = gPushStacksAddr + BitVec.ofNat 64 (8192 * w) :=
      bv64_stride_sub gPushStacksAddr 8192 w
    mt_start as ⟨#hrt, ⟨#hPushC, ⟨#hWkrC, ⟨#hCW, ⟨#hatom, ⟨#hwg, ⟨#htr, ⟨hMt, ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm, ⟨hadd, ⟨hargs, ⟨hstks, ⟨hnodes, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- Peel head (`i = 0`) from `hargs`, `hstks`, `hnodes`
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 1) (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val))) (.own 1) v0 ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)) + 8#64) (.own 1) v1 ∗
        ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)) + 16#64) (.own 1) v2)) ⊢
      iprop((∃ v0 v1 v2 : BitVec 64,
          ptsTo64 argAddr (.own 1) v0 ∗ ptsTo64 (argAddr + 8#64) (.own 1) v1 ∗ ptsTo64 (argAddr + 16#64) (.own 1) v2) ∗
        bigSepFin rem' (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val))) (.own 1) v0 ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val)) + 8#64) (.own 1) v1 ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val)) + 16#64) (.own 1) v2))) by
      conv => lhs; rw [bigSepFin_succ]
      refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
        have h : w + i.succ.val = (w + 1) + i.val := by simp; omega
        rw [h]; exact .rfl)).mp
      simp only [Fin.val_zero, Nat.add_zero, argAddr]; exact .rfl))
    mt_splitl [hargs]; · mt_exact hargs
    mt_intro ⟨⟨%av0, ⟨%av1, ⟨%av2, ⟨ha0, ⟨ha1, ha2⟩⟩⟩⟩⟩, hargs'⟩
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 1) (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
        ptsToBytes (gPushStacksAddr + BitVec.ofNat 64 (8192 * (w + i.val))) (.own 1) sbs)) ⊢
      iprop((∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗ ptsToBytes (stkTop - 8192#64) (.own 1) sbs) ∗
        bigSepFin rem' (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
          ptsToBytes (gPushStacksAddr + BitVec.ofNat 64 (8192 * ((w + 1) + i.val))) (.own 1) sbs))) by
      conv => lhs; rw [bigSepFin_succ]
      refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
        have h : w + i.succ.val = (w + 1) + i.val := by simp; omega
        rw [h]; exact .rfl)).mp
      simp only [Fin.val_zero, Nat.add_zero, hstk_sub]; exact .rfl))
    mt_splitl [hstks]; · mt_exact hstks
    mt_intro ⟨⟨%stkBs, ⟨%hstkLen, hstk0⟩⟩, hstks'⟩
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 1) (fun i =>
        bigSepRange (chunkPt g.n g.workers (w + i.val)) (chunkPt g.n g.workers (w + i.val + 1))
          (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32))) ⊢
      iprop(bigSepRange lo hi (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32)) ∗
        bigSepFin rem' (fun i =>
          bigSepRange (chunkPt g.n g.workers ((w + 1) + i.val)) (chunkPt g.n g.workers ((w + 1) + i.val + 1))
            (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32)))) by
      conv => lhs; rw [bigSepFin_succ]
      refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
        have h : w + i.succ.val = (w + 1) + i.val := by simp; omega
        rw [h]; exact .rfl)).mp
      simp only [Fin.val_zero, Nat.add_zero, lo, hi]; exact .rfl))
    mt_splitl [hnodes]; · mt_exact hnodes
    mt_intro ⟨hnodes0, hnodes'⟩
    -- 0x1010560..0x1010570: udiv x8; add x27, x24, x27; mov x0, x20; mov w1, #1; udiv x9
    cm_step hCW, htr, hreg, 51, (ev_udiv_x8 0x1010560#64 rb hW_nz)
    let r51 := rb.writeReg64 .x8 (rb.readReg64 .x27 / rb.readReg64 .x26)
    cm_step hCW, htr, hreg, 52, (ev_cm_52 0x1010564#64 r51)
    let r52 := r51.writeReg64 .x27 (r51.readReg64 .x24 + r51.readReg64 .x27)
    cm_step hCW, htr, hreg, 53, (ev_cm_35 0x1010568#64 r52)
    let r53 := r52.writeReg64 .x0 (r52.readReg64 .x20)
    cm_step hCW, htr, hreg, 54, (ev_cm_54 0x101056c#64 r53)
    let r54 := r53.writeReg64 .x1 1#64
    have hW_nz54 : r54.readReg64 .x26 ≠ 0#64 := by reg_proj [r54, r53, r52, r51]; exact hW_nz
    cm_step hCW, htr, hreg, 55, (ev_udiv_x9 0x1010570#64 r54 hW_nz54)
    let r55 := r54.writeReg64 .x9 (r54.readReg64 .x27 / r54.readReg64 .x26)
    -- 0x1010574: stp x28, x8, [x19]
    apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x1010574#64) (word := 0xa900227c#32)
      (rt1 := .x28) (rt2 := .x8) (rn := .x19) (off := 0#64) (ea := argAddr)
      (old1 := av0) (old2 := av1) (rb := r55) (r := r)
      (by decide) (by decide) (fun h => by cases h)
      (by reg_proj [r55, r54, r53, r52, r51, hx19, argAddr, BitVec.add_zero]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 56 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [ha0]; · mt_exact ha0
    mt_splitl [ha1]; · mt_exact ha1
    mt_intro hreg hex ha0 ha1
    -- 0x1010578: add x28, x28, #1
    cm_step hCW, htr, hreg, 57, (ev_cm_57 0x1010578#64 r55)
    let r57 := r55.writeReg64 .x28 (r55.readReg64 .x28 + 1#64)
    -- 0x101057c: str x9, [x19, #0x10]
    apply MtEnvsEntails.apply_entails (wpStop_str64_offset (Extra := Extra) (pc := 0x101057c#64) (word := 0xf9000a69#32)
      (rt := .x9) (rn := .x19) (off := 16#64) (ea := argAddr + 16#64)
      (old := av2) (rb := r57) (r := none)
      (by decide) (by decide) (fun h => by cases h)
      (by reg_proj [r57, r55, r54, r53, r52, r51, hx19, argAddr]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 58 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [ha2]; · mt_exact ha2
    mt_intro hreg hex ha2
    -- Freeze `argAddr` into persistent `workerArgPts argAddr w lo hi`
    have hv0_eq : r55.readReg64 .x28 = BitVec.ofNat 64 w := by reg_proj [r55, r54, r53, r52, r51, hx28]
    have hv1_eq : r55.readReg64 .x8 = BitVec.ofNat 64 lo := by reg_proj [r55, r54, r53, r52, r51, hx27, hx26, hlo_eq]
    have hv2_eq : r57.readReg64 .x9 = BitVec.ofNat 64 hi := by
      reg_proj [r57, r55, r54, r53, r52, r51, hx24, hx27, hx26, hwn_add, hhi_eq]
    have hfreeze_arg :
        iprop(ptsTo64 (Extra := Extra) argAddr (.own 1) (r55.readReg64 .x28) ∗
              ptsTo64 (argAddr + 8#64) (.own 1) (r55.readReg64 .x8) ∗
              ptsTo64 (argAddr + 16#64) (.own 1) (r57.readReg64 .x9)) ⊢
          |==> workerArgPts argAddr w lo hi := by
      rw [hv0_eq, hv1_eq, hv2_eq]; unfold workerArgPts
      exact (BI.sep_mono (ptsTo64_persist _ _ _)
        ((BI.sep_mono (ptsTo64_persist _ _ _) (ptsTo64_persist _ _ _)).trans Iris.bupd_sep)).trans
        Iris.bupd_sep
    mt_apply (wpStop_bupd_cut hfreeze_arg)
    mt_splitl [ha0, ha1, ha2]
    · mt_splitl [ha0]; · mt_exact ha0
      mt_splitl [ha1]; · mt_exact ha1
      mt_exact ha2
    mt_intro #harg0
    -- 0x1010580: bl mt_wg_add
    cm_step hCW, htr, hreg, 59, (ev_cm_59 r57)
    let rbAdd := r57.writeReg64 .x30 0x1010584#64
    apply MtEnvsEntails.apply_entails (rt.wg_add_one_spec (N := N_wg_push) (pc := mtWgAddPc) (wg := gWgPushAddr)
      (γ := γPush) (M := g.workers) (k := w) (Q := Qpush) (rb := rbAdd) (r := none)
      rfl CoPset.subseteq_top
      (by reg_proj [rbAdd, r57, r55, r54, r53, r52, r51, hx20])
      (by reg_proj [rbAdd, r57, r55, r54]; rfl) hw_lt)
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hadd]; · mt_exact hadd
    mt_intro %rbA %hcalA hreg hex hadd hwtok
    rw [show rbAdd.x30 = 0x1010584#64 by reg_proj [rbAdd]]
    -- 0x1010584..0x1010590: mov x0, x22; mov x1, x19; mov x2, x21; bl mt_spawn
    cm_step hCW, htr, hreg, 60, (ev_cm_60 0x1010584#64 rbA)
    let r60 := rbA.writeReg64 .x0 (rbA.readReg64 .x22)
    cm_step hCW, htr, hreg, 61, (ev_cm_61 0x1010588#64 r60)
    let r61 := r60.writeReg64 .x1 (r60.readReg64 .x19)
    cm_step hCW, htr, hreg, 62, (ev_cm_62 0x101058c#64 r61)
    let r62 := r61.writeReg64 .x2 (r61.readReg64 .x21)
    cm_step hCW, htr, hreg, 63, (ev_cm_63 r62)
    let rbSpw := r62.writeReg64 .x30 0x1010594#64
    have hspw_x0 : rbSpw.x0 = pushWorkerPc := by
      reg_proj [rbSpw, r62, r61, r60, hcalA.x22_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx22]
    have hspw_x1 : rbSpw.x1 = argAddr := by
      reg_proj [rbSpw, r62, r61, r60, hcalA.x19_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx19, argAddr]
    have hspw_x2 : rbSpw.x2 = stkTop := by
      reg_proj [rbSpw, r62, r61, r60, hcalA.x21_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx21, stkTop]
    let P_child : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords treiberPushPc treiberPushWords ∗
        codeWords pushWorkerPc pushWorkerWords ∗ rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
        rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗ workerArgPts argAddr w lo hi ∗
        rt.WgWorkerTok γPush w ∗ bigSepRange lo hi (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32)))
    let F_push : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords treiberPushPc treiberPushWords ∗
        codeWords pushWorkerPc pushWorkerWords ∗ codeWords cMainPc cMainWords ∗
        rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗
        workerArgPts argAddr w lo hi ∗ rt.WgAdder γPush (w + 1) ∗
        bigSepFin rem' (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val))) (.own 1) v0 ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val)) + 8#64) (.own 1) v1 ∗
          ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val)) + 16#64) (.own 1) v2)) ∗
        bigSepFin rem' (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
          ptsToBytes (gPushStacksAddr + BitVec.ofNat 64 (8192 * ((w + 1) + i.val))) (.own 1) sbs)) ∗
        bigSepFin rem' (fun i =>
          bigSepRange (chunkPt g.n g.workers ((w + 1) + i.val)) (chunkPt g.n g.workers ((w + 1) + i.val + 1))
            (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32))) ∗
        (∀ rb' : MachineRegs,
          ⌜rb'.sp = rb.sp ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
           rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26⌝ -∗
          multiThreaded -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          tpidrOwnAt tid dqTp tp -∗ ownMtFrag (atTid tid (fragSigAltStack sas)) -∗
          ownMtFrag (atTid tid (fragSigMask sm)) -∗ rt.WgAdder γPush g.workers -∗
          bigSepFin (rem' + 1) (fun i =>
            workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)))
              (w + i.val) (chunkPt g.n g.workers (w + i.val)) (chunkPt g.n g.workers (w + i.val + 1))) -∗
          wpStop Program.pureMem stop tid ⊤ 0x10105a4#64))
    have hParent : ∀ rbP : MachineRegs, PreservesCalleeRegs rbSpw rbP →
        iprop(multiThreaded ∗ regsOwnAt tid rbP ∗ exclMonAt tid none ∗ tpidrOwnAt tid dqTp tp ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗
              erasedTrace ∗ F_push) ⊢ wpStop Program.pureMem stop tid ⊤ rbSpw.x30 := by
      intro rbP hcalP
      rw [show rbSpw.x30 = 0x1010594#64 by reg_proj [rbSpw]]
      dsimp only [F_push]
      have hP19 : rbP.x19 = argAddr := by
        rw [hcalP.x19_eq]; reg_proj [rbSpw, r62, r61, r60, hcalA.x19_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx19, argAddr]
      have hP20 : rbP.x20 = gWgPushAddr := by
        rw [hcalP.x20_eq]; reg_proj [rbSpw, r62, r61, r60, hcalA.x20_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx20]
      have hP21 : rbP.x21 = stkTop := by
        rw [hcalP.x21_eq]; reg_proj [rbSpw, r62, r61, r60, hcalA.x21_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx21, stkTop]
      have hP22 : rbP.x22 = pushWorkerPc := by
        rw [hcalP.x22_eq]; reg_proj [rbSpw, r62, r61, r60, hcalA.x22_eq, rbAdd, r57, r55, r54, r53, r52, r51, hx22]
      have hP23 : rbP.x23 = rb.x23 := by
        rw [hcalP.2.2.2.2.1]; reg_proj [rbSpw, r62, r61, r60, hcalA.2.2.2.2.1, rbAdd, r57, r55, r54, r53, r52, r51]
      have hP24 : rbP.x24 = BitVec.ofNat 64 g.n := by
        rw [hcalP.2.2.2.2.2.1]; reg_proj [rbSpw, r62, r61, r60, hcalA.2.2.2.2.2.1, rbAdd, r57, r55, r54, r53, r52, r51, hx24]
      have hP25 : rbP.x25 = rb.x25 := by
        rw [hcalP.2.2.2.2.2.2.1]; reg_proj [rbSpw, r62, r61, r60, hcalA.2.2.2.2.2.2.1, rbAdd, r57, r55, r54, r53, r52, r51]
      have hP26 : rbP.x26 = BitVec.ofNat 64 g.workers := by
        rw [hcalP.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, r62, r61, r60, hcalA.2.2.2.2.2.2.2.1, rbAdd, r57, r55, r54, r53, r52, r51, hx26]
      have hP27 : rbP.x27 = BitVec.ofNat 64 ((w + 1) * g.n) := by
        rw [hcalP.2.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, r62, r61, r60, hcalA.2.2.2.2.2.2.2.2.1, rbAdd, r57, r55, r54, r53, r52, r51, hx24, hx27, hwn_add]
      have hP28 : rbP.x28 = BitVec.ofNat 64 (w + 1) := by
        rw [hcalP.2.2.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, r62, r61, r60, hcalA.2.2.2.2.2.2.2.2.2.1, rbAdd, r57, r55, r54, r53, r52, r51, hx28, BitVec.ofNat_add]
      have hPsp : rbP.sp = rb.sp := by
        rw [hcalP.sp_eq]; reg_proj [rbSpw, r62, r61, r60, hcalA.sp_eq, rbAdd, r57, r55, r54, r53, r52, r51]
      mt_start as ⟨#hMt', ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm, ⟨#htr, ⟨#hrt, ⟨#hPushC, ⟨#hWkrC, ⟨#hCW, ⟨#hatom, ⟨#hwg, ⟨#harg0, ⟨hadd, ⟨hargs', ⟨hstks', ⟨hnodes', hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      -- 0x1010594: cmp x26, x28
      obtain ⟨ps, hps, hevCmp⟩ := ev_cmp_x26_x28 0x1010594#64 rbP g.workers (w + 1) hP26 hP28 (by omega) (by omega)
      cm_step hCW, htr, hreg, 64, hevCmp
      let r64 := rbP.setPState ps
      -- 0x1010598..0x101059c: add x19, x19, #0x18; add x21, x21, #0x2000
      cm_step hCW, htr, hreg, 65, (ev_cm_65 0x1010598#64 r64)
      let r65 := r64.writeReg64 .x19 (r64.readReg64 .x19 + 24#64)
      cm_step hCW, htr, hreg, 66, (ev_cm_66 0x101059c#64 r65)
      let rbEnd := r65.writeReg64 .x21 (r65.readReg64 .x21 + 8192#64)
      cases rem' with
      | zero =>
        have hbne_f : evalPureWord? 0x10105a0#64 0x54fffe01#32 rbEnd = some (0x10105a4#64, rbEnd) := by
          rw [ev_cm_67 0x10105a0#64 rbEnd]
          have hz : rbEnd.pstate.z = true := by rw [show rbEnd.pstate = ps by reg_proj [rbEnd, r65, r64], hps]; exact decide_eq_true (by omega)
          rw [hz]; rfl
        cm_step hCW, htr, hreg, 67, hbne_f
        have hmeta : rbEnd.sp = rb.sp ∧ rbEnd.x23 = rb.x23 ∧ rbEnd.x24 = rb.x24 ∧
            rbEnd.x25 = rb.x25 ∧ rbEnd.x26 = rb.x26 :=
          ⟨by reg_proj [rbEnd, r65, r64, hPsp], by reg_proj [rbEnd, r65, r64, hP23],
           by reg_proj [rbEnd, r65, r64, hP24, hx24], by reg_proj [rbEnd, r65, r64, hP25],
           by reg_proj [rbEnd, r65, r64, hP26, hx26]⟩
        mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta))
        mt_splitl []; · exact MtEnvsEntails.emp_intro
        mt_intro hMP
        have harg1 : workerArgPts (Extra := Extra) argAddr w lo hi ⊢
            bigSepFin 1 (fun i => workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)))
              (w + i.val) (chunkPt g.n g.workers (w + i.val)) (chunkPt g.n g.workers (w + i.val + 1))) := by
          rw [bigSepFin_succ, bigSepFin_zero]; simp only [Fin.val_zero, Nat.add_zero, argAddr, lo, hi]; exact BI.sep_emp.mpr
        mt_apply (entails_cut harg1); mt_splitl []; · mt_exact harg0
        mt_intro hArgs1
        have hw1eq : w + 1 = g.workers := by omega
        mt_apply (entails_cut (show rt.WgAdder γPush (w + 1) ⊢ rt.WgAdder γPush g.workers by rw [hw1eq]))
        mt_splitl [hadd]; · mt_exact hadd
        mt_intro haddW
        mt_specialize hK with %rbEnd hMP hMt' hreg hex htp hsas hsm haddW hArgs1
        mt_exact hK
      | succ rem'' =>
        have hbne_t : evalPureWord? 0x10105a0#64 0x54fffe01#32 rbEnd = some (0x1010560#64, rbEnd) := by
          rw [ev_cm_67 0x10105a0#64 rbEnd]
          have hz : rbEnd.pstate.z = false := by rw [show rbEnd.pstate = ps by reg_proj [rbEnd, r65, r64], hps]; exact decide_eq_false (by omega)
          rw [hz]; rfl
        cm_step hCW, htr, hreg, 67, hbne_t
        have hE19 : rbEnd.x19 = gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) := by
          reg_proj [rbEnd, r65, r64, hP19]; exact bv64_stride_add gArgsAddr 24 w
        have hE21 : rbEnd.x21 = gPushStacksAddr + BitVec.ofNat 64 (8192 * ((w + 1) + 1)) := by
          reg_proj [rbEnd, r65, r64, hP21]; exact bv64_stride_add gPushStacksAddr 8192 (w + 1)
        apply MtEnvsEntails.apply_entails (ih (w + 1) rbEnd none (by omega) (by omega) hE19
          (by reg_proj [rbEnd, r65, r64, hP20]) hE21 (by reg_proj [rbEnd, r65, r64, hP22])
          (by reg_proj [rbEnd, r65, r64, hP24]) (by reg_proj [rbEnd, r65, r64, hP26])
          (by reg_proj [rbEnd, r65, r64, hP27]) (by reg_proj [rbEnd, r65, r64, hP28]))
        mt_splitl []; · mt_exact hrt
        mt_splitl []; · mt_exact hPushC
        mt_splitl []; · mt_exact hWkrC
        mt_splitl []; · mt_exact hCW
        mt_splitl []; · mt_exact hatom
        mt_splitl []; · mt_exact hwg
        mt_splitl []; · mt_exact htr
        mt_splitl []; · apply MtEnvsEntails.apply_entails BI.or_intro_r; mt_exact hMt'
        mt_splitl [hreg]; · mt_exact hreg
        mt_splitl [hex]; · mt_exact hex
        mt_splitl [htp]; · mt_exact htp
        mt_splitl [hsas]; · mt_exact hsas
        mt_splitl [hsm]; · mt_exact hsm
        mt_splitl [hadd]; · mt_exact hadd
        mt_splitl [hargs']; · mt_exact hargs'
        mt_splitl [hstks']; · mt_exact hstks'
        mt_splitl [hnodes']; · mt_exact hnodes'
        mt_intro %rbF %hmetaF #hMtF hreg hex htp hsas hsm hadd hArgsTail
        obtain ⟨hFsp, hF23, hF24, hF25, hF26⟩ := hmetaF
        have hmeta_all : rbF.sp = rb.sp ∧ rbF.x23 = rb.x23 ∧ rbF.x24 = rb.x24 ∧
            rbF.x25 = rb.x25 ∧ rbF.x26 = rb.x26 :=
          ⟨by rw [hFsp]; reg_proj [rbEnd, r65, r64, hPsp],
           by rw [hF23]; reg_proj [rbEnd, r65, r64, hP23],
           by rw [hF24]; reg_proj [rbEnd, r65, r64, hP24, hx24],
           by rw [hF25]; reg_proj [rbEnd, r65, r64, hP25],
           by rw [hF26]; reg_proj [rbEnd, r65, r64, hP26, hx26]⟩
        mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta_all))
        mt_splitl []; · exact MtEnvsEntails.emp_intro
        mt_intro hMP
        have hArgsAll : iprop(workerArgPts (Extra := Extra) argAddr w lo hi ∗
            bigSepFin (rem'' + 1) (fun i =>
              workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * ((w + 1) + i.val)))
                ((w + 1) + i.val) (chunkPt g.n g.workers ((w + 1) + i.val))
                (chunkPt g.n g.workers ((w + 1) + i.val + 1)))) ⊢
            bigSepFin (rem'' + 2) (fun i =>
              workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * (w + i.val)))
                (w + i.val) (chunkPt g.n g.workers (w + i.val))
                (chunkPt g.n g.workers (w + i.val + 1))) := by
          conv => rhs; rw [bigSepFin_succ]
          refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
            have h : (w + 1) + i.val = w + i.succ.val := by simp; omega
            rw [h]; exact .rfl)).mp
          simp only [Fin.val_zero, Nat.add_zero, argAddr, lo, hi]; exact .rfl
        mt_apply (entails_cut hArgsAll); mt_splitl [hArgsTail]; · mt_splitl []; · mt_exact harg0
                                                                  mt_exact hArgsTail
        mt_intro hArgsComb
        mt_specialize hK with %rbF hMP hMtF hreg hex htp hsas hsm hadd hArgsComb
        mt_exact hK
    have hChild : ∀ (childTid : Tid) (childRb : MachineRegs) (stkBs' : List (BitVec 8)),
        2 ≤ childTid → childRb.x0 = argAddr → childRb.sp = stkTop →
        childRb.x30 = casTreiberAddrs.spawnAddr + 60#64 → stkBs'.length = 8192 →
        iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                  wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
              P_child ∗ multiThreaded ∗ ptsToBytes (stkTop - BitVec.ofNat 64 8192) (.own 1) stkBs' ∗
              regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
              erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ pushWorkerPc := by
      intro childTid childRb stkBs' _ hcx0 hcsp _ hclen
      dsimp only [P_child]
      mt_start as ⟨#hRet, ⟨⟨#hrt, ⟨#hPushC, ⟨#hWkrC, ⟨#hatom, ⟨#hwg, ⟨#harg0, ⟨hwtok, hnodes0⟩⟩⟩⟩⟩⟩⟩, ⟨#hMtC, ⟨hstk, ⟨hreg, ⟨hex, ⟨_, ⟨_, ⟨_, #htr⟩⟩⟩⟩⟩⟩⟩⟩⟩
      apply MtEnvsEntails.apply_entails (push_worker_spec rt (N_head := N_head) (N_wg_push := N_wg_push)
        (g := g) (γPush := γPush) (Qpush := Qpush) (w := ⟨w, hw_lt⟩) (lo := lo) (hi := hi)
        (argAddr := argAddr) (stackTop := stkTop) (stackBytes := stkBs') (childRb := childRb)
        hgNodes rfl (chunkPt_mono g.n g.workers w) (chunkPt_le g.n g.workers (w + 1) hW_pos (by omega))
        (by omega) hstk_align hcx0 hcsp hclen)
      rw [hgNodes]
      mt_splitl []; · mt_exact hrt
      mt_splitl []; · mt_exact hPushC
      mt_splitl []; · mt_exact hWkrC
      mt_splitl []; · mt_exact hatom
      mt_splitl []; · mt_exact hwg
      mt_splitl []; · mt_exact harg0
      mt_splitl []; · mt_exact htr
      mt_splitl []; · mt_modintro; mt_exact hRet
      mt_splitl [hstk]; · mt_exact hstk
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hwtok]; · mt_exact hwtok
      mt_exact hnodes0
    apply MtEnvsEntails.apply_entails (rt.spawn_spec_ret (fn := pushWorkerPc) (arg := argAddr) (stackTop := stkTop)
      (stackSize := 8192) (stackBytes := stkBs) (rb := rbSpw) (r := none)
      (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
      (P_child := P_child) (F := F_push)
      hstk_align (by omega) (by omega) hstkLen hspw_x0 hspw_x1 hspw_x2 hstk_ne16 hParent hChild)
    dsimp only [P_child, F_push]
    mt_splitl []; · mt_exact hrt
    mt_splitl [hMt]; · mt_exact hMt
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [htp]; · mt_exact htp
    mt_splitl [hsas]; · mt_exact hsas
    mt_splitl [hsm]; · mt_exact hsm
    mt_splitl []; · mt_exact htr
    mt_splitl [hstk0]; · mt_exact hstk0
    mt_splitl [hwtok, hnodes0]
    · mt_splitl []; · mt_exact hrt
      mt_splitl []; · mt_exact hPushC
      mt_splitl []; · mt_exact hWkrC
      mt_splitl []; · mt_exact hatom
      mt_splitl []; · mt_exact hwg
      mt_splitl []; · mt_exact harg0
      mt_splitl [hwtok]; · mt_exact hwtok
      mt_exact hnodes0
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPushC
    mt_splitl []; · mt_exact hWkrC
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact harg0
    mt_splitl [hadd]; · mt_exact hadd
    mt_splitl [hargs']; · mt_exact hargs'
    mt_splitl [hstks']; · mt_exact hstks'
    mt_splitl [hnodes']; · mt_exact hnodes'
    mt_exact hK

/-! ## 3. Pop Worker Spawn Loop (`0x10105d4..0x10105fc` -> `0x1010600`) -/

private theorem c_main_pop_spawn_loop_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {g : CasGhost} {vals : List (BitVec 64)} {γPop : rt.WgHandle}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hgNodes : g.gNodes = gNodesAddr)
    (hn_pos : 0 < g.n) (hn_le : g.n ≤ 8192) (hW_le : g.workers ≤ 4) :
    ∀ (rem w : Nat) (rb : MachineRegs) (r : ExclRes)
      (hrem1 : 1 ≤ rem) (hwrem : w + rem = g.workers),
      rb.x19 = gArgsAddr + BitVec.ofNat 64 (24 * w) →
      rb.x20 = gPopStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) →
      rb.x21 = gWgPopAddr →
      rb.x22 = popWorkerPc →
      rb.x27 = BitVec.ofNat 64 rem →
      iprop(rt.RuntimeCode ∗
            codeWords treiberPopPc treiberPopWords ∗
            codeWords popWorkerPc popWorkerWords ∗
            codeWords cMainPc cMainWords ∗
            rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
            inv N_handoff.mask (handoffInv g) ∗
            nodesValFrozen gNodesAddr g.n vals ∗
            rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗
            bigSepFin g.workers (fun i =>
              workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * i.val))
                i.val (chunkPt g.n g.workers i.val) (chunkPt g.n g.workers (i.val + 1))) ∗
            erasedTrace ∗ multiThreaded ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            tpidrOwnAt tid dqTp tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            rt.WgAdder γPop w ∗
            bigSepFin rem (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
              ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * (w + i.val))) (.own 1) sbs)) ∗
            bigSepFin rem (fun i => ghostHalf (g.γWcnt ⟨w + i.val, by omega⟩) 0) ∗
            bigSepFin rem (fun i => iprop(∃ v : BitVec 64,
              ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * (w + i.val))) (.own 1) v)) ∗
            bigSepFin rem (fun i => iprop(∃ v : BitVec 64,
              ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * (w + i.val))) (.own 1) v)) ∗
            bigSepFin rem (fun i => iprop(∃ v : BitVec 64,
              ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * (w + i.val))) (.own 1) v)) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.sp = rb.sp ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
               rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              rt.WgAdder γPop g.workers -∗
              wpStop Program.pureMem stop tid ⊤ 0x1010600#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x10105d4#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  haveI := rt.persistent_WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals)
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro w rb r _ hwrem hx19 hx20 hx21 hx22 hx27
    have hw_lt : w < g.workers := by omega
    let wFin : Fin g.workers := ⟨w, hw_lt⟩
    let argAddr : BitVec 64 := gArgsAddr + BitVec.ofNat 64 (24 * w)
    let stkTop : BitVec 64 := gPopStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))
    have hstk_align : stkTop.toNat % 16 = 0 := by
      simp only [stkTop, BitVec.toNat_add, gPopStacksAddr, BitVec.toNat_ofNat]; omega
    have hstk_ne16 : stkTop ≠ 16#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [stkTop, BitVec.toNat_add, gPopStacksAddr, BitVec.toNat_ofNat] at this; omega
    have hstk_sub : stkTop - 8192#64 = gPopStacksAddr + BitVec.ofNat 64 (8192 * w) :=
      bv64_stride_sub gPopStacksAddr 8192 w
    mt_start as ⟨#hrt, ⟨#hPopC, ⟨#hWkrC, ⟨#hCW, ⟨#hatom, ⟨#hho, ⟨#hvals, ⟨#hwg, ⟨#hargsAll, ⟨#htr, ⟨#hMt, ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm, ⟨hadd, ⟨hstks, ⟨hwcnts, ⟨hcnts, ⟨hsums, ⟨hxors, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (bigSepFin_project_pers
      (fun i : Fin g.workers => workerArgPts (Extra := Extra) (gArgsAddr + BitVec.ofNat 64 (24 * i.val))
        i.val (chunkPt g.n g.workers i.val) (chunkPt g.n g.workers (i.val + 1))) wFin))
    mt_splitl []; · mt_exact hargsAll
    mt_intro #harg0
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 1) (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
        ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * (w + i.val))) (.own 1) sbs)) ⊢
      iprop((∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗ ptsToBytes (stkTop - 8192#64) (.own 1) sbs) ∗
        bigSepFin rem' (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
          ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * ((w + 1) + i.val))) (.own 1) sbs))) by
      conv => lhs; rw [bigSepFin_succ]
      refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
        have h : w + i.succ.val = (w + 1) + i.val := by simp; omega
        rw [h]; exact .rfl)).mp
      simp only [Fin.val_zero, Nat.add_zero, hstk_sub]; exact .rfl))
    mt_splitl [hstks]; · mt_exact hstks
    mt_intro ⟨⟨%stkBs, ⟨%hstkLen, hstk0⟩⟩, hstks'⟩
    mt_apply (entails_cut (show bigSepFin (Extra := Extra) (rem' + 1) (fun i => ghostHalf (g.γWcnt ⟨w + i.val, by omega⟩) 0) ⊢
      iprop(ghostHalf (g.γWcnt wFin) 0 ∗
        bigSepFin rem' (fun i => ghostHalf (g.γWcnt ⟨(w + 1) + i.val, by omega⟩) 0)) by
      conv => lhs; rw [bigSepFin_succ]
      refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
        have h : (⟨w + i.succ.val, by omega⟩ : Fin g.workers) = ⟨(w + 1) + i.val, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [h]; exact .rfl)).mp
      have h0 : (⟨w + (0 : Fin (rem' + 1)).val, by omega⟩ : Fin g.workers) = wFin := by
        apply Fin.ext; simp [wFin]
      rw [h0]))
    mt_splitl [hwcnts]; · mt_exact hwcnts
    mt_intro ⟨hw0, hwcnts'⟩
    have peelU64 : ∀ (base : BitVec 64),
        bigSepFin (Extra := Extra) (rem' + 1) (fun i => iprop(∃ v : BitVec 64,
          ptsTo64 (base + BitVec.ofNat 64 (8 * (w + i.val))) (.own 1) v)) ⊢
        iprop((∃ v : BitVec 64, ptsTo64 (base + BitVec.ofNat 64 (8 * wFin.val)) (.own 1) v) ∗
          bigSepFin rem' (fun i => iprop(∃ v : BitVec 64,
            ptsTo64 (base + BitVec.ofNat 64 (8 * ((w + 1) + i.val))) (.own 1) v))) := fun base => by
      conv => lhs; rw [bigSepFin_succ]
      refine BI.sep_mono ?_ (bigSepFin_congr (fun i => by
        have h : w + i.succ.val = (w + 1) + i.val := by simp; omega
        rw [h]; exact .rfl)).mp
      simp only [Fin.val_zero, Nat.add_zero, wFin]; exact .rfl
    mt_apply (entails_cut (peelU64 gPopCntAddr)); mt_splitl [hcnts]; · mt_exact hcnts
    mt_intro ⟨⟨%oldCnt, hcnt0⟩, hcnts'⟩
    mt_apply (entails_cut (peelU64 gPopSumAddr)); mt_splitl [hsums]; · mt_exact hsums
    mt_intro ⟨⟨%oldSum, hsum0⟩, hsums'⟩
    mt_apply (entails_cut (peelU64 gPopXorAddr)); mt_splitl [hxors]; · mt_exact hxors
    mt_intro ⟨⟨%oldXor, hxor0⟩, hxors'⟩
    -- 0x10105d4..0x10105dc: mov x0, x21; mov w1, #1; bl mt_wg_add
    cm_step hCW, htr, hreg, 80, (ev_cm_80 0x10105d4#64 rb)
    let r80 := rb.writeReg64 .x0 (rb.readReg64 .x21)
    cm_step hCW, htr, hreg, 81, (ev_cm_54 0x10105d8#64 r80)
    let r81 := r80.writeReg64 .x1 1#64
    cm_step hCW, htr, hreg, 82, (ev_cm_82 r81)
    let rbAdd := r81.writeReg64 .x30 0x10105e0#64
    apply MtEnvsEntails.apply_entails (rt.wg_add_one_spec (N := N_wg_pop) (pc := mtWgAddPc) (wg := gWgPopAddr)
      (γ := γPop) (M := g.workers) (k := w) (Q := PopWorkerPost g vals) (rb := rbAdd) (r := r)
      rfl CoPset.subseteq_top (by reg_proj [rbAdd, r81, r80, hx21]) (by reg_proj [rbAdd, r81]; rfl) hw_lt)
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hadd]; · mt_exact hadd
    mt_intro %rbA %hcalA hreg hex hadd hwtok
    rw [show rbAdd.x30 = 0x10105e0#64 by reg_proj [rbAdd]]
    -- 0x10105e0..0x10105ec: mov x0, x22; mov x1, x19; mov x2, x20; bl mt_spawn
    cm_step hCW, htr, hreg, 83, (ev_cm_60 0x10105e0#64 rbA)
    let r83 := rbA.writeReg64 .x0 (rbA.readReg64 .x22)
    cm_step hCW, htr, hreg, 84, (ev_cm_61 0x10105e4#64 r83)
    let r84 := r83.writeReg64 .x1 (r83.readReg64 .x19)
    cm_step hCW, htr, hreg, 85, (ev_cm_85 0x10105e8#64 r84)
    let r85 := r84.writeReg64 .x2 (r84.readReg64 .x20)
    cm_step hCW, htr, hreg, 86, (ev_cm_86 r85)
    let rbSpw := r85.writeReg64 .x30 0x10105f0#64
    have hspw_x0 : rbSpw.x0 = popWorkerPc := by reg_proj [rbSpw, r85, r84, r83, hcalA.x22_eq, rbAdd, r81, r80, hx22]
    have hspw_x1 : rbSpw.x1 = argAddr := by reg_proj [rbSpw, r85, r84, r83, hcalA.x19_eq, rbAdd, r81, r80, hx19, argAddr]
    have hspw_x2 : rbSpw.x2 = stkTop := by reg_proj [rbSpw, r85, r84, r83, hcalA.x20_eq, rbAdd, r81, r80, hx20, stkTop]
    let P_child : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords treiberPopPc treiberPopWords ∗
        codeWords popWorkerPc popWorkerWords ∗ rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
        inv N_handoff.mask (handoffInv g) ∗ nodesValFrozen gNodesAddr g.n vals ∗
        rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗
        workerArgPts argAddr wFin.val (chunkPt g.n g.workers wFin.val) (chunkPt g.n g.workers (wFin.val + 1)) ∗
        rt.WgWorkerTok γPop wFin.val ∗ ghostHalf (g.γWcnt wFin) 0 ∗
        ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * wFin.val)) (.own 1) oldCnt ∗
        ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * wFin.val)) (.own 1) oldSum ∗
        ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * wFin.val)) (.own 1) oldXor)
    let F_pop : MtIPropFor Extra :=
      iprop(rt.RuntimeCode ∗ codeWords treiberPopPc treiberPopWords ∗
        codeWords popWorkerPc popWorkerWords ∗ codeWords cMainPc cMainWords ∗
        rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ inv N_handoff.mask (handoffInv g) ∗
        nodesValFrozen gNodesAddr g.n vals ∗
        rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗
        bigSepFin g.workers (fun i =>
          workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * i.val))
            i.val (chunkPt g.n g.workers i.val) (chunkPt g.n g.workers (i.val + 1))) ∗
        rt.WgAdder γPop (w + 1) ∗
        bigSepFin rem' (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
          ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * ((w + 1) + i.val))) (.own 1) sbs)) ∗
        bigSepFin rem' (fun i => ghostHalf (g.γWcnt ⟨(w + 1) + i.val, by omega⟩) 0) ∗
        bigSepFin rem' (fun i => iprop(∃ v : BitVec 64,
          ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * ((w + 1) + i.val))) (.own 1) v)) ∗
        bigSepFin rem' (fun i => iprop(∃ v : BitVec 64,
          ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * ((w + 1) + i.val))) (.own 1) v)) ∗
        bigSepFin rem' (fun i => iprop(∃ v : BitVec 64,
          ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * ((w + 1) + i.val))) (.own 1) v)) ∗
        (∀ rb' : MachineRegs,
          ⌜rb'.sp = rb.sp ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
           rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          rt.WgAdder γPop g.workers -∗
          wpStop Program.pureMem stop tid ⊤ 0x1010600#64))
    have hParent : ∀ rbP : MachineRegs, PreservesCalleeRegs rbSpw rbP →
        iprop(multiThreaded ∗ regsOwnAt tid rbP ∗ exclMonAt tid none ∗ tpidrOwnAt tid dqTp tp ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗
              erasedTrace ∗ F_pop) ⊢ wpStop Program.pureMem stop tid ⊤ rbSpw.x30 := by
      intro rbP hcalP
      rw [show rbSpw.x30 = 0x10105f0#64 by reg_proj [rbSpw]]
      dsimp only [F_pop]
      have hP19 : rbP.x19 = argAddr := by rw [hcalP.x19_eq]; reg_proj [rbSpw, r85, r84, r83, hcalA.x19_eq, rbAdd, r81, r80, hx19, argAddr]
      have hP20 : rbP.x20 = stkTop := by rw [hcalP.x20_eq]; reg_proj [rbSpw, r85, r84, r83, hcalA.x20_eq, rbAdd, r81, r80, hx20, stkTop]
      have hP21 : rbP.x21 = gWgPopAddr := by rw [hcalP.x21_eq]; reg_proj [rbSpw, r85, r84, r83, hcalA.x21_eq, rbAdd, r81, r80, hx21]
      have hP22 : rbP.x22 = popWorkerPc := by rw [hcalP.x22_eq]; reg_proj [rbSpw, r85, r84, r83, hcalA.x22_eq, rbAdd, r81, r80, hx22]
      have hP23 : rbP.x23 = rb.x23 := by rw [hcalP.2.2.2.2.1]; reg_proj [rbSpw, r85, r84, r83, hcalA.2.2.2.2.1, rbAdd, r81, r80]
      have hP24 : rbP.x24 = rb.x24 := by rw [hcalP.2.2.2.2.2.1]; reg_proj [rbSpw, r85, r84, r83, hcalA.2.2.2.2.2.1, rbAdd, r81, r80]
      have hP25 : rbP.x25 = rb.x25 := by rw [hcalP.2.2.2.2.2.2.1]; reg_proj [rbSpw, r85, r84, r83, hcalA.2.2.2.2.2.2.1, rbAdd, r81, r80]
      have hP26 : rbP.x26 = rb.x26 := by rw [hcalP.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, r85, r84, r83, hcalA.2.2.2.2.2.2.2.1, rbAdd, r81, r80]
      have hP27 : rbP.x27 = BitVec.ofNat 64 (rem' + 1) := by
        rw [hcalP.2.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, r85, r84, r83, hcalA.2.2.2.2.2.2.2.2.1, rbAdd, r81, r80, hx27]
      have hPsp : rbP.sp = rb.sp := by rw [hcalP.sp_eq]; reg_proj [rbSpw, r85, r84, r83, hcalA.sp_eq, rbAdd, r81, r80]
      mt_start as ⟨#hMt', ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm, ⟨#htr, ⟨#hrt, ⟨#hPopC, ⟨#hWkrC, ⟨#hCW, ⟨#hatom, ⟨#hho, ⟨#hvals, ⟨#hwg, ⟨#hargsAll, ⟨hadd, ⟨hstks', ⟨hwcnts', ⟨hcnts', ⟨hsums', ⟨hxors', hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      -- 0x10105f0: subs x27, x27, #1
      obtain ⟨ps, hps, hevSub⟩ := ev_subs_x27_1 0x10105f0#64 rbP rem' hP27 (by omega)
      cm_step hCW, htr, hreg, 87, hevSub
      let r87 := (rbP.writeReg64 .x27 (BitVec.ofNat 64 rem')).setPState ps
      -- 0x10105f4..0x10105f8: add x19, x19, #0x18; add x20, x20, #0x2000
      cm_step hCW, htr, hreg, 88, (ev_cm_65 0x10105f4#64 r87)
      let r88 := r87.writeReg64 .x19 (r87.readReg64 .x19 + 24#64)
      cm_step hCW, htr, hreg, 89, (ev_cm_89 0x10105f8#64 r88)
      let rbEnd := r88.writeReg64 .x20 (r88.readReg64 .x20 + 8192#64)
      cases rem' with
      | zero =>
        have hbne_f : evalPureWord? 0x10105fc#64 0x54fffec1#32 rbEnd = some (0x1010600#64, rbEnd) := by
          rw [ev_cm_90 0x10105fc#64 rbEnd]
          have hz : rbEnd.pstate.z = true := by rw [show rbEnd.pstate = ps by reg_proj [rbEnd, r88, r87], hps]; rfl
          rw [hz]; rfl
        cm_step hCW, htr, hreg, 90, hbne_f
        have hmeta : rbEnd.sp = rb.sp ∧ rbEnd.x23 = rb.x23 ∧ rbEnd.x24 = rb.x24 ∧
            rbEnd.x25 = rb.x25 ∧ rbEnd.x26 = rb.x26 :=
          ⟨by reg_proj [rbEnd, r88, r87, hPsp], by reg_proj [rbEnd, r88, r87, hP23],
           by reg_proj [rbEnd, r88, r87, hP24], by reg_proj [rbEnd, r88, r87, hP25],
           by reg_proj [rbEnd, r88, r87, hP26]⟩
        mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta))
        mt_splitl []; · exact MtEnvsEntails.emp_intro
        mt_intro hMP
        have hw1eq : w + 1 = g.workers := by omega
        mt_apply (entails_cut (show rt.WgAdder γPop (w + 1) ⊢ rt.WgAdder γPop g.workers by rw [hw1eq]))
        mt_splitl [hadd]; · mt_exact hadd
        mt_intro haddW
        mt_specialize hK with %rbEnd hMP hreg hex haddW
        mt_exact hK
      | succ rem'' =>
        have hbne_t : evalPureWord? 0x10105fc#64 0x54fffec1#32 rbEnd = some (0x10105d4#64, rbEnd) := by
          rw [ev_cm_90 0x10105fc#64 rbEnd]
          have hz : rbEnd.pstate.z = false := by rw [show rbEnd.pstate = ps by reg_proj [rbEnd, r88, r87], hps]; rfl
          rw [hz]; rfl
        cm_step hCW, htr, hreg, 90, hbne_t
        have hE19 : rbEnd.x19 = gArgsAddr + BitVec.ofNat 64 (24 * (w + 1)) := by
          reg_proj [rbEnd, r88, r87, hP19]; exact bv64_stride_add gArgsAddr 24 w
        have hE20 : rbEnd.x20 = gPopStacksAddr + BitVec.ofNat 64 (8192 * ((w + 1) + 1)) := by
          reg_proj [rbEnd, r88, r87, hP20]; exact bv64_stride_add gPopStacksAddr 8192 (w + 1)
        apply MtEnvsEntails.apply_entails (ih (w + 1) rbEnd none (by omega) (by omega) hE19 hE20
          (by reg_proj [rbEnd, r88, r87, hP21]) (by reg_proj [rbEnd, r88, r87, hP22])
          (by reg_proj [rbEnd, r88, r87]))
        mt_splitl []; · mt_exact hrt
        mt_splitl []; · mt_exact hPopC
        mt_splitl []; · mt_exact hWkrC
        mt_splitl []; · mt_exact hCW
        mt_splitl []; · mt_exact hatom
        mt_splitl []; · mt_exact hho
        mt_splitl []; · mt_exact hvals
        mt_splitl []; · mt_exact hwg
        mt_splitl []; · mt_exact hargsAll
        mt_splitl []; · mt_exact htr
        mt_splitl []; · mt_exact hMt'
        mt_splitl [hreg]; · mt_exact hreg
        mt_splitl [hex]; · mt_exact hex
        mt_splitl [htp]; · mt_exact htp
        mt_splitl [hsas]; · mt_exact hsas
        mt_splitl [hsm]; · mt_exact hsm
        mt_splitl [hadd]; · mt_exact hadd
        mt_splitl [hstks']; · mt_exact hstks'
        mt_splitl [hwcnts']; · mt_exact hwcnts'
        mt_splitl [hcnts']; · mt_exact hcnts'
        mt_splitl [hsums']; · mt_exact hsums'
        mt_splitl [hxors']; · mt_exact hxors'
        mt_intro %rbF %hmetaF hreg hex hadd
        obtain ⟨hFsp, hF23, hF24, hF25, hF26⟩ := hmetaF
        have hmeta_all : rbF.sp = rb.sp ∧ rbF.x23 = rb.x23 ∧ rbF.x24 = rb.x24 ∧
            rbF.x25 = rb.x25 ∧ rbF.x26 = rb.x26 :=
          ⟨by rw [hFsp]; reg_proj [rbEnd, r88, r87, hPsp],
           by rw [hF23]; reg_proj [rbEnd, r88, r87, hP23],
           by rw [hF24]; reg_proj [rbEnd, r88, r87, hP24],
           by rw [hF25]; reg_proj [rbEnd, r88, r87, hP25],
           by rw [hF26]; reg_proj [rbEnd, r88, r87, hP26]⟩
        mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hmeta_all))
        mt_splitl []; · exact MtEnvsEntails.emp_intro
        mt_intro hMP
        mt_specialize hK with %rbF hMP hreg hex hadd
        mt_exact hK
    have hChild : ∀ (childTid : Tid) (childRb : MachineRegs) (stkBs' : List (BitVec 8)),
        2 ≤ childTid → childRb.x0 = argAddr → childRb.sp = stkTop →
        childRb.x30 = casTreiberAddrs.spawnAddr + 60#64 → stkBs'.length = 8192 →
        iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                  wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
              P_child ∗ multiThreaded ∗ ptsToBytes (stkTop - BitVec.ofNat 64 8192) (.own 1) stkBs' ∗
              regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
              erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ popWorkerPc := by
      intro childTid childRb stkBs' _ hcx0 hcsp _ hclen
      dsimp only [P_child]
      mt_start as ⟨#hRet, ⟨⟨#hrt, ⟨#hPopC, ⟨#hWkrC, ⟨#hatom, ⟨#hho, ⟨#hvals, ⟨#hwg, ⟨#harg0, ⟨hwtok, ⟨hw0, ⟨hcnt0, ⟨hsum0, hxor0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨#hMtC, ⟨hstk, ⟨hreg, ⟨hex, ⟨_, ⟨_, ⟨_, #htr⟩⟩⟩⟩⟩⟩⟩⟩⟩
      apply MtEnvsEntails.apply_entails (pop_worker_spec rt (N_head := N_head) (N_handoff := N_handoff) (N_wg_pop := N_wg_pop)
        (g := g) (vals := vals) (γPop := γPop) (w := wFin)
        (lo := chunkPt g.n g.workers wFin.val) (hi := chunkPt g.n g.workers (wFin.val + 1))
        (argAddr := argAddr) (stackTop := stkTop) (oldCnt := oldCnt) (oldSum := oldSum) (oldXor := oldXor)
        (stackBytes := stkBs') (childRb := childRb)
        n_handoff_sub_diff_head hgNodes hn_pos (by omega) hW_le hstk_align hcx0 hcsp hclen)
      rw [hgNodes]
      mt_splitl []; · mt_exact hrt
      mt_splitl []; · mt_exact hPopC
      mt_splitl []; · mt_exact hWkrC
      mt_splitl []; · mt_exact hatom
      mt_splitl []; · mt_exact hho
      mt_splitl []; · mt_exact hvals
      mt_splitl []; · mt_exact hwg
      mt_splitl []; · mt_exact harg0
      mt_splitl []; · mt_exact htr
      mt_splitl []; · mt_modintro; mt_exact hRet
      mt_splitl [hstk]; · mt_exact hstk
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hwtok]; · mt_exact hwtok
      mt_splitl [hw0]; · mt_exact hw0
      mt_splitl [hcnt0]; · mt_exact hcnt0
      mt_splitl [hsum0]; · mt_exact hsum0
      mt_exact hxor0
    apply MtEnvsEntails.apply_entails (rt.spawn_spec_ret (fn := popWorkerPc) (arg := argAddr) (stackTop := stkTop)
      (stackSize := 8192) (stackBytes := stkBs) (rb := rbSpw) (r := none)
      (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
      (P_child := P_child) (F := F_pop)
      hstk_align (by omega) (by omega) hstkLen hspw_x0 hspw_x1 hspw_x2 hstk_ne16 hParent hChild)
    dsimp only [P_child, F_pop]
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · apply MtEnvsEntails.apply_entails BI.or_intro_r; mt_exact hMt
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [htp]; · mt_exact htp
    mt_splitl [hsas]; · mt_exact hsas
    mt_splitl [hsm]; · mt_exact hsm
    mt_splitl []; · mt_exact htr
    mt_splitl [hstk0]; · mt_exact hstk0
    mt_splitl [hwtok, hw0, hcnt0, hsum0, hxor0]
    · mt_splitl []; · mt_exact hrt
      mt_splitl []; · mt_exact hPopC
      mt_splitl []; · mt_exact hWkrC
      mt_splitl []; · mt_exact hatom
      mt_splitl []; · mt_exact hho
      mt_splitl []; · mt_exact hvals
      mt_splitl []; · mt_exact hwg
      mt_splitl []; · mt_exact harg0
      mt_splitl [hwtok]; · mt_exact hwtok
      mt_splitl [hw0]; · mt_exact hw0
      mt_splitl [hcnt0]; · mt_exact hcnt0
      mt_splitl [hsum0]; · mt_exact hsum0
      mt_exact hxor0
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPopC
    mt_splitl []; · mt_exact hWkrC
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact hho
    mt_splitl []; · mt_exact hvals
    mt_splitl []; · mt_exact hwg
    mt_splitl []; · mt_exact hargsAll
    mt_splitl [hadd]; · mt_exact hadd
    mt_splitl [hstks']; · mt_exact hstks'
    mt_splitl [hwcnts']; · mt_exact hwcnts'
    mt_splitl [hcnts']; · mt_exact hcnts'
    mt_splitl [hsums']; · mt_exact hsums'
    mt_splitl [hxors']; · mt_exact hxors'
    mt_exact hK

/-! ## 4. Staged `c_main` Post-Push Continuation (`0x10105a4..0x1010694`) -/

private theorem c_main_after_push_loop
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {g : CasGhost} {vals : List (BitVec 64)} {γPush γPop : rt.WgHandle}
    {sp0 : BitVec 64} {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rb rbP : MachineRegs}
    (hgNodes : g.gNodes = gNodesAddr)
    (hvalsLen : vals.length = g.n)
    (hn_pos : 0 < g.n) (hn_le : g.n ≤ 8192)
    (hW_pos : 0 < g.workers) (hW_le : g.workers ≤ 4)
    (hsp16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0)
    (hPsp : rbP.sp = sp0 - 96#64)
    (hP23 : rbP.x23 = xorU64 vals)
    (hP24 : rbP.x24 = BitVec.ofNat 64 g.n)
    (hP25 : rbP.x25 = sumU64 vals)
    (hP26 : rbP.x26 = BitVec.ofNat 64 g.workers) :
    let Qpush : Fin g.workers → MtIPropFor Extra :=
      fun w => bigSepRange (chunkPt g.n g.workers w.val) (chunkPt g.n g.workers (w.val + 1)) (setElem g.γPushed)
    iprop(rt.RuntimeCode ∗
          codeWords treiberPopPc treiberPopWords ∗
          codeWords popWorkerPc popWorkerWords ∗
          codeWords cMainPc cMainWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
          rt.WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush ∗
          rt.WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals) ∗
          nodesValFrozen gNodesAddr g.n vals ∗
          bigSepFin g.workers (fun i =>
            workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * i.val))
              i.val (chunkPt g.n g.workers i.val) (chunkPt g.n g.workers (i.val + 1))) ∗
          erasedTrace ∗ multiThreaded ∗
          regsOwnAt mainTid rbP ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          rt.WgAdder γPush g.workers ∗ rt.WgWaiter γPush ∗
          rt.WgAdder γPop 0 ∗ rt.WgWaiter γPop ∗
          setAuth (α := Nat) g.γPopped (fun _ => False) ∗
          pending (α := Unit) g.γEmpty ∗
          bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
          bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0) ∗
          bigSepFin g.workers (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
            ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) sbs)) ∗
          bigSepFin g.workers (fun i => iprop(∃ v : BitVec 64, ptsTo64 (gPopCntAddr + BitVec.ofNat 64 (8 * i.val)) (.own 1) v)) ∗
          bigSepFin g.workers (fun i => iprop(∃ v : BitVec 64, ptsTo64 (gPopSumAddr + BitVec.ofNat 64 (8 * i.val)) (.own 1) v)) ∗
          bigSepFin g.workers (fun i => iprop(∃ v : BitVec 64, ptsTo64 (gPopXorAddr + BitVec.ofNat 64 (8 * i.val)) (.own 1) v)) ∗
          ptsTo64 (sp0 - 96#64) (.own 1) rb.x30 ∗
          ptsTo64 (sp0 - 96#64 + 16#64) (.own 1) rb.x28 ∗
          ptsTo64 (sp0 - 96#64 + 24#64) (.own 1) rb.x27 ∗
          ptsTo64 (sp0 - 96#64 + 32#64) (.own 1) rb.x26 ∗
          ptsTo64 (sp0 - 96#64 + 40#64) (.own 1) rb.x25 ∗
          ptsTo64 (sp0 - 96#64 + 48#64) (.own 1) rb.x24 ∗
          ptsTo64 (sp0 - 96#64 + 56#64) (.own 1) rb.x23 ∗
          ptsTo64 (sp0 - 96#64 + 64#64) (.own 1) rb.x22 ∗
          ptsTo64 (sp0 - 96#64 + 72#64) (.own 1) rb.x21 ∗
          ptsTo64 (sp0 - 96#64 + 80#64) (.own 1) rb.x20 ∗
          ptsTo64 (sp0 - 96#64 + 88#64) (.own 1) rb.x19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10105a4#64 := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  dsimp only
  let Qpush : Fin g.workers → MtIPropFor Extra :=
    fun w => bigSepRange (chunkPt g.n g.workers w.val) (chunkPt g.n g.workers (w.val + 1)) (setElem g.γPushed)
  haveI := rt.persistent_WaitGroup N_wg_push gWgPushAddr γPush g.workers Qpush
  haveI := rt.persistent_WaitGroup N_wg_pop gWgPopAddr γPop g.workers (PopWorkerPost g vals)
  mt_start as ⟨#hrt, ⟨#hPopC, ⟨#hPopW, ⟨#hCW, ⟨#hatom, ⟨#hwgPush, ⟨#hwgPop, ⟨#hValsFrozen, ⟨#hArgsFrozen,
    ⟨#htr, ⟨#hMt, ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm, ⟨hAddPush, ⟨hWaitPush, ⟨hAddPop, ⟨hWaitPop,
    ⟨hPoppedAuth, ⟨hEmptyPend, ⟨hwcntsHo, ⟨hwcntsPop, ⟨hPopStksW, ⟨hPopCntW, ⟨hPopSumW, ⟨hPopXorW,
    ⟨hs0, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hs6, ⟨hs7, ⟨hs8, ⟨hs9, ⟨hs10, ⟨hs11, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10105a4: nop (mint `£ 1`); 0x10105a8: adr x0, gWgPushAddr; 0x10105ac: bl mt_wg_wait
  cm_step_lc hCW, htr, hreg, hLc1, 68, (ev_nop 0x10105a4#64 rbP)
  cm_step hCW, htr, hreg, 69, (ev_cm_69 rbP)
  let r69 := rbP.writeReg64 .x0 gWgPushAddr
  cm_step hCW, htr, hreg, 70, (ev_cm_70 r69)
  let rbWait1 := r69.writeReg64 .x30 0x10105b0#64
  apply MtEnvsEntails.apply_entails (rt.wg_wait_spec (N := N_wg_push) (pc := mtWgWaitPc) (wg := gWgPushAddr)
    (γ := γPush) (M := g.workers) (Q := Qpush) (rb := rbWait1)
    rfl CoPset.subseteq_top (by reg_proj [rbWait1, r69]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hwgPush
  mt_splitl []; · mt_exact htr
  mt_splitl [hLc1]; · mt_exact hLc1
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hAddPush]; · mt_exact hAddPush
  mt_splitl [hWaitPush]; · mt_exact hWaitPush
  mt_intro %rbW1 %hcalW1 hreg _ hPushedParts
  rw [show rbWait1.x30 = 0x10105b0#64 by reg_proj [rbWait1]]
  -- Reassemble all `n` pushed tokens and allocate `inv N_handoff.mask (handoffInv g)`
  have hPushedAll : bigSepFin (Extra := Extra) g.workers Qpush ⊢
      bigSepFin g.n (fun i => setElem g.γPushed i.val) :=
    bigSepRange_partition_mpr (W := g.workers) (n := g.n) (chunkPt g.n g.workers)
      (setElem g.γPushed) (chunkPt_zero g.n g.workers) (chunkPt_end g.n g.workers hW_pos)
      (fun w _ => chunkPt_mono g.n g.workers w)
  have hAllocHandoff :
      iprop(bigSepFin (Extra := Extra) g.workers Qpush ∗
            setAuth (α := Nat) g.γPopped (fun _ => False) ∗
            pending (α := Unit) g.γEmpty ∗
            bigSepFin g.workers (fun w => ghostHalf (g.γWcnt w) 0)) ⊢
        |={⊤, ⊤}=> inv N_handoff.mask (handoffInv g) := by
    refine (BI.sep_mono_left hPushedAll).trans ?_
    exact (handoffInv_intro_phase1 g).trans (BI.later_intro.trans (inv_alloc_ns N_handoff ⊤ (handoffInv g)))
  mt_apply (wpStop_fupd_cut hAllocHandoff)
  mt_splitl [hPushedParts, hPoppedAuth, hEmptyPend, hwcntsHo]
  · mt_splitl [hPushedParts]; · mt_exact hPushedParts
    mt_splitl [hPoppedAuth]; · mt_exact hPoppedAuth
    mt_splitl [hEmptyPend]; · mt_exact hEmptyPend
    mt_exact hwcntsHo
  mt_intro #hHandoff
  -- 0x10105b0..0x10105d0: set x19=gArgs, x20=gPopStacks+8192, x21=gWgPop, x22=popWorkerPc, x27=x26
  cm_step hCW, htr, hreg, 71, (ev_nop 0x10105b0#64 rbW1)
  cm_step hCW, htr, hreg, 72, (ev_cm_72 rbW1)
  let r72 := rbW1.writeReg64 .x19 gArgsAddr
  cm_step hCW, htr, hreg, 73, (ev_cm_73 r72)
  let r73 := r72.writeReg64 .x20 0x105a000#64
  cm_step hCW, htr, hreg, 74, (ev_cm_74 0x10105bc#64 r73)
  let r74 := r73.writeReg64 .x20 (r73.readReg64 .x20 + 0x790#64)
  cm_step hCW, htr, hreg, 75, (ev_nop 0x10105c0#64 r74)
  cm_step hCW, htr, hreg, 76, (ev_cm_76 r74)
  let r76 := r74.writeReg64 .x21 gWgPopAddr
  cm_step hCW, htr, hreg, 77, (ev_nop 0x10105c8#64 r76)
  cm_step hCW, htr, hreg, 78, (ev_cm_78 r76)
  let r78 := r76.writeReg64 .x22 popWorkerPc
  cm_step hCW, htr, hreg, 79, (ev_cm_79 0x10105d0#64 r78)
  let rbPop0 := r78.writeReg64 .x27 (r78.readReg64 .x26)
  have hW1_sp : rbW1.sp = sp0 - 96#64 := by rw [hcalW1.sp_eq]; reg_proj [rbWait1, r69, hPsp]
  have hW1_23 : rbW1.x23 = xorU64 vals := by rw [hcalW1.2.2.2.2.1]; reg_proj [rbWait1, r69, hP23]
  have hW1_24 : rbW1.x24 = BitVec.ofNat 64 g.n := by rw [hcalW1.2.2.2.2.2.1]; reg_proj [rbWait1, r69, hP24]
  have hW1_25 : rbW1.x25 = sumU64 vals := by rw [hcalW1.2.2.2.2.2.2.1]; reg_proj [rbWait1, r69, hP25]
  have hW1_26 : rbW1.x26 = BitVec.ofNat 64 g.workers := by rw [hcalW1.2.2.2.2.2.2.2.1]; reg_proj [rbWait1, r69, hP26]
  -- Shift `0 + i.val` wrappers for Pop Spawn Loop
  have hPopStks0 : bigSepFin (Extra := Extra) g.workers (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
      ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) sbs)) ⊢
    bigSepFin g.workers (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
      ptsToBytes (gPopStacksAddr + BitVec.ofNat 64 (8192 * (0 + i.val))) (.own 1) sbs)) :=
    (bigSepFin_congr (fun i => by simp only [Nat.zero_add]; exact .rfl)).mp
  have hWcnts0 : bigSepFin (Extra := Extra) g.workers (fun i => ghostHalf (g.γWcnt i) 0) ⊢
    bigSepFin g.workers (fun i => ghostHalf (g.γWcnt ⟨0 + i.val, by omega⟩) 0) :=
    (bigSepFin_congr (fun i => by
      have h : (⟨0 + i.val, by omega⟩ : Fin g.workers) = i := Fin.ext (by simp)
      rw [h]; exact .rfl)).mp
  have hU64_0 : ∀ (base : BitVec 64),
      bigSepFin (Extra := Extra) g.workers (fun i => iprop(∃ v : BitVec 64,
        ptsTo64 (base + BitVec.ofNat 64 (8 * i.val)) (.own 1) v)) ⊢
      bigSepFin g.workers (fun i => iprop(∃ v : BitVec 64,
        ptsTo64 (base + BitVec.ofNat 64 (8 * (0 + i.val))) (.own 1) v)) := fun base =>
    (bigSepFin_congr (fun i => by simp only [Nat.zero_add]; exact .rfl)).mp
  apply MtEnvsEntails.apply_entails (c_main_pop_spawn_loop_spec rt (g := g) (vals := vals) (γPop := γPop)
    (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm)
    hgNodes hn_pos hn_le hW_le g.workers 0 rbPop0 none (by omega) (Nat.zero_add g.workers)
    (by reg_proj [rbPop0, r78, r76, r74, r73, r72]; decide)
    (by reg_proj [rbPop0, r78, r76, r74, r73]; decide)
    (by reg_proj [rbPop0, r78, r76])
    (by reg_proj [rbPop0, r78])
    (by reg_proj [rbPop0, r78, r76, r74, r73, r72, hW1_26]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hPopC
  mt_splitl []; · mt_exact hPopW
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact hHandoff
  mt_splitl []; · mt_exact hValsFrozen
  mt_splitl []; · mt_exact hwgPop
  mt_splitl []; · mt_exact hArgsFrozen
  mt_splitl []; · mt_exact htr
  mt_splitl []; · mt_exact hMt
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [htp]; · mt_exact htp
  mt_splitl [hsas]; · mt_exact hsas
  mt_splitl [hsm]; · mt_exact hsm
  mt_splitl [hAddPop]; · mt_exact hAddPop
  mt_splitl [hPopStksW]; · apply MtEnvsEntails.apply_entails hPopStks0; mt_exact hPopStksW
  mt_splitl [hwcntsPop]; · apply MtEnvsEntails.apply_entails hWcnts0; mt_exact hwcntsPop
  mt_splitl [hPopCntW]; · apply MtEnvsEntails.apply_entails (hU64_0 gPopCntAddr); mt_exact hPopCntW
  mt_splitl [hPopSumW]; · apply MtEnvsEntails.apply_entails (hU64_0 gPopSumAddr); mt_exact hPopSumW
  mt_splitl [hPopXorW]; · apply MtEnvsEntails.apply_entails (hU64_0 gPopXorAddr); mt_exact hPopXorW
  mt_intro %rbPopEnd %hmetaPop hreg _ hAddPop
  obtain ⟨hPEsp, hPE23, hPE24, hPE25, hPE26⟩ := hmetaPop
  -- 0x1010600: nop (mint `£ 1`); 0x1010604: adr x0, gWgPopAddr; 0x1010608: bl mt_wg_wait
  cm_step_lc hCW, htr, hreg, hLc2, 91, (ev_nop 0x1010600#64 rbPopEnd)
  cm_step hCW, htr, hreg, 92, (ev_cm_92 rbPopEnd)
  let r92 := rbPopEnd.writeReg64 .x0 gWgPopAddr
  cm_step hCW, htr, hreg, 93, (ev_cm_93 r92)
  let rbWait2 := r92.writeReg64 .x30 0x101060c#64
  apply MtEnvsEntails.apply_entails (rt.wg_wait_spec (N := N_wg_pop) (pc := mtWgWaitPc) (wg := gWgPopAddr)
    (γ := γPop) (M := g.workers) (Q := PopWorkerPost g vals) (rb := rbWait2)
    rfl CoPset.subseteq_top (by reg_proj [rbWait2, r92]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hwgPop
  mt_splitl []; · mt_exact htr
  mt_splitl [hLc2]; · mt_exact hLc2
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hAddPop]; · mt_exact hAddPop
  mt_splitl [hWaitPop]; · mt_exact hWaitPop
  mt_intro %rbW2 %hcalW2 hreg _ hPopPosts
  rw [show rbWait2.x30 = 0x101060c#64 by reg_proj [rbWait2]]
  have hW2_sp : rbW2.sp = rb.sp - 96#64 := by
    rw [hcalW2.sp_eq]; reg_proj [rbWait2, r92, hPEsp, rbPop0, r78, r76, r74, r73, r72, hW1_sp, hsp]
  have hW2_24 : rbW2.x24 = BitVec.ofNat 64 g.n := by
    rw [hcalW2.2.2.2.2.2.1]; reg_proj [rbWait2, r92, hPE24, rbPop0, r78, r76, r74, r73, r72, hW1_24]
  have hW2_25 : rbW2.x25 = sumU64 vals := by
    rw [hcalW2.2.2.2.2.2.2.1]; reg_proj [rbWait2, r92, hPE25, rbPop0, r78, r76, r74, r73, r72, hW1_25]
  have hW2_23 : rbW2.x23 = xorU64 vals := by
    rw [hcalW2.2.2.2.2.1]; reg_proj [rbWait2, r92, hPE23, rbPop0, r78, r76, r74, r73, r72, hW1_23]
  have hW2_26 : rbW2.x26 = BitVec.ofNat 64 g.workers := by
    rw [hcalW2.2.2.2.2.2.2.2.1]; reg_proj [rbWait2, r92, hPE26, rbPop0, r78, r76, r74, r73, r72, hW1_26]
  apply MtEnvsEntails.apply_entails (c_main_after_pop_wait_spec rt (g := g) (vals := vals) (rb0 := rb) (rb := rbW2)
    hvalsLen hW_pos hW_le (by rw [hsp]; exact hsp16) hW2_sp hW2_24 hW2_25 hW2_23 hW2_26)
  rw [hsp]
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hPopPosts]; · mt_exact hPopPosts
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_splitl [hs6]; · mt_exact hs6
  mt_splitl [hs7]; · mt_exact hs7
  mt_splitl [hs8]; · mt_exact hs8
  mt_splitl [hs9]; · mt_exact hs9
  mt_splitl [hs10]; · mt_exact hs10
  mt_splitl [hs11]; · mt_exact hs11
  mt_exact hRet

/-! ## 5. Staged `c_main` Non-Zero Body (`0x10104c4..0x1010694`) -/

private theorem c_main_nonzero_body
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {bsHead bsNodes bsWgPush bsPopCnt bsPopSum bsPopXor bsWgPop bsDataNew bsArgs bsPushStks bsPopStks : List (BitVec 8)}
    {sp0 : BitVec 64} {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rb rb11 : MachineRegs} {gotLen n : Nat}
    (hsp16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0)
    (hgotLen_le : gotLen ≤ 65536) (hn_def : n = gotLen / 8) (hn_pos : 0 < n)
    (hsp11 : rb11.sp = sp0 - 96#64)
    (hx0_11 : rb11.x0 = BitVec.ofNat 64 gotLen)
    (hx24_11 : rb11.x24 = BitVec.ofNat 64 n)
    (hHead : bsHead.length = 8) (hNodes : bsNodes.length = 131072) (hWgPush : bsWgPush.length = 4)
    (hPopCnt : bsPopCnt.length = 32) (hPopSum : bsPopSum.length = 32) (hPopXor : bsPopXor.length = 32)
    (hWgPop : bsWgPop.length = 4) (hDataNew : bsDataNew.length = 65536)
    (hArgs : bsArgs.length = 96) (hPushStks : bsPushStks.length = 32768) (hPopStks : bsPopStks.length = 32768) :
    iprop(rt.RuntimeCode ∗
          codeWords treiberPushPc treiberPushWords ∗
          codeWords treiberPopPc treiberPopWords ∗
          codeWords pushWorkerPc pushWorkerWords ∗
          codeWords popWorkerPc popWorkerWords ∗
          codeWords cMainPc cMainWords ∗
          erasedTrace ∗ singleThread (.own 1) ∗
          regsOwnAt mainTid rb11 ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ptsToBytes gHeadAddr (.own 1) bsHead ∗
          ptsToBytes gNodesAddr (.own 1) bsNodes ∗
          ptsToBytes gWgPushAddr (.own 1) bsWgPush ∗
          ptsToBytes gPopCntAddr (.own 1) bsPopCnt ∗
          ptsToBytes gPopSumAddr (.own 1) bsPopSum ∗
          ptsToBytes gPopXorAddr (.own 1) bsPopXor ∗
          ptsToBytes gWgPopAddr (.own 1) bsWgPop ∗
          ptsToBytes gDataAddr (.own 1) bsDataNew ∗
          ptsToBytes gArgsAddr (.own 1) bsArgs ∗
          ptsToBytes gPushStacksAddr (.own 1) bsPushStks ∗
          ptsToBytes gPopStacksAddr (.own 1) bsPopStks ∗
          ptsTo64 (sp0 - 96#64) (.own 1) rb.x30 ∗
          ptsTo64 (sp0 - 96#64 + 16#64) (.own 1) rb.x28 ∗
          ptsTo64 (sp0 - 96#64 + 24#64) (.own 1) rb.x27 ∗
          ptsTo64 (sp0 - 96#64 + 32#64) (.own 1) rb.x26 ∗
          ptsTo64 (sp0 - 96#64 + 40#64) (.own 1) rb.x25 ∗
          ptsTo64 (sp0 - 96#64 + 48#64) (.own 1) rb.x24 ∗
          ptsTo64 (sp0 - 96#64 + 56#64) (.own 1) rb.x23 ∗
          ptsTo64 (sp0 - 96#64 + 64#64) (.own 1) rb.x22 ∗
          ptsTo64 (sp0 - 96#64 + 72#64) (.own 1) rb.x21 ∗
          ptsTo64 (sp0 - 96#64 + 80#64) (.own 1) rb.x20 ∗
          ptsTo64 (sp0 - 96#64 + 88#64) (.own 1) rb.x19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10104c4#64 := by
  haveI := rt.persistent_RuntimeCode
  have hn_le : n ≤ 8192 := by omega
  mt_start as ⟨#hrt, ⟨#hPushC, ⟨#hPopC, ⟨#hPushW, ⟨#hPopW, ⟨#hCW, ⟨#htr, ⟨hSingle, ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm,
    ⟨hHeadB, ⟨hNodesB, ⟨hWgPushB, ⟨hPopCntB, ⟨hPopSumB, ⟨hPopXorB, ⟨hWgPopB, ⟨hDataB, ⟨hArgsB, ⟨hPushStksB, ⟨hPopStksB,
    ⟨hs0, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hs6, ⟨hs7, ⟨hs8, ⟨hs9, ⟨hs10, ⟨hs11, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x10104c4..0x10104e4: set x19=gotLen, x25=0, x23=0, w8=-1, x9=gData, x10=gNodes+8, x11=n
  cm_step hCW, htr, hreg, 12, (ev_cm_12 0x10104c4#64 rb11)
  let r12 := rb11.writeReg64 .x19 (rb11.readReg64 .x0)
  cm_step hCW, htr, hreg, 13, (ev_cm_13 0x10104c8#64 r12)
  let r13 := r12.writeReg64 .x25 0#64
  cm_step hCW, htr, hreg, 14, (ev_cm_14 0x10104cc#64 r13)
  let r14 := r13.writeReg64 .x23 0#64
  cm_step hCW, htr, hreg, 15, (ev_cm_15 0x10104d0#64 r14)
  let r15 := r14.writeReg64 .x8 0xffffffff#64
  cm_step hCW, htr, hreg, 16, (ev_nop 0x10104d4#64 r15)
  cm_step hCW, htr, hreg, 17, (ev_cm_17 r15)
  let r17 := r15.writeReg64 .x9 gDataAddr
  cm_step hCW, htr, hreg, 18, (ev_cm_18 r17)
  let r18 := r17.writeReg64 .x10 0x1020000#64
  cm_step hCW, htr, hreg, 19, (ev_cm_19 0x10104e0#64 r18)
  let r19 := r18.writeReg64 .x10 (r18.readReg64 .x10 + 0x6c0#64)
  cm_step hCW, htr, hreg, 20, (ev_cm_20 0x10104e4#64 r19)
  let rbInit := r19.writeReg64 .x11 (r19.readReg64 .x24)
  -- Split `g_data` into `vals` and `g_nodes` into `n` node slots
  mt_apply (entails_cut (ptsToBytes_to_u64_list gDataAddr n bsDataNew (by omega) (by omega)))
  mt_splitl [hDataB]; · mt_exact hDataB
  mt_intro ⟨%vals, ⟨%hvalsLen, hDataU64⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_nodes gNodesAddr n bsNodes (by omega) (by omega)))
  mt_splitl [hNodesB]; · mt_exact hNodesB
  mt_intro hNodesRaw
  -- Loop 1 (`0x10104e8..0x1010504` -> `0x1010508`)
  apply MtEnvsEntails.apply_entails (c_main_init_loop_spec n vals hvalsLen hn_pos hn_le rbInit
    (by reg_proj [rbInit, r19, r18, r17, r15]; decide)
    (by reg_proj [rbInit, r19, r18, r17])
    (by reg_proj [rbInit, r19, r18]; decide)
    (by reg_proj [rbInit, r19, r18, r17, r15, r14, r13, r12, hx24_11])
    (by reg_proj [rbInit, r19, r18, r17, r15, r14, r13])
    (by reg_proj [rbInit, r19, r18, r17, r15, r14]))
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hDataU64]; · mt_exact hDataU64
  mt_splitl [hNodesRaw]; · mt_exact hNodesRaw
  mt_intro %rb2 %hmeta2 hreg hex hNodesVal hNodesNext
  obtain ⟨hsp2, hx19_2, hx24_2, hx25_2, hx23_2⟩ := hmeta2
  have hsp2' : rb2.sp = sp0 - 96#64 := by rw [hsp2]; reg_proj [rbInit, r19, r18, r17, r15, r14, r13, r12, hsp11]
  have hx19_2' : rb2.x19 = BitVec.ofNat 64 gotLen := by rw [hx19_2]; reg_proj [rbInit, r19, r18, r17, r15, r14, r13, r12, hx0_11]
  have hx24_2' : rb2.x24 = BitVec.ofNat 64 n := by rw [hx24_2]; reg_proj [rbInit, r19, r18, r17, r15, r14, r13, r12, hx24_11]
  -- Freeze `g_nodes[0..n-1].val`
  mt_apply (wpStop_bupd_cut (nodesValFrozen_of_ptsTo64 gNodesAddr n vals))
  mt_splitl [hNodesVal]; · mt_exact hNodesVal
  mt_intro #hValsFrozen
  -- 0x1010508..0x1010514: nop; adr x0, gHeadAddr; mov w1, #-1; bl mt_atomic_u64_init
  cm_step hCW, htr, hreg, 29, (ev_nop 0x1010508#64 rb2)
  cm_step hCW, htr, hreg, 30, (ev_cm_30 rb2)
  let r30 := rb2.writeReg64 .x0 gHeadAddr
  cm_step hCW, htr, hreg, 31, (ev_cm_31 0x1010510#64 r30)
  let r31 := r30.writeReg64 .x1 0xffffffff#64
  cm_step hCW, htr, hreg, 32, (ev_cm_32 r31)
  let rbHInit := r31.writeReg64 .x30 0x1010518#64
  mt_apply (entails_cut (ptsToBytes_split_8 gHeadAddr bsHead (by omega) (by omega)))
  mt_splitl [hHeadB]; · mt_exact hHeadB
  mt_intro ⟨%oldHead, ⟨hHead64, _⟩⟩
  apply MtEnvsEntails.apply_entails (rt.atomic_u64_init_spec (pc := mtAtomicU64InitPc) (a := gHeadAddr)
    (old := oldHead) (rb := rbHInit) (r := none) rfl (by reg_proj [rbHInit, r31, r30]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hHead64]; · mt_exact hHead64
  mt_intro hreg hex hHead64
  rw [show rbHInit.x30 = 0x1010518#64 by reg_proj [rbHInit],
      show rbHInit.x1 = tsEmpty.zeroExtend 64 by reg_proj [rbHInit, r31]; decide]
  -- 0x1010518..0x1010524: nop; adr x20, gWgPushAddr; mov x0, x20; bl mt_wg_init
  cm_step hCW, htr, hreg, 33, (ev_nop 0x1010518#64 rbHInit)
  cm_step hCW, htr, hreg, 34, (ev_cm_34 rbHInit)
  let r34 := rbHInit.writeReg64 .x20 gWgPushAddr
  cm_step hCW, htr, hreg, 35, (ev_cm_35 0x1010520#64 r34)
  let r35 := r34.writeReg64 .x0 (r34.readReg64 .x20)
  cm_step hCW, htr, hreg, 36, (ev_cm_36 r35)
  let rbW1Init := r35.writeReg64 .x30 0x1010528#64
  mt_apply (entails_cut (ptsToBytes_to_ptsTo32 gWgPushAddr bsWgPush hWgPush))
  mt_splitl [hWgPushB]; · mt_exact hWgPushB
  mt_intro ⟨%oldWgPush, hWgPush32⟩
  apply MtEnvsEntails.apply_entails (rt.wg_init_spec (pc := mtWgInitPc) (wg := gWgPushAddr)
    (old := oldWgPush) (rb := rbW1Init) (r := none) rfl (by reg_proj [rbW1Init, r35, r34]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hWgPush32]; · mt_exact hWgPush32
  mt_intro hreg hex hWgPush32
  rw [show rbW1Init.x30 = 0x1010528#64 by reg_proj [rbW1Init]]
  -- 0x1010528..0x1010530: nop; adr x0, gWgPopAddr; bl mt_wg_init
  cm_step hCW, htr, hreg, 37, (ev_nop 0x1010528#64 rbW1Init)
  cm_step hCW, htr, hreg, 38, (ev_cm_38 rbW1Init)
  let r38 := rbW1Init.writeReg64 .x0 gWgPopAddr
  cm_step hCW, htr, hreg, 39, (ev_cm_39 r38)
  let rbW2Init := r38.writeReg64 .x30 0x1010534#64
  mt_apply (entails_cut (ptsToBytes_to_ptsTo32 gWgPopAddr bsWgPop hWgPop))
  mt_splitl [hWgPopB]; · mt_exact hWgPopB
  mt_intro ⟨%oldWgPop, hWgPop32⟩
  apply MtEnvsEntails.apply_entails (rt.wg_init_spec (pc := mtWgInitPc) (wg := gWgPopAddr)
    (old := oldWgPop) (rb := rbW2Init) (r := none) rfl (by reg_proj [rbW2Init, r38]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hWgPop32]; · mt_exact hWgPop32
  mt_intro hreg hex hWgPop32
  rw [show rbW2Init.x30 = 0x1010534#64 by reg_proj [rbW2Init]]
  -- 0x1010534..0x101055c: cmp x19, #32; mov w8, #4; zero x27/x28; adr x19/x21; csel x26; adr x22
  obtain ⟨psW, hpsW, hevCmpW⟩ := ev_cmp_x19_32 0x1010534#64 rbW2Init gotLen
    (by reg_proj [rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hx19_2']) hgotLen_le
  cm_step hCW, htr, hreg, 40, hevCmpW
  let r40 := rbW2Init.setPState psW
  cm_step hCW, htr, hreg, 41, (ev_cm_41 0x1010538#64 r40)
  let r41 := r40.writeReg64 .x8 4#64
  cm_step hCW, htr, hreg, 42, (ev_cm_42 0x101053c#64 r41)
  let r42 := r41.writeReg64 .x27 0#64
  cm_step hCW, htr, hreg, 43, (ev_cm_43 0x1010540#64 r42)
  let r43 := r42.writeReg64 .x28 0#64
  cm_step hCW, htr, hreg, 44, (ev_nop 0x1010544#64 r43)
  cm_step hCW, htr, hreg, 45, (ev_cm_45 r43)
  let r45 := r43.writeReg64 .x19 gArgsAddr
  cm_step hCW, htr, hreg, 46, (ev_cm_46 r45)
  let r46 := r45.writeReg64 .x21 0x1052000#64
  cm_step hCW, htr, hreg, 47, (ev_cm_47 0x1010550#64 r46)
  let r47 := r46.writeReg64 .x21 (r46.readReg64 .x21 + 0x790#64)
  cm_step hCW, htr, hreg, 48, (ev_csel_x26_lo 0x1010554#64 r47)
  let r48 := r47.writeReg64 .x26 (if ConditionHolds .CC r47.pstate then r47.readReg64 .x24 else r47.readReg64 .x8)
  cm_step hCW, htr, hreg, 49, (ev_nop 0x1010558#64 r48)
  cm_step hCW, htr, hreg, 50, (ev_cm_50 r48)
  let rbPush0 := r48.writeReg64 .x22 pushWorkerPc
  let W : Nat := min n 4
  have hW_pos : 0 < W := by omega
  have hW_le : W ≤ 4 := Nat.min_le_right n 4
  have hW_le_n : W ≤ n := Nat.min_le_left n 4
  have hx26_W : rbPush0.x26 = BitVec.ofNat 64 W := by
    reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hx24_2']
    simp only [ConditionHolds, hpsW, W]
    by_cases hlt : gotLen < 32
    · have h1 : decide (32 ≤ gotLen) = false := decide_eq_false (by omega)
      have h2 : min n 4 = n := by omega
      simp [h1, h2]
    · have h1 : decide (32 ≤ gotLen) = true := decide_eq_true (by omega)
      have h2 : min n 4 = 4 := by omega
      simp [h1, h2]
  -- Allocate 2-phase ghost bundle `g`, `AtomicU64 g_head`, and both `WaitGroup`s
  mt_apply (wpStop_bupd_cut (ghost_init_alloc gNodesAddr n W))
  mt_splitl []; · exact MtEnvsEntails.emp_intro
  mt_intro ⟨%g, ⟨%hgFields, ⟨hHeadInv0, ⟨hPoppedAuth, ⟨hEmptyPend, ⟨hwcntsHo, hwcntsPop⟩⟩⟩⟩⟩⟩
  obtain ⟨hgNodes, hgn, hgW⟩ := hgFields
  mt_apply (wpStop_fupd_cut (rt.atomic_u64_alloc N_head ⊤ (a := gHeadAddr) (v0 := tsEmpty.zeroExtend 64)
    (headInv g) (by decide)))
  mt_splitl [hHead64, hHeadInv0]
  · mt_splitl [hHead64]; · mt_exact hHead64
    mt_exact hHeadInv0
  mt_intro #hatom
  let Qpush : Fin g.workers → MtIPropFor Extra :=
    fun w => bigSepRange (chunkPt g.n g.workers w.val) (chunkPt g.n g.workers (w.val + 1)) (setElem g.γPushed)
  mt_apply (wpStop_fupd_cut (rt.wg_alloc N_wg_push ⊤ (wg := gWgPushAddr) g.workers Qpush
    (by decide) (by decide) (by omega)))
  mt_splitl [hWgPush32]; · mt_exact hWgPush32
  mt_intro ⟨%γPush, ⟨#hwgPush, ⟨hAddPush, hWaitPush⟩⟩⟩
  mt_apply (wpStop_fupd_cut (rt.wg_alloc N_wg_pop ⊤ (wg := gWgPopAddr) g.workers (PopWorkerPost g vals)
    (by decide) (by decide) (by omega)))
  mt_splitl [hWgPop32]; · mt_exact hWgPop32
  mt_intro ⟨%γPop, ⟨#hwgPop, ⟨hAddPop, hWaitPop⟩⟩⟩
  -- Partition buffers across `g.workers`
  have hNodesPart : bigSepFin (Extra := Extra) n (fun i => ptsTo32 (nodeNextAddr gNodesAddr i.val) (.own 1) (-1#32)) ⊢
      bigSepFin g.workers (fun i =>
        bigSepRange (chunkPt g.n g.workers (0 + i.val)) (chunkPt g.n g.workers (0 + i.val + 1))
          (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32))) := by
    rw [← hgn]
    refine (bigSepRange_partition_mp (W := g.workers) (n := g.n) (chunkPt g.n g.workers)
      (fun k => ptsTo32 (nodeNextAddr gNodesAddr k) (.own 1) (-1#32))
      (chunkPt_zero g.n g.workers) (chunkPt_end g.n g.workers (by omega))
      (fun w _ => chunkPt_mono g.n g.workers w)).trans ?_
    refine (bigSepFin_congr (fun i => by simp only [Nat.zero_add]; exact .rfl)).mp
  mt_apply (entails_cut hNodesPart); mt_splitl [hNodesNext]; · mt_exact hNodesNext
  mt_intro hNodesParts
  mt_apply (entails_cut (ptsToBytes_split_args gArgsAddr g.workers bsArgs (by omega) (by omega)))
  mt_splitl [hArgsB]; · mt_exact hArgsB
  mt_intro hArgsW
  mt_apply (entails_cut (ptsToBytes_split_stacks gPushStacksAddr g.workers bsPushStks (by omega) (by omega)))
  mt_splitl [hPushStksB]; · mt_exact hPushStksB
  mt_intro hPushStksW
  mt_apply (entails_cut (ptsToBytes_split_stacks gPopStacksAddr g.workers bsPopStks (by omega) (by omega)))
  mt_splitl [hPopStksB]; · mt_exact hPopStksB
  mt_intro hPopStksW
  mt_apply (entails_cut (ptsToBytes_split_u64s_m gPopCntAddr g.workers bsPopCnt (by omega) (by omega)))
  mt_splitl [hPopCntB]; · mt_exact hPopCntB
  mt_intro hPopCntW
  mt_apply (entails_cut (ptsToBytes_split_u64s_m gPopSumAddr g.workers bsPopSum (by omega) (by omega)))
  mt_splitl [hPopSumB]; · mt_exact hPopSumB
  mt_intro hPopSumW
  mt_apply (entails_cut (ptsToBytes_split_u64s_m gPopXorAddr g.workers bsPopXor (by omega) (by omega)))
  mt_splitl [hPopXorB]; · mt_exact hPopXorB
  mt_intro hPopXorW
  -- Run Push Worker Spawn Loop (`0x1010560..0x10105a0` -> `0x10105a4`)
  have hArgs0 : bigSepFin (Extra := Extra) g.workers (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * i.val)) (.own 1) v0 ∗
      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * i.val) + 8#64) (.own 1) v1 ∗
      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * i.val) + 16#64) (.own 1) v2)) ⊢
    bigSepFin g.workers (fun i => iprop(∃ v0 v1 v2 : BitVec 64,
      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (0 + i.val))) (.own 1) v0 ∗
      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (0 + i.val)) + 8#64) (.own 1) v1 ∗
      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (24 * (0 + i.val)) + 16#64) (.own 1) v2)) :=
    (bigSepFin_congr (fun i => by simp only [Nat.zero_add]; exact .rfl)).mp
  have hPushStks0 : bigSepFin (Extra := Extra) g.workers (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
      ptsToBytes (gPushStacksAddr + BitVec.ofNat 64 (8192 * i.val)) (.own 1) sbs)) ⊢
    bigSepFin g.workers (fun i => iprop(∃ sbs : List (BitVec 8), ⌜sbs.length = 8192⌝ ∗
      ptsToBytes (gPushStacksAddr + BitVec.ofNat 64 (8192 * (0 + i.val))) (.own 1) sbs)) :=
    (bigSepFin_congr (fun i => by simp only [Nat.zero_add]; exact .rfl)).mp
  apply MtEnvsEntails.apply_entails (c_main_push_spawn_loop_spec rt (g := g) (γPush := γPush)
    (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm)
    hgNodes (by omega) (by omega) (by omega) (by omega)
    g.workers 0 rbPush0 none (by omega) (Nat.zero_add g.workers)
    (by reg_proj [rbPush0, r48, r47, r46, r45]; decide)
    (by reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34])
    (by reg_proj [rbPush0, r48, r47, r46]; decide)
    (by reg_proj [rbPush0])
    (by reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hx24_2', hgn])
    (by rw [hx26_W, hgW])
    (by reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, Nat.zero_mul])
    (by reg_proj [rbPush0, r48, r47, r46, r45, r43]))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hPushC
  mt_splitl []; · mt_exact hPushW
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact hwgPush
  mt_splitl []; · mt_exact htr
  mt_splitl [hSingle]; · apply MtEnvsEntails.apply_entails BI.or_intro_l; mt_exact hSingle
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [htp]; · mt_exact htp
  mt_splitl [hsas]; · mt_exact hsas
  mt_splitl [hsm]; · mt_exact hsm
  mt_splitl [hAddPush]; · mt_exact hAddPush
  mt_splitl [hArgsW]; · apply MtEnvsEntails.apply_entails hArgs0; mt_exact hArgsW
  mt_splitl [hPushStksW]; · apply MtEnvsEntails.apply_entails hPushStks0; mt_exact hPushStksW
  mt_splitl [hNodesParts]; · mt_exact hNodesParts
  mt_intro %rbP %hmetaP #hMt hreg hex htp hsas hsm hAddPush hArgsFrozen0
  obtain ⟨hPsp, hP23, hP24, hP25, hP26⟩ := hmetaP
  have hPsp' : rbP.sp = sp0 - 96#64 := by
    rw [hPsp]; reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hsp2']
  have hP23' : rbP.x23 = xorU64 vals := by
    rw [hP23]; reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hx23_2]
  have hP24' : rbP.x24 = BitVec.ofNat 64 g.n := by
    rw [hP24]; reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hx24_2', hgn]
  have hP25' : rbP.x25 = sumU64 vals := by
    rw [hP25]; reg_proj [rbPush0, r48, r47, r46, r45, r43, r42, r41, r40, rbW2Init, r38, rbW1Init, r35, r34, rbHInit, r31, r30, hx25_2]
  have hP26' : rbP.x26 = BitVec.ofNat 64 g.workers := by
    rw [hP26, hx26_W, hgW]
  have hArgsPers : bigSepFin (Extra := Extra) g.workers (fun i =>
      workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * (0 + i.val)))
        (0 + i.val) (chunkPt g.n g.workers (0 + i.val)) (chunkPt g.n g.workers (0 + i.val + 1))) ⊢
    bigSepFin g.workers (fun i =>
      workerArgPts (gArgsAddr + BitVec.ofNat 64 (24 * i.val))
        i.val (chunkPt g.n g.workers i.val) (chunkPt g.n g.workers (i.val + 1))) :=
    (bigSepFin_congr (fun i => by simp only [Nat.zero_add]; exact .rfl)).mp
  mt_apply (entails_cut hArgsPers); mt_splitl [hArgsFrozen0]; · mt_exact hArgsFrozen0
  mt_intro #hArgsFrozen
  -- Hand off to `c_main_after_push_loop`
  apply MtEnvsEntails.apply_entails (c_main_after_push_loop rt (g := g) (vals := vals) (γPush := γPush) (γPop := γPop)
    (sp0 := sp0) (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm) (rb := rb) (rbP := rbP)
    hgNodes (hvalsLen.trans hgn.symm) (by omega) (by omega) (by omega) (by omega)
    hsp16 hsp hPsp' hP23' hP24' hP25' hP26')
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hPopC
  mt_splitl []; · mt_exact hPopW
  mt_splitl []; · mt_exact hCW
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact hwgPush
  mt_splitl []; · mt_exact hwgPop
  mt_splitl []; · rw [← hgn]; mt_exact hValsFrozen
  mt_splitl []; · mt_exact hArgsFrozen
  mt_splitl []; · mt_exact htr
  mt_splitl []; · mt_exact hMt
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [htp]; · mt_exact htp
  mt_splitl [hsas]; · mt_exact hsas
  mt_splitl [hsm]; · mt_exact hsm
  mt_splitl [hAddPush]; · mt_exact hAddPush
  mt_splitl [hWaitPush]; · mt_exact hWaitPush
  mt_splitl [hAddPop]; · mt_exact hAddPop
  mt_splitl [hWaitPop]; · mt_exact hWaitPop
  mt_splitl [hPoppedAuth]; · mt_exact hPoppedAuth
  mt_splitl [hEmptyPend]; · mt_exact hEmptyPend
  mt_splitl [hwcntsHo]; · mt_exact hwcntsHo
  mt_splitl [hwcntsPop]; · mt_exact hwcntsPop
  mt_splitl [hPopStksW]; · mt_exact hPopStksW
  mt_splitl [hPopCntW]; · mt_exact hPopCntW
  mt_splitl [hPopSumW]; · mt_exact hPopSumW
  mt_splitl [hPopXorW]; · mt_exact hPopXorW
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_splitl [hs6]; · mt_exact hs6
  mt_splitl [hs7]; · mt_exact hs7
  mt_splitl [hs8]; · mt_exact hs8
  mt_splitl [hs9]; · mt_exact hs9
  mt_splitl [hs10]; · mt_exact hs10
  mt_splitl [hs11]; · mt_exact hs11
  mt_exact hRet

/-! ## 6. Parametric Top-Level `c_main` Specification (`0x1010494`) -/

/-- Parametric whole-program `c_main` specification for `cas_treiber_stack`, completely
    independent of the concrete runtime implementation and camera layout. -/
public theorem c_main_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {stdinBs stkBs : List (BitVec 8)}
    {bsHead bsNodes bsWgPush bsPopCnt bsPopSum bsPopXor bsWgPop bsData bsArgs bsPushStks bsPopStks : List (BitVec 8)}
    {sp0 retPc : BitVec 64} {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (hsp16 : sp0.toNat % 16 = 0)
    (hstk96 : stkBs.length = 96)
    (hsp : rb.sp = sp0) (hx30 : rb.x30 = retPc)
    (hHead : bsHead.length = 8)
    (hNodes : bsNodes.length = 131072)
    (hWgPush : bsWgPush.length = 4)
    (hPopCnt : bsPopCnt.length = 32)
    (hPopSum : bsPopSum.length = 32)
    (hPopXor : bsPopXor.length = 32)
    (hWgPop : bsWgPop.length = 4)
    (hData : bsData.length = 65536)
    (hArgs : bsArgs.length = 96)
    (hPushStks : bsPushStks.length = 32768)
    (hPopStks : bsPopStks.length = 32768) :
    iprop(rt.RuntimeCode ∗
          codeWords treiberPushPc treiberPushWords ∗
          codeWords treiberPopPc treiberPopWords ∗
          codeWords pushWorkerPc pushWorkerWords ∗
          codeWords popWorkerPc popWorkerWords ∗
          codeWords cMainPc cMainWords ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (sp0 - 96#64) (.own 1) stkBs ∗
          ptsToBytes gHeadAddr (.own 1) bsHead ∗
          ptsToBytes gNodesAddr (.own 1) bsNodes ∗
          ptsToBytes gWgPushAddr (.own 1) bsWgPush ∗
          ptsToBytes gPopCntAddr (.own 1) bsPopCnt ∗
          ptsToBytes gPopSumAddr (.own 1) bsPopSum ∗
          ptsToBytes gPopXorAddr (.own 1) bsPopXor ∗
          ptsToBytes gWgPopAddr (.own 1) bsWgPop ∗
          ptsToBytes gDataAddr (.own 1) bsData ∗
          ptsToBytes gArgsAddr (.own 1) bsArgs ∗
          ptsToBytes gPushStacksAddr (.own 1) bsPushStks ∗
          ptsToBytes gPopStacksAddr (.own 1) bsPopStks ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ cMainPc := by
  haveI := rt.persistent_RuntimeCode
  have hsp96 : (sp0 - 96#64).toNat % 16 = 0 := mod16_sub_const hsp16
  mt_start as ⟨#hrt, ⟨#hPushC, ⟨#hPopC, ⟨#hPushW, ⟨#hPopW, ⟨#hCW, ⟨#htr, ⟨hSingle, ⟨hreg, ⟨hex, ⟨htp, ⟨hsas, ⟨hsm, ⟨hIn, ⟨hStk, ⟨hHeadB, ⟨hNodesB, ⟨hWgPushB, ⟨hPopCntB, ⟨hPopSumB, ⟨hPopXorB, ⟨hWgPopB, ⟨hDataB, ⟨hArgsB, ⟨hPushStksB, ⟨hPopStksB, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Split 96-byte stack frame into 12 u64 slots
  mt_apply (entails_cut (ptsToBytes_split_96 (sp0 - 96#64) stkBs hstk96))
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨%sv0, ⟨%sv1, ⟨%sv2, ⟨%sv3, ⟨%sv4, ⟨%sv5, ⟨%sv6, ⟨%sv7, ⟨%sv8, ⟨%sv9, ⟨%sv10, ⟨%sv11,
    ⟨hs0, ⟨hs1, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hs6, ⟨hs7, ⟨hs8, ⟨hs9, ⟨hs10, hs11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010494: str x30, [sp, #-0x60]!
  apply MtEnvsEntails.apply_entails (wpStop_str64_preIdx (Extra := Extra) (pc := 0x1010494#64) (word := 0xf81a0ffe#32)
    (rt := .x30) (rn := .sp) (off := -96#64) (ea := sp0 - 96#64) (old := sv0) (rb := rb) (r := r)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp16) (by reg_proj [hsp, BitVec.add_neg_eq_sub]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 0 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro hreg hex hs0
  let r0 := rb.writeReg64 .sp (sp0 - 96#64)
  -- 0x1010498..0x10104a0: nop; adr x0, gDataAddr; mov w1, #0x10000
  cm_step hCW, htr, hreg, 1, (ev_nop 0x1010498#64 r0)
  cm_step hCW, htr, hreg, 2, (ev_cm_2 r0)
  let r2 := r0.writeReg64 .x0 gDataAddr
  cm_step hCW, htr, hreg, 3, (ev_cm_3 0x10104a0#64 r2)
  let r4 := r2.writeReg64 .x1 65536#64
  have hr4_sp : r4.sp = sp0 - 96#64 := by reg_proj [r4, r2, r0]
  -- 0x10104a4..0x10104b4: save x28..x19
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10104a4#64) (word := 0xa9016ffc#32)
    (rt1 := .x28) (rt2 := .x27) (rn := .sp) (off := 16#64) (ea := sp0 - 96#64 + 16#64)
    (old1 := sv2) (old2 := sv3) (rb := r4) (r := none)
    (by decide) (by decide) (fun _ => by rw [hr4_sp]; exact hsp96) (by reg_proj [hr4_sp]))
  rw [bv64_add_add (sp0 - 96#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 4 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hex hs2 hs3
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10104a8#64) (word := 0xa90267fa#32)
    (rt1 := .x26) (rt2 := .x25) (rn := .sp) (off := 32#64) (ea := sp0 - 96#64 + 32#64)
    (old1 := sv4) (old2 := sv5) (rb := r4) (r := none)
    (by decide) (by decide) (fun _ => by rw [hr4_sp]; exact hsp96) (by reg_proj [hr4_sp]))
  rw [bv64_add_add (sp0 - 96#64) 32#64 8#64 40#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 5 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_intro hreg hex hs4 hs5
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10104ac#64) (word := 0xa9035ff8#32)
    (rt1 := .x24) (rt2 := .x23) (rn := .sp) (off := 48#64) (ea := sp0 - 96#64 + 48#64)
    (old1 := sv6) (old2 := sv7) (rb := r4) (r := none)
    (by decide) (by decide) (fun _ => by rw [hr4_sp]; exact hsp96) (by reg_proj [hr4_sp]))
  rw [bv64_add_add (sp0 - 96#64) 48#64 8#64 56#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 6 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs6]; · mt_exact hs6
  mt_splitl [hs7]; · mt_exact hs7
  mt_intro hreg hex hs6 hs7
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10104b0#64) (word := 0xa90457f6#32)
    (rt1 := .x22) (rt2 := .x21) (rn := .sp) (off := 64#64) (ea := sp0 - 96#64 + 64#64)
    (old1 := sv8) (old2 := sv9) (rb := r4) (r := none)
    (by decide) (by decide) (fun _ => by rw [hr4_sp]; exact hsp96) (by reg_proj [hr4_sp]))
  rw [bv64_add_add (sp0 - 96#64) 64#64 8#64 72#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 7 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs8]; · mt_exact hs8
  mt_splitl [hs9]; · mt_exact hs9
  mt_intro hreg hex hs8 hs9
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x10104b4#64) (word := 0xa9054ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 80#64) (ea := sp0 - 96#64 + 80#64)
    (old1 := sv10) (old2 := sv11) (rb := r4) (r := none)
    (by decide) (by decide) (fun _ => by rw [hr4_sp]; exact hsp96) (by reg_proj [hr4_sp]))
  rw [bv64_add_add (sp0 - 96#64) 80#64 8#64 88#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := cMainPc) (ws := cMainWords) 8 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs10]; · mt_exact hs10
  mt_splitl [hs11]; · mt_exact hs11
  mt_intro hreg hex hs10 hs11
  -- Normalize saved register slots to `rb.x*`
  rw [show rb.readReg64 .x30 = rb.x30 by reg_proj [],
      show r4.readReg64 .x28 = rb.x28 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x27 = rb.x27 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x26 = rb.x26 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x25 = rb.x25 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x24 = rb.x24 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x23 = rb.x23 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x22 = rb.x22 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x21 = rb.x21 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x20 = rb.x20 by reg_proj [r4, r2, r0],
      show r4.readReg64 .x19 = rb.x19 by reg_proj [r4, r2, r0]]
  -- 0x10104b8: bl mt_read_stdin_limit
  cm_step hCW, htr, hreg, 9, (ev_cm_9 r4)
  let rbRead := r4.writeReg64 .x30 0x10104bc#64
  apply MtEnvsEntails.apply_entails (rt.read_stdin_limit_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (buf := gDataAddr) (rb := rbRead)
    (rem := stdinBs) (oldBuf := bsData) (limit := 65536) (r := none)
    (by reg_proj [rbRead, r4, r2]) (by reg_proj [rbRead, r4]) (by omega) (by decide) (by omega))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hDataB]; · mt_exact hDataB
  mt_splitl [hex]; · mt_exact hex
  mt_intro %rb1 %hread1 hreg _ hDataB hex
  rw [show rbRead.x30 = 0x10104bc#64 by reg_proj [rbRead]]
  obtain ⟨hcal1, hx0_1⟩ := hread1
  have hsp1 : rb1.sp = sp0 - 96#64 := by rw [hcal1.sp_eq]; reg_proj [rbRead, hr4_sp]
  let got := stdinBs.take 65536
  let gotLen := got.length
  have hgotLen_le : gotLen ≤ 65536 := by simp [gotLen, got]; omega
  let n := gotLen / 8
  have hdataNewLen : (got ++ bsData.drop gotLen).length = 65536 := by simp [gotLen, got, hData]; omega
  -- 0x10104bc: lsr x24, x0, #3
  cm_step hCW, htr, hreg, 10, (ev_lsr_x24_x0_3 0x10104bc#64 rb1)
  let rb11 := rb1.writeReg64 .x24 (rb1.readReg64 .x0 >>> (3 : Nat))
  have hx24_11 : rb11.x24 = BitVec.ofNat 64 n := by
    reg_proj [rb11, hx0_1]
    simp only [n, gotLen, got]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hlt1 : (stdinBs.take 65536).length < 2 ^ 64 := Nat.lt_of_le_of_lt hgotLen_le (by decide)
    have hlt2 : (stdinBs.take 65536).length / 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  -- 0x10104c0: cbz x24, 0x101067c
  by_cases hn0 : n = 0
  · have hcbz_t : evalPureWord? 0x10104c0#64 0xb4000df8#32 rb11 = some (0x101067c#64, rb11) :=
      ev_cbz_x24_taken rb11 (by reg_proj [hx24_11, hn0])
    cm_step hCW, htr, hreg, 11, hcbz_t
    apply MtEnvsEntails.apply_entails (c_main_epilogue_spec (rb0 := rb) (rbE := rb11)
      (by rw [hsp]; exact hsp16) (by reg_proj [rb11, hsp1, hsp]))
    rw [hsp, hx30]
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hs4]; · mt_exact hs4
    mt_splitl [hs5]; · mt_exact hs5
    mt_splitl [hs6]; · mt_exact hs6
    mt_splitl [hs7]; · mt_exact hs7
    mt_splitl [hs8]; · mt_exact hs8
    mt_splitl [hs9]; · mt_exact hs9
    mt_splitl [hs10]; · mt_exact hs10
    mt_splitl [hs11]; · mt_exact hs11
    mt_exact hRet
  · have hn_pos : 0 < n := by omega
    have hcbz_f : evalPureWord? 0x10104c0#64 0xb4000df8#32 rb11 = some (0x10104c4#64, rb11) :=
      ev_cbz_x24_notTaken rb11 (by
        reg_proj [hx24_11]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 by decide,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
        omega)
    cm_step hCW, htr, hreg, 11, hcbz_f
    apply MtEnvsEntails.apply_entails (c_main_nonzero_body rt (sp0 := sp0) (dqTp := dqTp) (tp := tp)
      (sas := sas) (sm := sm) (rb := rb) (rb11 := rb11) (gotLen := gotLen) (n := n)
      hsp16 hsp hgotLen_le rfl hn_pos (by reg_proj [rb11, hsp1]) (by reg_proj [rb11, hx0_1, gotLen, got]) hx24_11
      hHead hNodes hWgPush hPopCnt hPopSum hPopXor hWgPop hdataNewLen hArgs hPushStks hPopStks)
    rw [hx30]
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hPushC
    mt_splitl []; · mt_exact hPopC
    mt_splitl []; · mt_exact hPushW
    mt_splitl []; · mt_exact hPopW
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hSingle]; · mt_exact hSingle
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [htp]; · mt_exact htp
    mt_splitl [hsas]; · mt_exact hsas
    mt_splitl [hsm]; · mt_exact hsm
    mt_splitl [hHeadB]; · mt_exact hHeadB
    mt_splitl [hNodesB]; · mt_exact hNodesB
    mt_splitl [hWgPushB]; · mt_exact hWgPushB
    mt_splitl [hPopCntB]; · mt_exact hPopCntB
    mt_splitl [hPopSumB]; · mt_exact hPopSumB
    mt_splitl [hPopXorB]; · mt_exact hPopXorB
    mt_splitl [hWgPopB]; · mt_exact hWgPopB
    mt_splitl [hDataB]; · mt_exact hDataB
    mt_splitl [hArgsB]; · mt_exact hArgsB
    mt_splitl [hPushStksB]; · mt_exact hPushStksB
    mt_splitl [hPopStksB]; · mt_exact hPopStksB
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hs4]; · mt_exact hs4
    mt_splitl [hs5]; · mt_exact hs5
    mt_splitl [hs6]; · mt_exact hs6
    mt_splitl [hs7]; · mt_exact hs7
    mt_splitl [hs8]; · mt_exact hs8
    mt_splitl [hs9]; · mt_exact hs9
    mt_splitl [hs10]; · mt_exact hs10
    mt_splitl [hs11]; · mt_exact hs11
    mt_exact hRet

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
