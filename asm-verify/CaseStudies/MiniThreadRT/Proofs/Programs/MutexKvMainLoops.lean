/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvGhost

import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvTable
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! # `mutex_kv` `c_main` Loop & Epilogue Specifications

Parametric Iris-ARM64 loop lemmas for `c_main` (`0x1010498`):
- `c_main_epilogue` (`0x10105fc`, 6 insns)
- `c_main_parse_loop` (`0x10104e0`, 5 insns)
- `c_main_scan_loop` (`0x101059c`, 11 insns)
- `c_main_verify_loop` (`0x10105e8`, 5 insns)

Zero dependence on `Proofs.Runtime.Impl`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open Iris Iris.BI AtomSep AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open AsmCore AsmCore.Process Arm64 Arm64.Process
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Pure Arithmetic & Instruction Evaluators -/

private theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs}
    (hdec : Arm64.decode word = some inst) (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc word rb = some (pc', rb') := by
  simp [evalPureWord?, hdec, hpure, heval]

private theorem sub_one_nz_gen {rem : Nat} (hpos : 0 < rem) (hle : rem + 1 ≤ 32768) :
    BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem ∧
    (BitVec.ofNat 64 (rem + 1) != 1#64) = true := by
  have heq : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add]; bv_omega
  refine ⟨heq, bne_iff_ne.mpr fun h => ?_⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide,
    Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64)] at this
  omega

private theorem bv64_ofNat_ne_zero' {c : Nat} (hpos : 0 < c) (hlt : c < 2 ^ 64) :
    BitVec.ofNat 64 c ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  omega

private theorem kvGetAux_le_kvTotal' (t : KvTable) (k : BitVec 64) (base : Nat) :
    ∀ (fuel probe : Nat), kvGetAux kvCap_pos t k base probe fuel ≤ kvTotal t
  | 0, _ => by simp [kvGetAux]
  | fuel + 1, probe => by
    simp only [kvGetAux]
    cases hslot : t (kvProbeIdx kvCap_pos base probe) with
    | none => simp
    | some p =>
      rcases p with ⟨k', c⟩
      simp only [Option.elim_some]
      split
      · exact kvSlot_val_le_kvTotal t (kvProbeIdx kvCap_pos base probe) hslot
      · exact kvGetAux_le_kvTotal' t k base fuel (probe + 1)

private theorem kvGet_le_kvTotal' (t : KvTable) (k : BitVec 64) : kvGet t k ≤ kvTotal t := by
  unfold kvGet kvGetN
  exact kvGetAux_le_kvTotal' t k (kvHash k % kvCap) kvCap 0

private theorem sumU64_cons (k : BitVec 64) (ks : List (BitVec 64)) :
    sumU64 (k :: ks) = k + sumU64 ks := by
  unfold sumU64
  have hfold : ∀ (acc : BitVec 64) (l : List (BitVec 64)),
      l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0#64 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, BitVec.zero_add]
      rw [ih (acc + x), ih x, BitVec.add_assoc]
  simpa [List.foldl_cons, BitVec.zero_add] using hfold k ks

private theorem sumU64_singleton (k : BitVec 64) : sumU64 [k] = k := by
  simp [sumU64]

private theorem ev_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.readReg64 .x30, rb) :=
  evalPureWord?_of_dec (inst := .ret .x30) (by decide) (by decide) (by rfl)

private theorem ev_subs_x10_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf100054a#32 rb =
      some (pc + 4#64, { rb.writeReg64 .x10 (rb.readReg64 .x10 - 1#64) with
        pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x10) (~~~1#64) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .SUBS .x10 .x10 1#12 false) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      rfl)

private theorem ev_add_x24_x11 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b0b0318#32 rb =
      some (pc + 4#64, rb.writeReg64 .x24 (rb.readReg64 .x24 + rb.readReg64 .x11)) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .ADD .x24 .x24 .x11 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_cbz_x13_scan_taken (rb : MachineRegs) (h0 : rb.readReg64 .x13 = 0#64) :
    evalPureWord? 0x10105a0#64 0xb40000ed#32 rb = some (0x10105bc#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x1c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h0])

private theorem ev_cbz_x13_scan_notTaken (rb : MachineRegs) (h1 : rb.readReg64 .x13 = 1#64) :
    evalPureWord? 0x10105a0#64 0xb40000ed#32 rb = some (0x10105a4#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x1c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h1])

private theorem ev_cbz_x13_val_notTaken (rb : MachineRegs) (hne : rb.readReg64 .x13 ≠ 0#64) :
    evalPureWord? 0x10105a8#64 0xb40003cd#32 rb = some (0x10105ac#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x13 0x78#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, hne])

private theorem ev_add_x10_x13_x10 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b0a01aa#32 rb =
      some (pc + 4#64, rb.writeReg64 .x10 (rb.readReg64 .x13 + rb.readReg64 .x10)) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .ADD .x10 .x13 .x10 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_add_x9_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000529#32 rb =
      some (pc + 4#64, rb.writeReg64 .x9 (rb.readReg64 .x9 + 1#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x9 .x9 1#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_madd_x8_x14_x13_x8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9b0d21c8#32 rb =
      some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x8 + rb.readReg64 .x14 * rb.readReg64 .x13)) :=
  evalPureWord?_of_dec (inst := .dataProc3 .W64 .MADD .x8 .x14 .x13 .x8) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg64])

private theorem ev_subs_x12_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf100058c#32 rb =
      some (pc + 4#64, { rb.writeReg64 .x12 (rb.readReg64 .x12 - 1#64) with
        pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x12) (~~~1#64) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .SUBS .x12 .x12 1#12 false) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      rfl)

private theorem ev_add_x11_24 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9100616b#32 rb =
      some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x11 + 24#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x11 .x11 0x18#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_bl_kv_get_main (rb : MachineRegs) :
    evalPureWord? 0x10105ec#64 0x97ffff74#32 rb = some (kvGetLockedPc, rb.writeReg64 .x30 0x10105f0#64) :=
  evalPureWord?_of_dec (inst := .bl (kvGetLockedPc - 0x10105ec#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, kvGetLockedPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_cbz_x0_verify_notTaken (rb : MachineRegs) (hne : rb.readReg64 .x0 ≠ 0#64) :
    evalPureWord? 0x10105f0#64 0xb4000120#32 rb = some (0x10105f4#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x0 0x24#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, hne])

private theorem ev_subs_x23_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf10006f7#32 rb =
      some (pc + 4#64, { rb.writeReg64 .x23 (rb.readReg64 .x23 - 1#64) with
        pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x23) (~~~1#64) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .SUBS .x23 .x23 1#12 false) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      rfl)

/-! ## 2. Shared Epilogue (`0x10105fc`, 6 insns) -/

/-- Shared epilogue restoring `x19..x27, x30`, popping `0x50` bytes, and returning to `retPc`. -/
public theorem c_main_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {sp1 retPc v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64} {rb : MachineRegs}
    (hsp : rb.sp = sp1) (halign : sp1.toNat % 16 = 0) :
    iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          ptsTo64 sp1 (.own 1) retPc ∗ ptsTo64 (sp1 + 8#64) (.own 1) v1 ∗
          ptsTo64 (sp1 + 16#64) (.own 1) v2 ∗ ptsTo64 (sp1 + 24#64) (.own 1) v3 ∗
          ptsTo64 (sp1 + 32#64) (.own 1) v4 ∗ ptsTo64 (sp1 + 40#64) (.own 1) v5 ∗
          ptsTo64 (sp1 + 48#64) (.own 1) v6 ∗ ptsTo64 (sp1 + 56#64) (.own 1) v7 ∗
          ptsTo64 (sp1 + 64#64) (.own 1) v8 ∗ ptsTo64 (sp1 + 72#64) (.own 1) v9 ∗
          (∀ rb' : MachineRegs, regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop tid ⊤ 0x10105fc#64 := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, ⟨hS9, hPost⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hc89 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105fc#64 0xa9444ff4#32 :=
    codeWords_lookup 89 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x10105fc#64) (ea := sp1 + 64#64) (off := 64#64)
    (word := 0xa9444ff4#32) (v1 := v8) (v2 := v9) (rn := .sp) (rt1 := .x20) (rt2 := .x19)
    (dq := .own 1) (rb := rb) (by decide) (by decide) (fun _ => by rw [hsp]; exact halign)
    (by simp [MachineRegs.readReg64, hsp]))
  mt_splitl []; (focus (mt_apply hc89; mt_exact hCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS8]; (focus mt_exact hS8)
  mt_splitl [hS9]; (focus (rw [show sp1 + 64#64 + 8#64 = sp1 + 72#64 by bv_omega]; mt_exact hS9))
  mt_intro hRegs _ _
  let rb1 := (rb.writeReg64 .x20 v8).writeReg64 .x19 v9
  have hc90 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x1010600#64 0xa94357f6#32 :=
    codeWords_lookup 90 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x1010600#64) (ea := sp1 + 48#64) (off := 48#64)
    (word := 0xa94357f6#32) (v1 := v6) (v2 := v7) (rn := .sp) (rt1 := .x22) (rt2 := .x21)
    (dq := .own 1) (rb := rb1) (by decide) (by decide)
    (fun _ => by reg_proj [rb1, hsp, halign])
    (by reg_proj [rb1, hsp]))
  mt_splitl []; (focus (mt_apply hc90; mt_exact hCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS6]; (focus mt_exact hS6)
  mt_splitl [hS7]; (focus (rw [show sp1 + 48#64 + 8#64 = sp1 + 56#64 by bv_omega]; mt_exact hS7))
  mt_intro hRegs _ _
  let rb2 := (rb1.writeReg64 .x22 v6).writeReg64 .x21 v7
  have hc91 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x1010604#64 0xa9425ff8#32 :=
    codeWords_lookup 91 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x1010604#64) (ea := sp1 + 32#64) (off := 32#64)
    (word := 0xa9425ff8#32) (v1 := v4) (v2 := v5) (rn := .sp) (rt1 := .x24) (rt2 := .x23)
    (dq := .own 1) (rb := rb2) (by decide) (by decide)
    (fun _ => by reg_proj [rb2, rb1, hsp, halign])
    (by reg_proj [rb2, rb1, hsp]))
  mt_splitl []; (focus (mt_apply hc91; mt_exact hCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS4]; (focus mt_exact hS4)
  mt_splitl [hS5]; (focus (rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega]; mt_exact hS5))
  mt_intro hRegs _ _
  let rb3 := (rb2.writeReg64 .x24 v4).writeReg64 .x23 v5
  have hc92 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x1010608#64 0xa94167fa#32 :=
    codeWords_lookup 92 rfl (by decide)
  mt_apply (wpStop_ldp64_offset (pc := 0x1010608#64) (ea := sp1 + 16#64) (off := 16#64)
    (word := 0xa94167fa#32) (v1 := v2) (v2 := v3) (rn := .sp) (rt1 := .x26) (rt2 := .x25)
    (dq := .own 1) (rb := rb3) (by decide) (by decide)
    (fun _ => by reg_proj [rb3, rb2, rb1, hsp, halign])
    (by reg_proj [rb3, rb2, rb1, hsp]))
  mt_splitl []; (focus (mt_apply hc92; mt_exact hCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS2]; (focus mt_exact hS2)
  mt_splitl [hS3]; (focus (rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega]; mt_exact hS3))
  mt_intro hRegs _ _
  let rb4 := (rb3.writeReg64 .x26 v2).writeReg64 .x25 v3
  have hc93 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x101060c#64 0xa8c56ffe#32 :=
    codeWords_lookup 93 rfl (by decide)
  mt_apply (wpStop_ldp64_postIdx (pc := 0x101060c#64) (ea := sp1) (off := 0x50#64)
    (word := 0xa8c56ffe#32) (v1 := retPc) (v2 := v1) (rn := .sp) (rt1 := .x30) (rt2 := .x27)
    (dq := .own 1) (rb := rb4) (by decide) (by decide)
    (fun _ => by reg_proj [rb4, rb3, rb2, rb1, hsp, halign])
    (by reg_proj [rb4, rb3, rb2, rb1, hsp]))
  mt_splitl []; (focus (mt_apply hc93; mt_exact hCode))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hS0]; (focus mt_exact hS0)
  mt_splitl [hS1]; (focus mt_exact hS1)
  mt_intro hRegs _ _
  have hc94 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x1010610#64 0xd65f03c0#32 :=
    codeWords_lookup 94 rfl (by decide)
  mt_apply (entails_cut hc94); mt_splitl []; (focus mt_exact hCode); mt_intro #hW94
  rw [show (0x101060c#64 : BitVec 64) + 4#64 = 0x1010610#64 by decide]
  mt_step using (ev_ret _ _)
  let rb5 := ((rb4.writeReg64 .sp (sp1 + 0x50#64)).writeReg64 .x30 retPc).writeReg64 .x27 v1
  have hret : rb5.readReg64 .x30 = retPc := by reg_proj [rb5]
  rw [hret]
  mt_specialize hPost with %rb5 hRegs
  mt_exact hPost

/-! ## 3. Loop 1: Parse Keys from `g_data` to `g_keys` (`0x10104e0`, 5 insns) -/

/-- Parses `rem` little-endian `uint32_t` keys from `gDataAddr + 4*i` into `gKeysAddr + 8*i`
and accumulates their 64-bit sum in `x24`. -/
public theorem c_main_parse_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} :
    ∀ (rem i : Nat) (bs : List (BitVec 8)) (acc : BitVec 64) (rb : MachineRegs) (r : ExclRes),
      1 ≤ rem → rem ≤ 16384 → 4 * rem ≤ bs.length → bs.length ≤ 65536 →
      rb.x8 = gDataAddr + BitVec.ofNat 64 (4 * i) →
      rb.x9 = gKeysAddr + BitVec.ofNat 64 (8 * i) →
      rb.x10 = BitVec.ofNat 64 rem →
      rb.x24 = acc →
      iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToBytes (gDataAddr + BitVec.ofNat 64 (4 * i)) (.own 1) bs ∗
            bigSepRange i rem (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) 0#64) ∗
            (∀ (rb' : MachineRegs) (keysRem : List (BitVec 64)),
              ⌜keysRem.length = rem ∧ rb'.x24 = acc + sumU64 keysRem ∧
                rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.sp = rb.sp⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              bigSepRange i rem (fun j =>
                ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keysRem.getD (j - i) 0#64)) -∗
              wpStop Program.pureMem stop tid ⊤ 0x10104f4#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x10104e0#64 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i bs acc rb r _ hrem_le hbs_ge hbs_le hx8 hx9 hx10 hx24
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hEx, ⟨hData, ⟨hKeys, hPost⟩⟩⟩⟩⟩⟩
    -- Split 4 bytes off `bs` and convert to `ptsTo32`
    mt_apply (entails_cut (ptsToBytes_split_at (Extra := Extra) (gDataAddr + BitVec.ofNat 64 (4 * i)) (.own 1)
      bs 4 (by omega) (by omega)).1)
    mt_splitl [hData]; (focus mt_exact hData)
    mt_intro ⟨hData4, hDataRest⟩
    mt_apply (entails_cut (ptsToBytes4_to_ptsTo32 (Extra := Extra) (gDataAddr + BitVec.ofNat 64 (4 * i)) (.own 1)
      (bs.take 4) (by simp; omega)))
    mt_splitl [hData4]; (focus mt_exact hData4); mt_intro hWord32
    let w32 := Arm64.word32OfBytesLE (bs.take 4) 0
    let k : BitVec 64 := w32.zeroExtend 64
    -- Peel head slot `i` from `g_keys`
    mt_apply (entails_cut (entails_of_eq (bigSepRange_succ (Extra := Extra) i rem'
      (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) 0#64))))
    mt_splitl [hKeys]; (focus mt_exact hKeys); mt_intro ⟨hKeyI, hKeysTail⟩
    -- +0x48 (18): `ldr w11, [x8], #4`
    have hc18 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10104e0#64 0xb840450b#32 :=
      codeWords_lookup 18 rfl (by decide)
    mt_apply (wpStop_ldr32_postIdx (pc := 0x10104e0#64) (ea := gDataAddr + BitVec.ofNat 64 (4 * i)) (off := 4#64)
      (word := 0xb840450b#32) (v := w32) (rn := .x8) (rt := .x11) (dq := .own 1) (rb := rb)
      (by decide) (by decide) (by intro h; cases h)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx8]))
    mt_splitl []; (focus (mt_apply hc18; mt_exact hCode))
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hWord32]; (focus mt_exact hWord32)
    mt_intro hRegs _
    let rb18 := (rb.writeReg64 .x8 (gDataAddr + BitVec.ofNat 64 (4 * i) + 4#64)).writeReg .W32 .x11 k
    -- +0x4c (19): `subs x10, x10, #1`; +0x50 (20): `add x24, x24, x11`
    mt_step using (ev_subs_x10_1 _ _)
    mt_step using (ev_add_x24_x11 _ _)
    let rb19 := { rb18.writeReg64 .x10 (rb18.readReg64 .x10 - 1#64) with
      pstate := (AsmCore.AddWithCarry64 (rb18.readReg64 .x10) (~~~1#64) true).2 }
    let rb20 := rb19.writeReg64 .x24 (rb19.readReg64 .x24 + rb19.readReg64 .x11)
    -- +0x54 (21): `str x11, [x9], #8`
    have hc21 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10104ec#64 0xf800852b#32 :=
      codeWords_lookup 21 rfl (by decide)
    mt_apply (wpStop_str64_postIdx (pc := 0x10104ec#64) (ea := gKeysAddr + BitVec.ofNat 64 (8 * i)) (off := 8#64)
      (word := 0xf800852b#32) (old := 0#64) (rn := .x9) (rt := .x11) (rb := rb20) (r := r)
      (by decide) (by decide) (by intro h; cases h)
      (by reg_proj [rb20, rb19, rb18, hx9]))
    mt_splitl []; (focus (mt_apply hc21; mt_exact hCode))
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hKeyI]; (focus mt_exact hKeyI)
    mt_intro hRegs hEx hKeyI
    let rb21 := rb20.writeReg64 .x9 (gKeysAddr + BitVec.ofNat 64 (8 * i) + 8#64)
    have hrx11 : rb20.readReg64 .x11 = k := by
      reg_proj [rb20, rb19, rb18, k]; bv_omega
    rw [hrx11] at *
    have hrb18_x10 : rb18.readReg64 .x10 = BitVec.ofNat 64 (rem' + 1) := by
      reg_proj [rb18, hx10]
    have hc22 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10104f0#64 0x54ffff81#32 :=
      codeWords_lookup 22 rfl (by decide)
    mt_apply (entails_cut hc22); mt_splitl []; (focus mt_exact hCode); mt_intro #hW22
    rw [show (0x10104ec#64 : BitVec 64) + 4#64 = 0x10104f0#64 by decide]
    cases rem' with
    | zero =>
      -- Final iteration: `b.ne` NOT taken!
      have hcond22 : ConditionHolds .NE rb21.pstate = false := by
        change ConditionHolds .NE (AsmCore.AddWithCarry64 (rb18.readReg64 .x10) (~~~1#64) true).2 = false
        rw [hrb18_x10]; decide
      have he22 : evalPureWord? 0x10104f0#64 0x54ffff81#32 rb21 = some (0x10104f4#64, rb21) :=
        evalPureWord?_of_dec (inst := .bCond .NE (0x10104e0#64 - 0x10104f0#64)) (by decide) (by decide)
          (by simp [AtomSep.evalPureInstr?, hcond22])
      mt_step using he22
      have hPack1 : ptsTo64 (Extra := Extra) (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) k ⊢
          bigSepRange i 1 (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) ([k].getD (j - i) 0#64)) := by
        rw [bigSepRange_succ, bigSepRange_zero]
        simp only [Nat.sub_self, List.getD_cons_zero]
        mt_start as h1; mt_splitl [h1]; (focus mt_exact h1); mt_frame
      mt_apply (entails_cut hPack1); mt_splitl [hKeyI]; (focus mt_exact hKeyI); mt_intro hKeysOut
      have hProp : [k].length = 1 ∧ rb21.x24 = acc + sumU64 [k] ∧
          rb21.x20 = rb.x20 ∧ rb21.x23 = rb.x23 ∧ rb21.sp = rb.sp := by
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · reg_proj [rb21, rb20, rb19, rb18, k, hx24, sumU64_singleton]; bv_omega
        · reg_proj [rb21, rb20, rb19, rb18]
        · reg_proj [rb21, rb20, rb19, rb18]
        · reg_proj [rb21, rb20, rb19, rb18]
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hProp))
      mt_splitl []; (focus mt_frame); mt_intro hP
      mt_specialize hPost with %rb21 %([k]) hP hRegs hEx hKeysOut
      mt_exact hPost
    | succ rem'' =>
      obtain ⟨hsub_eq, hsub_nz⟩ := sub_one_nz_gen (rem := rem'' + 1) (by omega) (by omega)
      have hcond22 : ConditionHolds .NE rb21.pstate = true := by
        change ConditionHolds .NE (AsmCore.AddWithCarry64 (rb18.readReg64 .x10) (~~~1#64) true).2 = true
        rw [hrb18_x10, AtomSep.conditionHolds_NE_sub64]; exact hsub_nz
      have he22 : evalPureWord? 0x10104f0#64 0x54ffff81#32 rb21 = some (0x10104e0#64, rb21) :=
        evalPureWord?_of_dec (inst := .bCond .NE (0x10104e0#64 - 0x10104f0#64)) (by decide) (by decide)
          (by simp [AtomSep.evalPureInstr?, hcond22])
      mt_step using he22
      have hDataAddr : gDataAddr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 =
          gDataAddr + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; bv_omega
      have hKeyAddr : gKeysAddr + BitVec.ofNat 64 (8 * i) + 8#64 =
          gKeysAddr + BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; bv_omega
      have hDataAddr' : gDataAddr + BitVec.ofNat 64 (4 * i) + 4#64 =
          gDataAddr + BitVec.ofNat 64 (4 * (i + 1)) := hDataAddr
      mt_apply (ih (i + 1) (bs.drop 4) (acc + k) rb21 none (by omega) (by omega)
        (by simp; omega) (by simp; omega)
        (by reg_proj [rb21, rb20, rb19, rb18, hDataAddr'])
        (by reg_proj [rb21, hKeyAddr])
        (by reg_proj [rb21, rb20, rb19, hrb18_x10, hsub_eq])
        (by reg_proj [rb21, rb20, rb19, rb18, k, hx24]; bv_omega))
      mt_splitl []; (focus mt_exact hCode)
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hEx]; (focus mt_exact hEx)
      mt_splitl [hDataRest]; (focus (rw [← hDataAddr]; mt_exact hDataRest))
      mt_splitl [hKeysTail]; (focus mt_exact hKeysTail)
      mt_intro %rb' %keysTail %hTail hRegs' hEx' hKeysOutTail
      rcases hTail with ⟨hlenT, hx24T, hx20T, hx23T, hspT⟩
      have hPackAll : iprop(ptsTo64 (Extra := Extra) (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) k ∗
          bigSepRange (i + 1) (rem'' + 1) (fun j =>
            ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keysTail.getD (j - (i + 1)) 0#64))) ⊢
          bigSepRange i (rem'' + 1 + 1) (fun j =>
            ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) ((k :: keysTail).getD (j - i) 0#64)) := by
        have hEqTail : bigSepRange (Extra := Extra) (i + 1) (rem'' + 1) (fun j =>
              ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keysTail.getD (j - (i + 1)) 0#64)) =
            bigSepRange (Extra := Extra) (i + 1) (rem'' + 1) (fun j =>
              ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) ((k :: keysTail).getD (j - i) 0#64)) := by
          have hgen : ∀ (m a : Nat), i < a →
              bigSepRange (Extra := Extra) a m (fun j =>
                ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keysTail.getD (j - (i + 1)) 0#64)) =
              bigSepRange (Extra := Extra) a m (fun j =>
                ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) ((k :: keysTail).getD (j - i) 0#64)) := by
            intro m; induction m with
            | zero => intro a _; simp [bigSepRange_zero]
            | succ m ihm =>
              intro a ha
              simp only [bigSepRange_succ]
              have hsub : a - i = (a - (i + 1)) + 1 := by omega
              rw [hsub, List.getD_cons_succ, ihm (a + 1) (by omega)]
          exact hgen (rem'' + 1) (i + 1) (by omega)
        rw [bigSepRange_succ (Extra := Extra) i (rem'' + 1)
          (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) ((k :: keysTail).getD (j - i) 0#64))]
        simp only [Nat.sub_self, List.getD_cons_zero]
        exact BI.sep_mono .rfl (entails_of_eq hEqTail)
      mt_apply (entails_cut hPackAll); mt_splitl [hKeyI, hKeysOutTail]; (focus mt_frame); mt_intro hKeysOut
      have hProp : (k :: keysTail).length = rem'' + 1 + 1 ∧ rb'.x24 = acc + sumU64 (k :: keysTail) ∧
          rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.sp = rb.sp := by
        refine ⟨by simp [hlenT], ?_, ?_, ?_, ?_⟩
        · rw [hx24T, sumU64_cons, BitVec.add_assoc]
        · rw [hx20T]; reg_proj [rb21, rb20, rb19, rb18]
        · rw [hx23T]; reg_proj [rb21, rb20, rb19, rb18]
        · rw [hspT]; reg_proj [rb21, rb20, rb19, rb18]
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hProp))
      mt_splitl []; (focus mt_frame); mt_intro hP
      mt_specialize hPost with %rb' %(k :: keysTail) hP hRegs' hEx' hKeysOut
      mt_exact hPost

/-! ## 4. Loop 2: Table Scan Tally Loop (`0x101059c`, 11 insns) -/

/-- Scans all `32768` slots of `g_kv` accumulating `total_count`, `distinct`, and `weighted_sum`. -/
public theorem c_main_scan_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {t : KvTable} (hpos : KvPosCounts t) (htot_le : kvTotal t ≤ 16384) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      1 ≤ rem → i + rem = kvCap →
      rb.x8 = kvWeightedSumPrefix t i →
      rb.x9 = BitVec.ofNat 64 (kvDistinctPrefix t i) →
      rb.x10 = BitVec.ofNat 64 (kvTotalPrefix t i) →
      rb.x11 = gKvAddr + 8#64 + BitVec.ofNat 64 (24 * i) →
      rb.x12 = BitVec.ofNat 64 rem →
      iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ ptsToKv gKvAddr (.own 1) t ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.x8 = kvWeightedSum t ∧
                rb'.x9 = BitVec.ofNat 64 (kvDistinct t) ∧
                rb'.x10 = BitVec.ofNat 64 (kvTotal t) ∧
                rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.sp = rb.sp⌝ -∗
              regsOwnAt tid rb' -∗ ptsToKv gKvAddr (.own 1) t -∗
              wpStop Program.pureMem stop tid ⊤ 0x10105c8#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x101059c#64 := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro i rb _ hsum hx8 hx9 hx10 hx11 hx12
    have hi_lt : i < kvCap := by omega
    let idx : Fin kvCap := ⟨i, hi_lt⟩
    let slotAddr := gKvAddr + BitVec.ofNat 64 (24 * i)
    have hx11_eq : rb.x11 = slotAddr + 8#64 := by
      rw [hx11]; dsimp only [slotAddr]; bv_omega
    mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hKv, hPost⟩⟩⟩⟩
    mt_apply (entails_cut (ptsToKv_focus gKvAddr (.own 1) t idx))
    mt_splitl [hKv]; (focus mt_exact hKv); mt_intro ⟨hSlot, hPut⟩
    have hc65 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x101059c#64 0xf940056d#32 :=
      codeWords_lookup 65 rfl (by decide)
    -- Step body (`0x101059c..0x10105bc`), yielding post-body state `rbMid` at `0x10105bc`
    -- with updated prefix sums at `i + 1`.
    have hTailStep : ∀ (rbMid : MachineRegs),
        rbMid.x8 = kvWeightedSumPrefix t (i + 1) →
        rbMid.x9 = BitVec.ofNat 64 (kvDistinctPrefix t (i + 1)) →
        rbMid.x10 = BitVec.ofNat 64 (kvTotalPrefix t (i + 1)) →
        rbMid.x11 = gKvAddr + 8#64 + BitVec.ofNat 64 (24 * i) →
        rbMid.x12 = BitVec.ofNat 64 (rem' + 1) →
        rbMid.x23 = rb.x23 → rbMid.x24 = rb.x24 → rbMid.sp = rb.sp →
        iprop(codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
              regsOwnAt tid rbMid ∗ ptsToKv gKvAddr (.own 1) t ∗
              (∀ rb' : MachineRegs,
                ⌜rb'.x8 = kvWeightedSum t ∧
                  rb'.x9 = BitVec.ofNat 64 (kvDistinct t) ∧
                  rb'.x10 = BitVec.ofNat 64 (kvTotal t) ∧
                  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.sp = rb.sp⌝ -∗
                regsOwnAt tid rb' -∗ ptsToKv gKvAddr (.own 1) t -∗
                wpStop Program.pureMem stop tid ⊤ 0x10105c8#64)) ⊢
          wpStop Program.pureMem stop tid ⊤ 0x10105bc#64 := by
      intro rbMid h8m h9m h10m h11m h12m h23m h24m hspm
      mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hK, hP0⟩⟩⟩⟩
      have hc73 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105bc#64 0xf100058c#32 :=
        codeWords_lookup 73 rfl (by decide)
      have hc74 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105c0#64 0x9100616b#32 :=
        codeWords_lookup 74 rfl (by decide)
      mt_apply (entails_cut hc73); mt_splitl []; (focus mt_exact hC); mt_intro #hW73
      mt_apply (entails_cut hc74); mt_splitl []; (focus mt_exact hC); mt_intro #hW74
      mt_step using (ev_subs_x12_1 _ _)
      rw [show (0x10105bc#64 : BitVec 64) + 4#64 = 0x10105c0#64 by decide]
      mt_step using (ev_add_x11_24 _ _)
      let rb73 := { rbMid.writeReg64 .x12 (rbMid.readReg64 .x12 - 1#64) with
        pstate := (AsmCore.AddWithCarry64 (rbMid.readReg64 .x12) (~~~1#64) true).2 }
      let rb74 := rb73.writeReg64 .x11 (rb73.readReg64 .x11 + 24#64)
      have hm12 : rbMid.readReg64 .x12 = BitVec.ofNat 64 (rem' + 1) := by
        simp [MachineRegs.readReg64, MachineRegs.readGpr, h12m]
      have hc75 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105c4#64 0x54fffec1#32 :=
        codeWords_lookup 75 rfl (by decide)
      mt_apply (entails_cut hc75); mt_splitl []; (focus mt_exact hC); mt_intro #hW75
      rw [show (0x10105c0#64 : BitVec 64) + 4#64 = 0x10105c4#64 by decide]
      cases rem' with
      | zero =>
        have hiFull : i + 1 = kvCap := by omega
        have hcond75 : ConditionHolds .NE rb74.pstate = false := by
          change ConditionHolds .NE (AsmCore.AddWithCarry64 (rbMid.readReg64 .x12) (~~~1#64) true).2 = false
          rw [hm12]; decide
        have he75 : evalPureWord? 0x10105c4#64 0x54fffec1#32 rb74 = some (0x10105c8#64, rb74) :=
          evalPureWord?_of_dec (inst := .bCond .NE (0x101059c#64 - 0x10105c4#64)) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, hcond75])
        mt_step using he75
        have hDone : rb74.x8 = kvWeightedSum t ∧ rb74.x9 = BitVec.ofNat 64 (kvDistinct t) ∧
            rb74.x10 = BitVec.ofNat 64 (kvTotal t) ∧
            rb74.x23 = rb.x23 ∧ rb74.x24 = rb.x24 ∧ rb74.sp = rb.sp := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h8m, hiFull, kvWeightedSumPrefix_full]
          · simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h9m, hiFull, kvDistinctPrefix_full]
          · simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h10m, hiFull, kvTotalPrefix_full]
          · simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h23m]
          · simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h24m]
          · simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, hspm]
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hDone))
        mt_splitl []; (focus mt_frame); mt_intro hPd
        mt_specialize hP0 with %rb74 hPd hR hK
        mt_exact hP0
      | succ rem'' =>
        obtain ⟨hsub_eq, hsub_nz⟩ := sub_one_nz_gen (rem := rem'' + 1) (by omega) (by unfold kvCap at hsum; omega)
        have hcond75 : ConditionHolds .NE rb74.pstate = true := by
          change ConditionHolds .NE (AsmCore.AddWithCarry64 (rbMid.readReg64 .x12) (~~~1#64) true).2 = true
          rw [hm12, AtomSep.conditionHolds_NE_sub64]; exact hsub_nz
        have he75 : evalPureWord? 0x10105c4#64 0x54fffec1#32 rb74 = some (0x101059c#64, rb74) :=
          evalPureWord?_of_dec (inst := .bCond .NE (0x101059c#64 - 0x10105c4#64)) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, hcond75])
        mt_step using he75
        have hNextAddr : gKvAddr + 8#64 + BitVec.ofNat 64 (24 * i) + 24#64 =
            gKvAddr + 8#64 + BitVec.ofNat 64 (24 * (i + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; bv_omega
        mt_apply (ih (i + 1) rb74 (by omega) (by omega)
          (by simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h8m])
          (by simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h9m])
          (by simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h10m])
          (by simp [rb74, rb73, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, h11m, hNextAddr])
          (by simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, hm12, hsub_eq]))
        mt_splitl []; (focus mt_exact hC)
        mt_splitl []; (focus mt_exact hE)
        mt_splitl [hR]; (focus mt_exact hR)
        mt_splitl [hK]; (focus mt_exact hK)
        mt_intro %rb' %hRes hR' hK'
        have hRes' : rb'.x8 = kvWeightedSum t ∧ rb'.x9 = BitVec.ofNat 64 (kvDistinct t) ∧
            rb'.x10 = BitVec.ofNat 64 (kvTotal t) ∧
            rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.sp = rb.sp := by
          rcases hRes with ⟨a, b, c, d, e, f⟩
          refine ⟨a, b, c, ?_, ?_, ?_⟩
          · rw [d]; simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h23m]
          · rw [e]; simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, h24m]
          · rw [f]; simp [rb74, rb73, MachineRegs.writeReg64, MachineRegs.writeGpr, hspm]
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hRes'))
        mt_splitl []; (focus mt_frame); mt_intro hPd
        mt_specialize hP0 with %rb' hPd hR' hK'
        mt_exact hP0
    cases hslot : t idx with
    | none =>
      have hSlotDef : ptsToKvSlot (Extra := Extra) (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) none ⊢
          iprop(∃ k0 v0 : BitVec 64, ptsTo64 slotAddr (.own 1) k0 ∗ ptsTo64 (slotAddr + 8#64) (.own 1) v0 ∗
            ptsTo64 (slotAddr + 16#64) (.own 1) 0#64) := by
        rw [ptsToKvSlot_none]
      mt_apply (entails_cut hSlotDef); mt_splitl [hSlot]; (focus mt_exact hSlot)
      mt_intro ⟨%k0, ⟨%v0, ⟨hK0, ⟨hV0, hU0⟩⟩⟩⟩
      mt_apply (wpStop_ldr64_offset (pc := 0x101059c#64) (ea := slotAddr + 16#64) (off := 8#64)
        (word := 0xf940056d#32) (v := 0#64) (rn := .x11) (rt := .x13) (dq := .own 1) (rb := rb)
        (by decide) (by decide) (by intro h; cases h)
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx11_eq]; bv_omega))
      mt_splitl []; (focus (mt_apply hc65; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hU0]; (focus mt_exact hU0)
      mt_intro hRegs hU0
      have hPackSlot : iprop(ptsTo64 (Extra := Extra) slotAddr (.own 1) k0 ∗
          ptsTo64 (slotAddr + 8#64) (.own 1) v0 ∗ ptsTo64 (slotAddr + 16#64) (.own 1) 0#64) ⊢
          ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) none := by
        rw [ptsToKvSlot_none]
        mt_start as ⟨h1, ⟨h2, h3⟩⟩; mt_exists k0, v0; mt_frame
      mt_apply (entails_cut hPackSlot); mt_splitl [hK0, hV0, hU0]; (focus mt_frame); mt_intro hSlot'
      mt_specialize hPut with hSlot'
      have hc66 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105a0#64 0xb40000ed#32 :=
        codeWords_lookup 66 rfl (by decide)
      mt_apply (entails_cut hc66); mt_splitl []; (focus mt_exact hCode); mt_intro #hW66
      rw [show (0x101059c#64 : BitVec 64) + 4#64 = 0x10105a0#64 by decide]
      mt_step using (ev_cbz_x13_scan_taken _ (by simp [MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr]))
      let rbMid := rb.writeReg64 .x13 0#64
      mt_apply (hTailStep rbMid
        (by rw [kvWeightedSumPrefix_succ t hi_lt]; change _ = _ + (t idx).elim _ _ ; rw [hslot]; simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr, hx8])
        (by rw [kvDistinctPrefix_succ t hi_lt]; change _ = BitVec.ofNat 64 (_ + (t idx).elim _ _); rw [hslot]; simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr, hx9])
        (by rw [kvTotalPrefix_succ t hi_lt]; change _ = BitVec.ofNat 64 (_ + (t idx).elim _ _); rw [hslot]; simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr, hx10])
        (by simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr, hx11])
        (by simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr, hx12])
        (by simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr])
        (by simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr])
        (by simp [rbMid, MachineRegs.writeReg64, MachineRegs.writeGpr]))
      mt_frame
    | some p =>
      rcases p with ⟨k', c⟩
      have hc_pos : 0 < c := hpos idx k' c hslot
      have hc_le : c ≤ 16384 := Nat.le_trans (kvSlot_val_le_kvTotal t idx hslot) htot_le
      have hc_nz : BitVec.ofNat 64 c ≠ 0#64 := bv64_ofNat_ne_zero' hc_pos (by omega)
      have hSlotDef : ptsToKvSlot (Extra := Extra) (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) (some (k', c)) ⊢
          iprop(ptsTo64 slotAddr (.own 1) k' ∗ ptsTo64 (slotAddr + 8#64) (.own 1) (BitVec.ofNat 64 c) ∗
            ptsTo64 (slotAddr + 16#64) (.own 1) 1#64) := by
        rw [ptsToKvSlot_some]
      mt_apply (entails_cut hSlotDef); mt_splitl [hSlot]; (focus mt_exact hSlot)
      mt_intro ⟨hK0, ⟨hV0, hU0⟩⟩
      -- 65: `ldr x13, [x11, #8]` -> 1
      mt_apply (wpStop_ldr64_offset (pc := 0x101059c#64) (ea := slotAddr + 16#64) (off := 8#64)
        (word := 0xf940056d#32) (v := 1#64) (rn := .x11) (rt := .x13) (dq := .own 1) (rb := rb)
        (by decide) (by decide) (by intro h; cases h)
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx11_eq]; bv_omega))
      mt_splitl []; (focus (mt_apply hc65; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hU0]; (focus mt_exact hU0)
      mt_intro hRegs hU0
      -- 66: `cbz x13, 0x10105bc` (not taken)
      have hc66 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105a0#64 0xb40000ed#32 :=
        codeWords_lookup 66 rfl (by decide)
      mt_apply (entails_cut hc66); mt_splitl []; (focus mt_exact hCode); mt_intro #hW66
      rw [show (0x101059c#64 : BitVec 64) + 4#64 = 0x10105a0#64 by decide]
      mt_step using (ev_cbz_x13_scan_notTaken _ (by simp [MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr]))
      let rb66 := rb.writeReg64 .x13 1#64
      -- 67: `ldr x13, [x11]` -> `BitVec.ofNat 64 c`
      have hc67 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105a4#64 0xf940016d#32 :=
        codeWords_lookup 67 rfl (by decide)
      mt_apply (wpStop_ldr64_offset (pc := 0x10105a4#64) (ea := slotAddr + 8#64) (off := 0#64)
        (word := 0xf940016d#32) (v := BitVec.ofNat 64 c) (rn := .x11) (rt := .x13) (dq := .own 1) (rb := rb66)
        (by decide) (by decide) (by intro h; cases h)
        (by simp [rb66, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hx11_eq]))
      mt_splitl []; (focus (mt_apply hc67; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hV0]; (focus mt_exact hV0)
      mt_intro hRegs hV0
      -- 68: `cbz x13, 0x1010620` (not taken since `c > 0`)
      have hc68 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105a8#64 0xb40003cd#32 :=
        codeWords_lookup 68 rfl (by decide)
      mt_apply (entails_cut hc68); mt_splitl []; (focus mt_exact hCode); mt_intro #hW68
      rw [show (0x10105a4#64 : BitVec 64) + 4#64 = 0x10105a8#64 by decide]
      mt_step using (ev_cbz_x13_val_notTaken _ (by
        simpa [MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr] using hc_nz))
      let rb68 := rb66.writeReg64 .x13 (BitVec.ofNat 64 c)
      -- 69: `ldur x14, [x11, #-8]` -> `k'`
      have hc69 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105ac#64 0xf85f816e#32 :=
        codeWords_lookup 69 rfl (by decide)
      mt_apply (wpStop_ldr64_unscaled (pc := 0x10105ac#64) (ea := slotAddr) (off := -8#64)
        (word := 0xf85f816e#32) (v := k') (rn := .x11) (rt := .x14) (dq := .own 1) (rb := rb68)
        (by decide) (by decide) (by intro h; cases h)
        (by simp [rb68, rb66, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr, hx11_eq]; bv_omega))
      mt_splitl []; (focus (mt_apply hc69; mt_exact hCode))
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hK0]; (focus mt_exact hK0)
      mt_intro hRegs hK0
      have hPackSlot : iprop(ptsTo64 (Extra := Extra) slotAddr (.own 1) k' ∗
          ptsTo64 (slotAddr + 8#64) (.own 1) (BitVec.ofNat 64 c) ∗
          ptsTo64 (slotAddr + 16#64) (.own 1) 1#64) ⊢
          ptsToKvSlot (gKvAddr + BitVec.ofNat 64 (24 * idx.val)) (.own 1) (some (k', c)) := by
        rw [ptsToKvSlot_some]
      mt_apply (entails_cut hPackSlot); mt_splitl [hK0, hV0, hU0]; (focus mt_frame); mt_intro hSlot'
      mt_specialize hPut with hSlot'
      -- 70..72: `add x10, x13, x10; add x9, x9, #1; madd x8, x14, x13, x8`
      have hc70 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105b0#64 0x8b0a01aa#32 :=
        codeWords_lookup 70 rfl (by decide)
      have hc71 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105b4#64 0x91000529#32 :=
        codeWords_lookup 71 rfl (by decide)
      have hc72 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105b8#64 0x9b0d21c8#32 :=
        codeWords_lookup 72 rfl (by decide)
      mt_apply (entails_cut hc70); mt_splitl []; (focus mt_exact hCode); mt_intro #hW70
      mt_apply (entails_cut hc71); mt_splitl []; (focus mt_exact hCode); mt_intro #hW71
      mt_apply (entails_cut hc72); mt_splitl []; (focus mt_exact hCode); mt_intro #hW72
      rw [show (0x10105ac#64 : BitVec 64) + 4#64 = 0x10105b0#64 by decide]
      mt_step using (ev_add_x10_x13_x10 _ _)
      rw [show (0x10105b0#64 : BitVec 64) + 4#64 = 0x10105b4#64 by decide]
      mt_step using (ev_add_x9_1 _ _)
      rw [show (0x10105b4#64 : BitVec 64) + 4#64 = 0x10105b8#64 by decide]
      mt_step using (ev_madd_x8_x14_x13_x8 _ _)
      rw [show (0x10105b8#64 : BitVec 64) + 4#64 = 0x10105bc#64 by decide]
      let rb69 := rb68.writeReg64 .x14 k'
      let rb70 := rb69.writeReg64 .x10 (rb69.readReg64 .x13 + rb69.readReg64 .x10)
      let rb71 := rb70.writeReg64 .x9 (rb70.readReg64 .x9 + 1#64)
      let rbMid := rb71.writeReg64 .x8 (rb71.readReg64 .x8 + rb71.readReg64 .x14 * rb71.readReg64 .x13)
      mt_apply (hTailStep rbMid
        (by
          rw [kvWeightedSumPrefix_succ t hi_lt]; change _ = _ + (t idx).elim _ _; rw [hslot]
          reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66, hx8]; rfl)
        (by
          rw [kvDistinctPrefix_succ t hi_lt]; change _ = BitVec.ofNat 64 (_ + (t idx).elim _ _); rw [hslot]
          reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66, hx9, BitVec.ofNat_add]; rfl)
        (by
          rw [kvTotalPrefix_succ t hi_lt]; change _ = BitVec.ofNat 64 (_ + (t idx).elim _ _); rw [hslot]
          reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66, hx10, BitVec.ofNat_add]; exact BitVec.add_comm _ _)
        (by reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66, hx11])
        (by reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66, hx12])
        (by reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66])
        (by reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66])
        (by reg_proj [rbMid, rb71, rb70, rb69, rb68, rb66]))
      mt_frame

/-! ## 5. Loop 3: Verify Every Inserted Key (`0x10105e8`, 5 insns) -/

/-- Verifies `kv_get_locked(g_keys[i]) != 0` for every `i ∈ [0, n)`. -/
public theorem c_main_verify_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {keys : List (BitVec 64)} {n : Nat} {t : KvTable}
    (hn_le : n ≤ 16384)
    (htot_le : kvTotal t ≤ 16384)
    (hall : ∀ j < n, 0 < kvGet t (keys.getD j 0#64)) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      1 ≤ rem → i + rem = n →
      rb.x19 = gKeysAddr + BitVec.ofNat 64 (8 * i) →
      rb.x23 = BitVec.ofNat 64 rem →
      iprop(codeWords (Extra := Extra) kvGetLockedPc kvGetLockedWords ∗
            codeWords (Extra := Extra) cMainPc cMainWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ ptsToKv gKvAddr (.own 1) t ∗
            bigSepRange i rem (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)) ∗
            (∀ rb' : MachineRegs, ⌜rb'.sp = rb.sp⌝ -∗
              regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ 0x10105fc#64)) ⊢
        wpStop Program.pureMem stop tid ⊤ 0x10105e8#64 := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro i rb _ hsum hx19 hx23
    mt_start as ⟨#hGetCode, ⟨#hCode, ⟨#hEr, ⟨hRegs, ⟨hKv, ⟨hKeys, hPost⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (entails_of_eq (bigSepRange_succ (Extra := Extra) i rem'
      (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)))))
    mt_splitl [hKeys]; (focus mt_exact hKeys); mt_intro ⟨hKeyI, hKeysTail⟩
    -- 84 (`0x10105e8`): `ldr x0, [x19], #8`
    have hc84 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105e8#64 0xf8408660#32 :=
      codeWords_lookup 84 rfl (by decide)
    mt_apply (wpStop_ldr64_postIdx (pc := 0x10105e8#64) (ea := gKeysAddr + BitVec.ofNat 64 (8 * i)) (off := 8#64)
      (word := 0xf8408660#32) (v := keys.getD i 0#64) (rn := .x19) (rt := .x0) (dq := .own 1) (rb := rb)
      (by decide) (by decide) (by intro h; cases h)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx19]))
    mt_splitl []; (focus (mt_apply hc84; mt_exact hCode))
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hKeyI]; (focus mt_exact hKeyI)
    mt_intro hRegs _
    -- 85 (`0x10105ec`): `bl kv_get_locked`
    have hc85 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105ec#64 0x97ffff74#32 :=
      codeWords_lookup 85 rfl (by decide)
    mt_apply (entails_cut hc85); mt_splitl []; (focus mt_exact hCode); mt_intro #hW85
    rw [show (0x10105e8#64 : BitVec 64) + 4#64 = 0x10105ec#64 by decide]
    mt_step using (ev_bl_kv_get_main _)
    let rbCall := ((rb.writeReg64 .x0 (keys.getD i 0#64)).writeReg64 .x19
      (gKeysAddr + BitVec.ofNat 64 (8 * i) + 8#64)).writeReg64 .x30 0x10105f0#64
    mt_apply (kv_get_locked_spec (t := t) (dq := .own 1) (k := keys.getD i 0#64) (rb := rbCall)
      (by simp [rbCall, MachineRegs.writeReg64, MachineRegs.writeGpr]))
    mt_splitl []; (focus mt_exact hGetCode)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hKv]; (focus mt_exact hKv)
    mt_intro %rb1 %hRes1 hRegs hKv
    rcases hRes1 with ⟨hcal1, hx0_1⟩
    have hpc1 : rbCall.x30 = 0x10105f0#64 := by simp [rbCall, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [hpc1]
    have hget_pos : 0 < kvGet t (keys.getD i 0#64) := hall i (by omega)
    have hget_le : kvGet t (keys.getD i 0#64) ≤ 16384 := Nat.le_trans (kvGet_le_kvTotal' t _) htot_le
    have hget_nz : rb1.readReg64 .x0 ≠ 0#64 := by
      simp only [MachineRegs.readReg64, MachineRegs.readGpr, hx0_1]
      exact bv64_ofNat_ne_zero' hget_pos (by omega)
    -- 86 (`0x10105f0`): `cbz x0, 0x1010614` (not taken!)
    have hc86 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105f0#64 0xb4000120#32 :=
      codeWords_lookup 86 rfl (by decide)
    have hc87 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105f4#64 0xf10006f7#32 :=
      codeWords_lookup 87 rfl (by decide)
    mt_apply (entails_cut hc86); mt_splitl []; (focus mt_exact hCode); mt_intro #hW86
    mt_apply (entails_cut hc87); mt_splitl []; (focus mt_exact hCode); mt_intro #hW87
    mt_step using (ev_cbz_x0_verify_notTaken rb1 hget_nz)
    -- 87 (`0x10105f4`): `subs x23, x23, #1`
    mt_step using (ev_subs_x23_1 _ _)
    let rb87 := { rb1.writeReg64 .x23 (rb1.readReg64 .x23 - 1#64) with
      pstate := (AsmCore.AddWithCarry64 (rb1.readReg64 .x23) (~~~1#64) true).2 }
    have hrb1_x19 : rb1.x19 = gKeysAddr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hcal1.1]; simp [rbCall, MachineRegs.writeReg64, MachineRegs.writeGpr]
      rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; bv_omega
    have hrb1_x23 : rb1.readReg64 .x23 = BitVec.ofNat 64 (rem' + 1) := by
      simp only [MachineRegs.readReg64, MachineRegs.readGpr]
      rw [hcal1.2.2.2.2.1]; simp [rbCall, MachineRegs.writeReg64, MachineRegs.writeGpr, hx23]
    have hrb1_sp : rb1.sp = rb.sp := by
      rw [hcal1.sp_eq]; simp [rbCall, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hc88 : codeWords (Extra := Extra) cMainPc cMainWords ⊢ codeWord 0x10105f8#64 0x54ffff81#32 :=
      codeWords_lookup 88 rfl (by decide)
    mt_apply (entails_cut hc88); mt_splitl []; (focus mt_exact hCode); mt_intro #hW88
    rw [show (0x10105f4#64 : BitVec 64) + 4#64 = 0x10105f8#64 by decide]
    cases rem' with
    | zero =>
      have hcond88 : ConditionHolds .NE rb87.pstate = false := by
        change ConditionHolds .NE (AsmCore.AddWithCarry64 (rb1.readReg64 .x23) (~~~1#64) true).2 = false
        rw [hrb1_x23]; decide
      have he88 : evalPureWord? 0x10105f8#64 0x54ffff81#32 rb87 = some (0x10105fc#64, rb87) :=
        evalPureWord?_of_dec (inst := .bCond .NE (0x10105e8#64 - 0x10105f8#64)) (by decide) (by decide)
          (by simp [AtomSep.evalPureInstr?, hcond88])
      mt_step using he88
      have hspEnd : rb87.sp = rb.sp := by
        simp [rb87, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb1_sp]
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hspEnd))
      mt_splitl []; (focus mt_frame); mt_intro hP
      mt_specialize hPost with %rb87 hP hRegs
      mt_exact hPost
    | succ rem'' =>
      obtain ⟨hsub_eq, hsub_nz⟩ := sub_one_nz_gen (rem := rem'' + 1) (by omega) (by omega)
      have hcond88 : ConditionHolds .NE rb87.pstate = true := by
        change ConditionHolds .NE (AsmCore.AddWithCarry64 (rb1.readReg64 .x23) (~~~1#64) true).2 = true
        rw [hrb1_x23, AtomSep.conditionHolds_NE_sub64]; exact hsub_nz
      have he88 : evalPureWord? 0x10105f8#64 0x54ffff81#32 rb87 = some (0x10105e8#64, rb87) :=
        evalPureWord?_of_dec (inst := .bCond .NE (0x10105e8#64 - 0x10105f8#64)) (by decide) (by decide)
          (by simp [AtomSep.evalPureInstr?, hcond88])
      mt_step using he88
      mt_apply (ih (i + 1) rb87 (by omega) (by omega)
        (by simp [rb87, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb1_x19])
        (by simp [rb87, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb1_x23, hsub_eq]))
      mt_splitl []; (focus mt_exact hGetCode)
      mt_splitl []; (focus mt_exact hCode)
      mt_splitl []; (focus mt_exact hEr)
      mt_splitl [hRegs]; (focus mt_exact hRegs)
      mt_splitl [hKv]; (focus mt_exact hKv)
      mt_splitl [hKeysTail]; (focus mt_exact hKeysTail)
      mt_intro %rb' %hsp' hRegs'
      have hspAll : rb'.sp = rb.sp := by
        rw [hsp']; simp [rb87, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb1_sp]
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hspAll))
      mt_splitl []; (focus mt_frame); mt_intro hP
      mt_specialize hPost with %rb' hP hRegs'
      mt_exact hPost

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
