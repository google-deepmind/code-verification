/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvGhost

import ProofLib.Arm64.Concurrent.Lib
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvSteps
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.BV.Bitfield
import CaseStudies.MiniThreadRT.Proofs.Pure.Models
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvTable
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvWorker
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvMainLoops
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! # `mutex_kv` Parametric `c_main` Specification

Parametric Iris-ARM64 proof for `c_main()` at `0x1010498` (104 insns),
parameterized strictly over the abstract `MiniThreadRTIface MutexKvExtra mutexKvAddrs`
interface (zero dependence on `Proofs.Runtime.Impl`).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open Iris Iris.BI AtomSep AtomSep.MtIris
open AtomSep (MachineRegs fragStdin fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib
open AsmCore AsmCore.Process Arm64 Arm64.Process
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Pure Helpers, Direct Stepping Macros, & Single-Instruction Evaluators -/

private theorem bv64_add_const (a b c d : BitVec 64) (h : b + c = d) :
    (a + b) + c = a + d := by
  rw [BitVec.add_assoc, h]

private theorem bv64_add_mul_step (base : BitVec 64) (stride k : Nat) :
    base + BitVec.ofNat 64 (stride * k) + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

private theorem bv64_sub_mul_step (base : BitVec 64) (stride k : Nat) :
    base + BitVec.ofNat 64 (stride * (k + 1)) - BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * k) := by
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem mod16_sub_const {sp0 : BitVec 64} (h : sp0.toNat % 16 = 0)
    (k : BitVec 64) (hk : k.toNat % 16 = 0) :
    (sp0 - k).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

private theorem wpStop_cw_pure_lc
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' pcNext : BitVec 64}
    {word : BitVec 32} {rb rb' : MachineRegs}
    (idx : Nat)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hw : cMainWords[idx]? = some word := by rfl)
    (hpc : cMainPc + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc' = pcNext := by rfl) :
    iprop(codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor MutexKvExtra) -∗ regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hnext
  refine wpStop_step_run_lc
    (R := iprop((£ 1 : MtIPropFor MutexKvExtra) -∗ regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pc'))
    (wpOneStep_evalPureWord (Extra := MutexKvExtra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (E := E) (pc := pc) (pc' := pc') (word := word) (rb := rb) (rb' := rb') halign heval)
    ?_ ?_
  · mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩
    mt_splitl [hR]
    · mt_splitl []; · mt_apply (codeWords_lookup idx hw hpc.symm); mt_exact hC
      mt_splitl [hR]; · mt_exact hR
      mt_exact hE
    mt_exact hK
  · mt_start as ⟨hLc, ⟨hR', hK⟩⟩
    mt_specialize hK with hLc hR'; mt_exact hK

private theorem wpStop_cw_pure
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' pcNext : BitVec 64}
    {word : BitVec 32} {rb rb' : MachineRegs}
    (idx : Nat)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hw : cMainWords[idx]? = some word := by rfl)
    (hpc : cMainPc + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc' = pcNext := by rfl) :
    iprop(codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩
  mt_apply (wpStop_cw_pure_lc (pcNext := pcNext) idx heval hw hpc halign hnext)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hE
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR'
  mt_specialize hK with hR'; mt_exact hK

private theorem wpStop_cw_stp64_offset
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {ea ea2 : BitVec 64}
    (idx : Nat) (pc pcNext : BitVec 64) (word : BitVec 32)
    (rn rt1 rt2 : Reg) (off : BitVec 64)
    {old1 old2 : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea)
    (hea2 : ea + 8#64 = ea2)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hw : cMainWords[idx]? = some word := by rfl)
    (hpc : cMainPc + BitVec.ofNat 64 (4 * idx) = pc := by rfl)
    (halign : pc.toNat % 4 = 0 := by rfl)
    (hnext : pc + 4#64 = pcNext := by rfl) :
    iprop(codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 ea2 (.own 1) old2 ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 ea2 (.own 1) (rb.readReg64 rt2) -∗
            wpStop Program.pureMem stop tid E pcNext)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hea2; subst hnext
  mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨h1, ⟨h2, hK⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_stp64_offset (Extra := MutexKvExtra) (pc := pc) (ea := ea) (off := off)
    (word := word) (old1 := old1) (old2 := old2) (rn := rn) (rt1 := rt1) (rt2 := rt2)
    (rb := rb) (r := r) halign hdec hsp hea)
  mt_splitl []; · mt_apply (codeWords_lookup idx hw hpc.symm); mt_exact hC
  mt_splitl []; · mt_exact hE
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_exact hK

local macro "mkv_pure" hMC:ident hEr:ident hR:ident idx:term:max pcNext:term:max hev:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    mt_apply (wpStop_cw_pure (pcNext := $pcNext) $idx $hev)
    mt_splitl []; · mt_exact $hMC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

local macro "mkv_pure_lc" hMC:ident hEr:ident hR:ident hLc:ident idx:term:max pcNext:term:max hev:term:max : tactic => do
  let hRPat ← `(mtPat| $hR:ident)
  let hLcPat ← `(mtPat| $hLc:ident)
  `(tactic| (
    mt_apply (wpStop_cw_pure_lc (pcNext := $pcNext) $idx $hev)
    mt_splitl []; · mt_exact $hMC
    mt_splitl []; · mt_exact $hEr
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hLcPat $hRPat))

private theorem bigSepFin_eq_bigSepRange {Extra : Nat → Iris.GFunctor}
    (f : Nat → MtIPropFor Extra) :
    ∀ (lo m : Nat),
      bigSepFin m (fun i => f (lo + i.val)) ⊣⊢ bigSepRange lo m f
  | _, 0 => by simp [bigSepFin_zero, bigSepRange_zero]
  | lo, m + 1 => by
    rw [bigSepFin_succ, bigSepRange_succ]
    have h0 : lo + (0 : Fin (m + 1)).val = lo := Nat.add_zero lo
    rw [h0]
    refine BI.sep_congr .rfl ?_
    have h1 : (fun i : Fin m => f (lo + i.succ.val)) = (fun i : Fin m => f (lo + 1 + i.val)) := by
      funext i; congr 1; simp [Fin.val_succ]; omega
    rw [h1]
    exact bigSepFin_eq_bigSepRange f (lo + 1) m

private theorem bigSepFin_eq_bigSepRange0 {Extra : Nat → Iris.GFunctor}
    (m : Nat) (f : Nat → MtIPropFor Extra) :
    bigSepFin m (fun i => f i.val) ⊣⊢ bigSepRange 0 m f := by
  simpa using bigSepFin_eq_bigSepRange f 0 m

private theorem bv64_udiv_ofNat {a b : Nat} (ha : a < 2 ^ 64) (_hb_pos : 0 < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a) / (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hlt : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  rw [Nat.mod_eq_of_lt hlt]

private theorem sub_one_nz_w {rem : Nat} (hpos : 0 < rem) (hle : rem + 1 ≤ 4) :
    BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem ∧
    (BitVec.ofNat 64 (rem + 1) != 1#64) = true := by
  have heq : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
  refine ⟨heq, bne_iff_ne.mpr fun h => ?_⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by rfl,
    Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64)] at this
  omega

private theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs}
    (hdec : Arm64.decode word = some inst) (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc word rb = some (pc', rb') := by
  simp [evalPureWord?, hdec, hpure, heval]

private theorem ev_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) (by decide) (by rfl)

private theorem ev_adr_x0_gData (rb : MachineRegs) :
    evalPureWord? 0x10104a0#64 0x10780d40#32 rb = some (0x10104a4#64, rb.writeReg64 .x0 gDataAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x0 (gDataAddr - 0x10104a0#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gDataAddr])

private theorem ev_mov_w1_65536 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52a00021#32 rb = some (pc + 4#64, rb.writeReg64 .x1 65536#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x1 1#16 16) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_bl_read_stdin (rb : MachineRegs) :
    evalPureWord? 0x10104b8#64 0x97ffff60#32 rb = some (readStdinPc, rb.writeReg64 .x30 0x10104bc#64) :=
  evalPureWord?_of_dec (inst := .bl (readStdinPc - 0x10104b8#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, readStdinPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_lsr_x23_x0_2 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd342fc17#32 rb = some (pc + 4#64, rb.writeReg64 .x23 (rb.readReg64 .x0 >>> (2 : Nat))) :=
  evalPureWord?_of_dec (inst := .bitfield .W64 .UBFM .x23 .x0 2 63) (by decide) (by decide)
    (by
      simp only [AtomSep.evalPureInstr?, AtomSep.evalBitfieldPure,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64]
      rw [AtomSep.BV.evalBitfield_W64_UBFM_lsr _ _ 2 (by omega)])

private theorem ev_cbz_x23_taken (rb : MachineRegs) (h0 : rb.readReg64 .x23 = 0#64) :
    evalPureWord? 0x10104c0#64 0xb40009f7#32 rb = some (0x10105fc#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x23 0x13c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, h0])

private theorem ev_cbz_x23_notTaken (rb : MachineRegs) (hne : rb.readReg64 .x23 ≠ 0#64) :
    evalPureWord? 0x10104c0#64 0xb40009f7#32 rb = some (0x10104c4#64, rb) :=
  evalPureWord?_of_dec (inst := .cbz .W64 false .x23 0x13c#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, MachineRegs.readReg, hne])

private theorem ev_mov_x20_x0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003f4#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x0)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_mov_x24_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f8#32 rb = some (pc + 4#64, rb.writeReg64 .x24 0#64) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x24 .xzr .xzr .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_adr_x8_gData (rb : MachineRegs) :
    evalPureWord? 0x10104d0#64 0x10780bc8#32 rb = some (0x10104d4#64, rb.writeReg64 .x8 gDataAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x8 (gDataAddr - 0x10104d0#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gDataAddr])

private theorem ev_adr_x9_gKeys (rb : MachineRegs) :
    evalPureWord? 0x10104d8#64 0x10680b49#32 rb = some (0x10104dc#64, rb.writeReg64 .x9 gKeysAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x9 (gKeysAddr - 0x10104d8#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKeysAddr])

private theorem ev_mov_x10_x23 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1703ea#32 rb = some (pc + 4#64, rb.writeReg64 .x10 (rb.readReg64 .x23)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x10 .xzr .x23 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_adr_x0_gKvMu (rb : MachineRegs) :
    evalPureWord? 0x10104f8#64 0x10780a40#32 rb = some (0x10104fc#64, rb.writeReg64 .x0 gKvMuAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x0 (gKvMuAddr - 0x10104f8#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKvMuAddr])

private theorem ev_bl_mutex_init (rb : MachineRegs) :
    evalPureWord? 0x10104fc#64 0x97ffff62#32 rb = some (mtMutexInitPc, rb.writeReg64 .x30 0x1010500#64) :=
  evalPureWord?_of_dec (inst := .bl (mtMutexInitPc - 0x10104fc#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtMutexInitPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_adr_x19_gWg (rb : MachineRegs) :
    evalPureWord? 0x1010504#64 0x10780a13#32 rb = some (0x1010508#64, rb.writeReg64 .x19 gWgAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x19 (gWgAddr - 0x1010504#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gWgAddr])

private theorem ev_mov_x0_x19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1303e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x19)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_bl_wg_init (rb : MachineRegs) :
    evalPureWord? 0x101050c#64 0x97ffff66#32 rb = some (mtWgInitPc, rb.writeReg64 .x30 0x1010510#64) :=
  evalPureWord?_of_dec (inst := .bl (mtWgInitPc - 0x101050c#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtWgInitPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_cmp_x20_16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf100429f#32 rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x20) (~~~16#64) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .SUBS .xzr .x20 16#12 false) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, 
        MachineRegs.readReg, MachineRegs.readReg64]
      cases rb; rfl)

private theorem ev_mov_w8_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800088#32 rb = some (pc + 4#64, rb.writeReg64 .x8 4#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x8 4#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_mov_x25_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03f9#32 rb = some (pc + 4#64, rb.writeReg64 .x25 0#64) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x25 .xzr .xzr .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_csel_x26_lo (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9a8832fa#32 rb =
      some (pc + 4#64, rb.writeReg64 .x26 (if ConditionHolds .CC rb.pstate then rb.readReg64 .x23 else rb.readReg64 .x8)) :=
  evalPureWord?_of_dec (inst := .condSelect .W64 .CSEL .x26 .x23 .x8 .CC) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_adrp_x20_args (rb : MachineRegs) :
    evalPureWord? 0x1010520#64 0x90000814#32 rb = some (0x1010524#64, rb.writeReg64 .x20 0x1110000#64) :=
  evalPureWord?_of_dec (inst := .adr true .x20 0x100000#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure])

private theorem ev_add_x20_648 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91192294#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x20 + 0x648#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x20 .x20 0x648#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_adrp_x21_stacks (rb : MachineRegs) :
    evalPureWord? 0x1010528#64 0xd0000815#32 rb = some (0x101052c#64, rb.writeReg64 .x21 0x1112000#64) :=
  evalPureWord?_of_dec (inst := .adr true .x21 0x102000#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure])

private theorem ev_add_x21_690 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x911a42b5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x21 + 0x690#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x21 .x21 0x690#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_adr_x22_worker (rb : MachineRegs) :
    evalPureWord? 0x1010534#64 0x10fff6d6#32 rb = some (0x1010538#64, rb.writeReg64 .x22 kvWorkerPc) :=
  evalPureWord?_of_dec (inst := .adr false .x22 (kvWorkerPc - 0x1010534#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, kvWorkerPc])

private theorem ev_mov_x27_x26 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1a03fb#32 rb = some (pc + 4#64, rb.writeReg64 .x27 (rb.readReg64 .x26)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x27 .xzr .x26 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_udiv_x8 (pc : BitVec 64) (rb : MachineRegs) (hnz : rb.readReg64 .x26 ≠ 0#64) :
    evalPureWord? pc 0x9ada0b28#32 rb =
      some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x25 / rb.readReg64 .x26)) :=
  evalPureWord?_of_dec (inst := .dataProc2 .W64 .UDIV .x8 .x25 .x26) (by decide) (by decide)
    (by
      have hbeq : (rb.readReg64 .x26 == 0#64) = false := beq_eq_false_iff_ne.mpr hnz
      simp [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, MachineRegs.writeReg,
        MachineRegs.writeReg64, MachineRegs.readReg, hbeq])

private theorem ev_add_x25_x23_x25 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b1902f9#32 rb =
      some (pc + 4#64, rb.writeReg64 .x25 (rb.readReg64 .x23 + rb.readReg64 .x25)) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .ADD .x25 .x23 .x25 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_mov_w1_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800021#32 rb = some (pc + 4#64, rb.writeReg64 .x1 1#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x1 1#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_udiv_x9 (pc : BitVec 64) (rb : MachineRegs) (hnz : rb.readReg64 .x26 ≠ 0#64) :
    evalPureWord? pc 0x9ada0b29#32 rb =
      some (pc + 4#64, rb.writeReg64 .x9 (rb.readReg64 .x25 / rb.readReg64 .x26)) :=
  evalPureWord?_of_dec (inst := .dataProc2 .W64 .UDIV .x9 .x25 .x26) (by decide) (by decide)
    (by
      have hbeq : (rb.readReg64 .x26 == 0#64) = false := beq_eq_false_iff_ne.mpr hnz
      simp [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, MachineRegs.writeReg,
        MachineRegs.writeReg64, MachineRegs.readReg, hbeq])

private theorem ev_bl_wg_add (rb : MachineRegs) :
    evalPureWord? 0x1010554#64 0x97ffff56#32 rb = some (mtWgAddPc, rb.writeReg64 .x30 0x1010558#64) :=
  evalPureWord?_of_dec (inst := .bl (mtWgAddPc - 0x1010554#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtWgAddPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_mov_x0_x22 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1603e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x22)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x0 .xzr .x22 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_mov_x1_x20 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e1#32 rb = some (pc + 4#64, rb.writeReg64 .x1 (rb.readReg64 .x20)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_mov_x2_x21 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1503e2#32 rb = some (pc + 4#64, rb.writeReg64 .x2 (rb.readReg64 .x21)) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x2 .xzr .x21 .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr])

private theorem ev_bl_spawn (rb : MachineRegs) :
    evalPureWord? 0x1010564#64 0x97ffff68#32 rb = some (mtSpawnPc, rb.writeReg64 .x30 0x1010568#64) :=
  evalPureWord?_of_dec (inst := .bl (mtSpawnPc - 0x1010564#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtSpawnPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_subs_x27_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xf100077b#32 rb =
      some (pc + 4#64, { rb.writeReg64 .x27 (rb.readReg64 .x27 - 1#64) with
        pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x27) (~~~1#64) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .SUBS .x27 .x27 1#12 false) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
      rfl)

private theorem ev_add_x20_16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91004294#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x20 + 16#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x20 .x20 16#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_add_x21_8192 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91400ab5#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x21 + 8192#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x21 .x21 2#12 true) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_adr_x0_gWg (rb : MachineRegs) :
    evalPureWord? 0x101057c#64 0x10780640#32 rb = some (0x1010580#64, rb.writeReg64 .x0 gWgAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x0 (gWgAddr - 0x101057c#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gWgAddr])

private theorem ev_bl_wg_wait (rb : MachineRegs) :
    evalPureWord? 0x1010580#64 0x97ffff56#32 rb = some (mtWgWaitPc, rb.writeReg64 .x30 0x1010584#64) :=
  evalPureWord?_of_dec (inst := .bl (mtWgWaitPc - 0x1010580#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, mtWgWaitPc, MachineRegs.writeReg64, MachineRegs.writeGpr])

private theorem ev_mov_x8_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03e8#32 rb = some (pc + 4#64, rb.writeReg64 .x8 0#64) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x8 .xzr .xzr .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_mov_x9_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03e9#32 rb = some (pc + 4#64, rb.writeReg64 .x9 0#64) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x9 .xzr .xzr .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_mov_x10_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03ea#32 rb = some (pc + 4#64, rb.writeReg64 .x10 0#64) :=
  evalPureWord?_of_dec (inst := .logicalShift .W64 .ORR .x10 .xzr .xzr .LSL 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_adrp_x11_kv (rb : MachineRegs) :
    evalPureWord? 0x1010590#64 0x9000008b#32 rb = some (0x1010594#64, rb.writeReg64 .x11 0x1020000#64) :=
  evalPureWord?_of_dec (inst := .adr true .x11 0x10000#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure])

private theorem ev_add_x11_648 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x9119216b#32 rb = some (pc + 4#64, rb.writeReg64 .x11 (rb.readReg64 .x11 + 0x648#64)) :=
  evalPureWord?_of_dec (inst := .addSubImm .W64 .ADD .x11 .x11 0x648#12 false) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64,
      MachineRegs.readReg, MachineRegs.readReg64])

private theorem ev_mov_w12_32768 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x5290000c#32 rb = some (pc + 4#64, rb.writeReg64 .x12 32768#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W32 .MOVZ .x12 0x8000#16 0) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg64])

private theorem ev_cmp_x10_x23 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb17015f#32 rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x10) (~~~(rb.readReg64 .x23)) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .SUBS .xzr .x10 .x23 .LSL 0) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, shiftVal, shift64,
        MachineRegs.writeReg, MachineRegs.writeReg64, 
        MachineRegs.readReg, MachineRegs.readReg64]
      cases rb; rfl)

private theorem ev_cmp_x9_x23 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb17013f#32 rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x9) (~~~(rb.readReg64 .x23)) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .SUBS .xzr .x9 .x23 .LSL 0) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, shiftVal, shift64,
        MachineRegs.writeReg, MachineRegs.writeReg64, 
        MachineRegs.readReg, MachineRegs.readReg64]
      cases rb; rfl)

private theorem ev_cmp_x8_x24 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb18011f#32 rb =
      some (pc + 4#64, { rb with pstate := (AsmCore.AddWithCarry64 (rb.readReg64 .x8) (~~~(rb.readReg64 .x24)) true).2 }) :=
  evalPureWord?_of_dec (inst := .addSubShift .W64 .SUBS .xzr .x8 .x24 .LSL 0) (by decide) (by decide)
    (by
      simp [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, shiftVal, shift64,
        MachineRegs.writeReg, MachineRegs.writeReg64, 
        MachineRegs.readReg, MachineRegs.readReg64]
      cases rb; rfl)

private theorem ev_adr_x19_gKeys (rb : MachineRegs) :
    evalPureWord? 0x10105e4#64 0x106802f3#32 rb = some (0x10105e8#64, rb.writeReg64 .x19 gKeysAddr) :=
  evalPureWord?_of_dec (inst := .adr false .x19 (gKeysAddr - 0x10105e4#64)) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, gKeysAddr])

/-! ## 2. Parametric Spawn Loop (`0x101053c`, 15 insns) -/

private theorem c_main_spawn_loop
    (rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : KvGhostHandle} {γWg : rt.WgHandle}
    {keys : List (BitVec 64)} {n workers : Nat}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hn_le : n ≤ 16384) (hw_pos : 0 < workers) (hw_le : workers ≤ n) (hw_le4 : workers ≤ 4) :
    ∀ (rem w : Nat) (rb : MachineRegs) (r : ExclRes),
      1 ≤ rem → w + rem = workers →
      rb.x19 = gWgAddr →
      rb.x20 = gArgsAddr + BitVec.ofNat 64 (16 * w) →
      rb.x21 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) →
      rb.x22 = kvWorkerPc →
      rb.x23 = BitVec.ofNat 64 n →
      rb.x25 = BitVec.ofNat 64 (w * n) →
      rb.x26 = BitVec.ofNat 64 workers →
      rb.x27 = BitVec.ofNat 64 rem →
      iprop(rt.RuntimeCode ∗
            rt.Mutex N_kv_mu gKvMuAddr (kvMutexInv γ keys n) ∗
            kvFinInv N_kv_fin γ keys n ∗
            rt.WaitGroup N_kv_wg gWgAddr γWg workers (kvWgPost γ keys n workers) ∗
            codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
            codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
            erasedTrace ∗
            (singleThread (.own 1) ∨ multiThreaded) ∗
            regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
            tpidrOwnAt mainTid dqTp tp ∗
            ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
            rt.WgAdder γWg w ∗
            bigSepRange w rem (fun j =>
              bigSepRange (kvStart n workers j) (kvStop n workers j - kvStart n workers j)
                (fun idx => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * idx)) (.own 1) (keys.getD idx 0#64) ∗
                                  setElem γ.remSet idx))) ∗
            bigSepRange w rem (fun j =>
              iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * j)) (.own 1) 0#64 ∗
                    ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * j) + 8#64) (.own 1) 0#64)) ∗
            bigSepRange w rem (fun j =>
              ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * j)) (.own 1) (List.replicate 8192 0#8)) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.sp = rb.sp⌝ -∗
              multiThreaded -∗ regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
              rt.WgAdder γWg workers -∗
              wpStop Program.pureMem stop mainTid ⊤ 0x1010578#64)) ⊢
        wpStop Program.pureMem stop mainTid ⊤ 0x101053c#64 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro w rb r _ hsum hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27
    have hw_lt : w < workers := by omega
    have hw_nz : BitVec.ofNat 64 workers ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : workers < 2 ^ 64)] at this
      omega
    mt_start as ⟨#hRT, ⟨#hMu, ⟨#hFin, ⟨#hWg, ⟨#hIncC, ⟨#hGetC, ⟨#hWC, ⟨#hMC, ⟨#hEr,
      ⟨hThr, ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hAdder, ⟨hRemAll, ⟨hArgsAll, ⟨hStksAll, hPost⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- Peel head worker `w`
    mt_apply (entails_cut (entails_of_eq (bigSepRange_succ (Extra := MutexKvExtra) w rem'
      (fun j => bigSepRange (kvStart n workers j) (kvStop n workers j - kvStart n workers j)
        (fun idx => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * idx)) (.own 1) (keys.getD idx 0#64) ∗
                          setElem γ.remSet idx))))))
    mt_splitl [hRemAll]; (focus mt_exact hRemAll); mt_intro ⟨hRemW, hRemTail⟩
    mt_apply (entails_cut (entails_of_eq (bigSepRange_succ (Extra := MutexKvExtra) w rem'
      (fun j => iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * j)) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * j) + 8#64) (.own 1) 0#64)))))
    mt_splitl [hArgsAll]; (focus mt_exact hArgsAll); mt_intro ⟨⟨hArgW0, hArgW1⟩, hArgsTail⟩
    mt_apply (entails_cut (entails_of_eq (bigSepRange_succ (Extra := MutexKvExtra) w rem'
      (fun j => ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * j)) (.own 1) (List.replicate 8192 0#8)))))
    mt_splitl [hStksAll]; (focus mt_exact hStksAll); mt_intro ⟨hStkW, hStksTail⟩
    -- 41..45: `udiv x8, x25, x26; add x25, x23, x25; mov x0, x19; mov w1, #1; udiv x9, x25, x26`
    mkv_pure hMC hEr hRegs 41 0x1010540#64 (ev_udiv_x8 0x101053c#64 rb (by simpa [MachineRegs.readReg64, MachineRegs.readGpr, hx26] using hw_nz))
    let rb41 := rb.writeReg64 .x8 (rb.readReg64 .x25 / rb.readReg64 .x26)
    mkv_pure hMC hEr hRegs 42 0x1010544#64 (ev_add_x25_x23_x25 0x1010540#64 rb41)
    let rb42 := rb41.writeReg64 .x25 (rb41.readReg64 .x23 + rb41.readReg64 .x25)
    mkv_pure hMC hEr hRegs 43 0x1010548#64 (ev_mov_x0_x19 0x1010544#64 rb42)
    let rb43 := rb42.writeReg64 .x0 (rb42.readReg64 .x19)
    mkv_pure hMC hEr hRegs 44 0x101054c#64 (ev_mov_w1_1 0x1010548#64 rb43)
    let rb44 := rb43.writeReg64 .x1 1#64
    mkv_pure hMC hEr hRegs 45 0x1010550#64 (ev_udiv_x9 0x101054c#64 rb44 (by
      rw [show rb44.readReg64 .x26 = BitVec.ofNat 64 workers by reg_proj [rb44, rb43, rb42, rb41, hx26]]
      exact hw_nz))
    let rb45 := rb44.writeReg64 .x9 (rb44.readReg64 .x25 / rb44.readReg64 .x26)
    have hwn_lt : w * n < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : w ≤ 4) hn_le) (by decide)
    have hwn1_lt : (w + 1) * n < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : w + 1 ≤ 4) hn_le) (by decide)
    have hx8_val : rb45.readReg64 .x8 = BitVec.ofNat 64 (kvStart n workers w) := by
      reg_proj [rb45, rb44, rb43, rb42, rb41, hx25, hx26, kvStart]
      exact bv64_udiv_ofNat hwn_lt hw_pos (by omega)
    have hx25_val : rb44.readReg64 .x25 = BitVec.ofNat 64 ((w + 1) * n) := by
      reg_proj [rb44, rb43, rb42, rb41, hx23, hx25]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact (BitVec.ofNat_add n (w * n)).symm
    have hx9_val : rb45.readReg64 .x9 = BitVec.ofNat 64 (kvStop n workers w) := by
      have h9 : rb45.readReg64 .x9 = rb44.readReg64 .x25 / rb44.readReg64 .x26 := rfl
      rw [h9, hx25_val]
      have hx26' : rb44.readReg64 .x26 = BitVec.ofNat 64 workers := by
        reg_proj [rb44, rb43, rb42, rb41, hx26]
      rw [hx26']
      exact bv64_udiv_ofNat hwn1_lt hw_pos (by omega)
    -- 46 (`0x1010550`): `stp x8, x9, [x20]`
    mt_apply (wpStop_cw_stp64_offset (ea := gArgsAddr + BitVec.ofNat 64 (16 * w))
      (old1 := 0#64) (old2 := 0#64) (rb := rb45) (r := r)
      46 0x1010550#64 0x1010554#64 0xa9002688#32 .x20 .x8 .x9 0#64
      (fun h => by cases h)
      (by reg_proj [rb45, rb44, rb43, rb42, rb41, hx20]; exact BitVec.add_zero _) rfl (by decide))
    mt_splitl []; (focus mt_exact hMC)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hArgW0]; (focus mt_exact hArgW0)
    mt_splitl [hArgW1]; (focus mt_exact hArgW1)
    mt_intro hRegs hEx hArgW0 hArgW1
    rw [hx8_val, hx9_val] at *
    -- 47 (`0x1010554`): `bl mt_wg_add`
    mkv_pure hMC hEr hRegs 47 mtWgAddPc (ev_bl_wg_add rb45)
    let rbAdd := rb45.writeReg64 .x30 0x1010558#64
    mt_apply (rt.wg_add_one_spec (N := N_kv_wg) (pc := mtWgAddPc) (wg := gWgAddr) (γ := γWg) (M := workers) (k := w)
      (Q := kvWgPost γ keys n workers) (rb := rbAdd) (r := none)
      rfl CoPset.subseteq_top
      (by reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx19])
      (by reg_proj [rbAdd, rb45, rb44]; rfl)
      hw_lt)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hWg)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hAdder]; (focus mt_exact hAdder)
    mt_intro %rb1 %hcal1 hRegs hEx hAdder hWTok
    have hpc1 : rbAdd.x30 = 0x1010558#64 := by reg_proj [rbAdd]
    rw [hpc1]
    have h1_x19 : rb1.x19 = gWgAddr := by rw [hcal1.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx19]
    have h1_x20 : rb1.x20 = gArgsAddr + BitVec.ofNat 64 (16 * w) := by rw [hcal1.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx20]
    have h1_x21 : rb1.x21 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) := by rw [hcal1.2.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx21]
    have h1_x22 : rb1.x22 = kvWorkerPc := by rw [hcal1.2.2.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx22]
    have h1_x23 : rb1.x23 = BitVec.ofNat 64 n := by rw [hcal1.2.2.2.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx23]
    have h1_x24 : rb1.x24 = rb.x24 := by rw [hcal1.2.2.2.2.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41]
    have h1_x25 : rb1.x25 = BitVec.ofNat 64 ((w + 1) * n) := by
      rw [hcal1.2.2.2.2.2.2.1]
      reg_proj [rbAdd, rb45]
      exact hx25_val
    have h1_x26 : rb1.x26 = BitVec.ofNat 64 workers := by rw [hcal1.2.2.2.2.2.2.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx26]
    have h1_x27 : rb1.x27 = BitVec.ofNat 64 (rem' + 1) := by rw [hcal1.2.2.2.2.2.2.2.2.1]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41, hx27]
    have h1_sp : rb1.sp = rb.sp := by rw [hcal1.sp_eq]; reg_proj [rbAdd, rb45, rb44, rb43, rb42, rb41]
    -- 48..51: `mov x0, x22; mov x1, x20; mov x2, x21; bl mt_spawn`
    mkv_pure hMC hEr hRegs 48 0x101055c#64 (ev_mov_x0_x22 0x1010558#64 rb1)
    let rb48 := rb1.writeReg64 .x0 (rb1.readReg64 .x22)
    mkv_pure hMC hEr hRegs 49 0x1010560#64 (ev_mov_x1_x20 0x101055c#64 rb48)
    let rb49 := rb48.writeReg64 .x1 (rb48.readReg64 .x20)
    mkv_pure hMC hEr hRegs 50 0x1010564#64 (ev_mov_x2_x21 0x1010560#64 rb49)
    let rb50 := rb49.writeReg64 .x2 (rb49.readReg64 .x21)
    mkv_pure hMC hEr hRegs 51 mtSpawnPc (ev_bl_spawn rb50)
    let rbSpw := rb50.writeReg64 .x30 0x1010568#64
    let stackTop := gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1))
    let argAddr := gArgsAddr + BitVec.ofNat 64 (16 * w)
    have hStkBase : stackTop - BitVec.ofNat 64 8192 = gStacksAddr + BitVec.ofNat 64 (8192 * w) :=
      bv64_sub_mul_step gStacksAddr 8192 w
    have hStkAlign : stackTop.toNat % 16 = 0 := by
      dsimp only [stackTop, gStacksAddr]
      have h1 : (0x1110690#64 + BitVec.ofNat 64 (8192 * (w + 1))).toNat = 0x1110690 + 8192 * (w + 1) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 0x1110690 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8192 * (w + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 0x1110690 + 8192 * (w + 1) < 2 ^ 64)]
      rw [h1]; omega
    have hStkNe16 : stackTop ≠ 16#64 := by
      intro h; have := congrArg BitVec.toNat h
      dsimp only [stackTop, gStacksAddr] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : 0x1110690 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8192 * (w + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x1110690 + 8192 * (w + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64)] at this
      omega
    let P_child : MtIPropFor MutexKvExtra :=
      iprop(rt.RuntimeCode ∗ rt.Mutex N_kv_mu gKvMuAddr (kvMutexInv γ keys n) ∗
            kvFinInv N_kv_fin γ keys n ∗ rt.WaitGroup N_kv_wg gWgAddr γWg workers (kvWgPost γ keys n workers) ∗
            codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
            ptsTo64 argAddr (.own 1) (BitVec.ofNat 64 (kvStart n workers w)) ∗
            ptsTo64 (argAddr + 8#64) (.own 1) (BitVec.ofNat 64 (kvStop n workers w)) ∗
            rt.WgWorkerTok γWg w ∗
            bigSepRange (kvStart n workers w) (kvStop n workers w - kvStart n workers w)
              (fun idx => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * idx)) (.own 1) (keys.getD idx 0#64) ∗
                                setElem γ.remSet idx)))
    let F_parent : MtIPropFor MutexKvExtra :=
      iprop(rt.RuntimeCode ∗ rt.Mutex N_kv_mu gKvMuAddr (kvMutexInv γ keys n) ∗
            kvFinInv N_kv_fin γ keys n ∗ rt.WaitGroup N_kv_wg gWgAddr γWg workers (kvWgPost γ keys n workers) ∗
            codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
            codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
            codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
            rt.WgAdder γWg (w + 1) ∗
            bigSepRange (w + 1) rem' (fun j =>
              bigSepRange (kvStart n workers j) (kvStop n workers j - kvStart n workers j)
                (fun idx => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * idx)) (.own 1) (keys.getD idx 0#64) ∗
                                  setElem γ.remSet idx))) ∗
            bigSepRange (w + 1) rem' (fun j =>
              iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * j)) (.own 1) 0#64 ∗
                    ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * j) + 8#64) (.own 1) 0#64)) ∗
            bigSepRange (w + 1) rem' (fun j =>
              ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * j)) (.own 1) (List.replicate 8192 0#8)) ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.sp = rb.sp⌝ -∗
              multiThreaded -∗ regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
              rt.WgAdder γWg workers -∗
              wpStop Program.pureMem stop mainTid ⊤ 0x1010578#64))
    -- Apply `rt.spawn_spec_ret`
    mt_apply (rt.spawn_spec_ret (fn := kvWorkerPc) (arg := argAddr) (stackTop := stackTop)
      (stackSize := 8192) (stackBytes := List.replicate 8192 0#8)
      (rb := rbSpw) (r := none) (dq := dqTp) (tp := tp) (sas := sas) (sm := sm)
      (P_child := P_child) (F := F_parent)
      hStkAlign (by omega) (by decide) (List.length_replicate)
      (by reg_proj [rbSpw, rb50, rb49, rb48, h1_x22])
      (by reg_proj [rbSpw, rb50, rb49, rb48, argAddr, h1_x20])
      (by reg_proj [rbSpw, rb50, rb49, rb48, stackTop, h1_x21])
      hStkNe16 ?_ ?_)
    · -- Discharge preconditions of `rt.spawn_spec_ret` with O(1) splits
      dsimp only [P_child, F_parent]
      rw [hStkBase]
      mt_splitl []; · mt_exact hRT
      mt_splitl [hThr]; · mt_exact hThr
      mt_splitl [hRegs]; · mt_exact hRegs
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hTp]; · mt_exact hTp
      mt_splitl [hSas]; · mt_exact hSas
      mt_splitl [hSm]; · mt_exact hSm
      mt_splitl []; · mt_exact hEr
      mt_splitl [hStkW]; · mt_exact hStkW
      mt_splitl [hArgW0, hArgW1, hWTok, hRemW]
      · mt_splitl []; · mt_exact hRT
        mt_splitl []; · mt_exact hMu
        mt_splitl []; · mt_exact hFin
        mt_splitl []; · mt_exact hWg
        mt_splitl []; · mt_exact hIncC
        mt_splitl []; · mt_exact hGetC
        mt_splitl []; · mt_exact hWC
        mt_splitl [hArgW0]; · mt_exact hArgW0
        mt_splitl [hArgW1]; · mt_exact hArgW1
        mt_splitl [hWTok]; · mt_exact hWTok
        mt_exact hRemW
      mt_splitl []; · mt_exact hRT
      mt_splitl []; · mt_exact hMu
      mt_splitl []; · mt_exact hFin
      mt_splitl []; · mt_exact hWg
      mt_splitl []; · mt_exact hIncC
      mt_splitl []; · mt_exact hGetC
      mt_splitl []; · mt_exact hWC
      mt_splitl []; · mt_exact hMC
      mt_splitl [hAdder]; · mt_exact hAdder
      mt_splitl [hRemTail]; · mt_exact hRemTail
      mt_splitl [hArgsTail]; · mt_exact hArgsTail
      mt_splitl [hStksTail]; · mt_exact hStksTail
      mt_exact hPost
    · -- Parent continuation after `mt_spawn` (`rbSpw.x30 = 0x1010568`)
      intro rb2 hcal2
      have hpc2 : rbSpw.x30 = 0x1010568#64 := by reg_proj [rbSpw]
      rw [hpc2]
      dsimp only [F_parent]
      mt_start as ⟨#hMT, ⟨hR2, ⟨hEx2, ⟨hTp2, ⟨hSas2, ⟨hSm2, ⟨#hEr2,
        ⟨#hRT2, ⟨#hMu2, ⟨#hFin2, ⟨#hWg2, ⟨#hInc2, ⟨#hGet2, ⟨#hW2, ⟨#hM2,
          ⟨hAdd2, ⟨hRemT2, ⟨hArgsT2, ⟨hStksT2, hPost2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      -- 52..54: `subs x27, x27, #1; add x20, x20, #16; add x21, x21, #0x2000`
      mkv_pure hM2 hEr2 hR2 52 0x101056c#64 (ev_subs_x27_1 0x1010568#64 rb2)
      let rb52 := (rb2.writeReg64 .x27 (rb2.readReg64 .x27 - 1#64)).setPState
        (AsmCore.AddWithCarry64 (rb2.readReg64 .x27) (~~~1#64) true).2
      mkv_pure hM2 hEr2 hR2 53 0x1010570#64 (ev_add_x20_16 0x101056c#64 rb52)
      let rb53 := rb52.writeReg64 .x20 (rb52.readReg64 .x20 + 16#64)
      mkv_pure hM2 hEr2 hR2 54 0x1010574#64 (ev_add_x21_8192 0x1010570#64 rb53)
      let rb54 := rb53.writeReg64 .x21 (rb53.readReg64 .x21 + 8192#64)
      have h2_x19 : rb2.x19 = gWgAddr := by rw [hcal2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x19]
      have h2_x20 : rb2.x20 = gArgsAddr + BitVec.ofNat 64 (16 * w) := by rw [hcal2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x20]
      have h2_x21 : rb2.x21 = gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) := by rw [hcal2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x21]
      have h2_x22 : rb2.x22 = kvWorkerPc := by rw [hcal2.2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x22]
      have h2_x23 : rb2.x23 = BitVec.ofNat 64 n := by rw [hcal2.2.2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x23]
      have h2_x24 : rb2.x24 = rb.x24 := by rw [hcal2.2.2.2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x24]
      have h2_x25 : rb2.x25 = BitVec.ofNat 64 ((w + 1) * n) := by rw [hcal2.2.2.2.2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x25]
      have h2_x26 : rb2.x26 = BitVec.ofNat 64 workers := by rw [hcal2.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x26]
      have h2_x27 : rb2.x27 = BitVec.ofNat 64 (rem' + 1) := by
        rw [hcal2.2.2.2.2.2.2.2.2.1]; reg_proj [rbSpw, rb50, rb49, rb48, h1_x27]
      have h2_sp : rb2.sp = rb.sp := by rw [hcal2.sp_eq]; reg_proj [rbSpw, rb50, rb49, rb48, h1_sp]
      cases rem' with
      | zero =>
        have hwDone : w + 1 = workers := by omega
        have hcond55 : ConditionHolds .NE rb54.pstate = false := by
          have hp54 : rb54.pstate = (AsmCore.AddWithCarry64 (rb2.readReg64 .x27) (~~~1#64) true).2 := by
            reg_proj [rb54, rb53, rb52]
          rw [hp54, readReg64_x27, h2_x27]; decide
        have he55 : evalPureWord? 0x1010574#64 0x54fffe41#32 rb54 = some (0x1010578#64, rb54) :=
          evalPureWord?_of_dec (inst := .bCond .NE (0x101053c#64 - 0x1010574#64)) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, hcond55])
        mkv_pure hM2 hEr2 hR2 55 0x1010578#64 he55
        have hDone : rb54.x23 = rb.x23 ∧ rb54.x24 = rb.x24 ∧ rb54.sp = rb.sp := by
          refine ⟨?_, ?_, ?_⟩
          · reg_proj [rb54, rb53, rb52, h2_x23, hx23]
          · reg_proj [rb54, rb53, rb52, h2_x24]
          · reg_proj [rb54, rb53, rb52, h2_sp]
        rw [hwDone] at *
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor MutexKvExtra) hDone))
        mt_splitl []; (focus mt_frame); mt_intro hPd
        mt_specialize hPost2 with %rb54 hPd hMT hR2 hEx2 hAdd2
        mt_exact hPost2
      | succ rem'' =>
        obtain ⟨hsub_eq, hsub_nz⟩ := sub_one_nz_w (rem := rem'' + 1) (by omega) (by omega)
        have hcond55 : ConditionHolds .NE rb54.pstate = true := by
          have hp54 : rb54.pstate = (AsmCore.AddWithCarry64 (rb2.readReg64 .x27) (~~~1#64) true).2 := by
            reg_proj [rb54, rb53, rb52]
          rw [hp54, readReg64_x27, h2_x27, AtomSep.conditionHolds_NE_sub64]; exact hsub_nz
        have he55 : evalPureWord? 0x1010574#64 0x54fffe41#32 rb54 = some (0x101053c#64, rb54) :=
          evalPureWord?_of_dec (inst := .bCond .NE (0x101053c#64 - 0x1010574#64)) (by decide) (by decide)
            (by simp [AtomSep.evalPureInstr?, hcond55])
        mkv_pure hM2 hEr2 hR2 55 0x101053c#64 he55
        have hNextArg : gArgsAddr + BitVec.ofNat 64 (16 * w) + 16#64 =
            gArgsAddr + BitVec.ofNat 64 (16 * (w + 1)) :=
          bv64_add_mul_step gArgsAddr 16 w
        have hNextStk : gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1)) + 8192#64 =
            gStacksAddr + BitVec.ofNat 64 (8192 * (w + 1 + 1)) :=
          bv64_add_mul_step gStacksAddr 8192 (w + 1)
        mt_apply (ih (w + 1) rb54 none (by omega) (by omega)
          (by reg_proj [rb54, rb53, rb52, h2_x19])
          (by reg_proj [rb54, rb53, rb52, h2_x20, hNextArg])
          (by reg_proj [rb54, rb53, rb52, h2_x21, hNextStk])
          (by reg_proj [rb54, rb53, rb52, h2_x22])
          (by reg_proj [rb54, rb53, rb52, h2_x23])
          (by reg_proj [rb54, rb53, rb52, h2_x25])
          (by reg_proj [rb54, rb53, rb52, h2_x26])
          (by reg_proj [rb54, rb53, rb52, h2_x27, hsub_eq]))
        mt_splitl []; (focus mt_exact hRT2)
        mt_splitl []; (focus mt_exact hMu2)
        mt_splitl []; (focus mt_exact hFin2)
        mt_splitl []; (focus mt_exact hWg2)
        mt_splitl []; (focus mt_exact hInc2)
        mt_splitl []; (focus mt_exact hGet2)
        mt_splitl []; (focus mt_exact hW2)
        mt_splitl []; (focus mt_exact hM2)
        mt_splitl []; (focus mt_exact hEr2)
        mt_splitl []; (focus (mt_apply BI.or_intro_r; mt_exact hMT))
        mt_splitl [hR2]; (focus mt_exact hR2)
        mt_splitl [hEx2]; (focus mt_exact hEx2)
        mt_splitl [hTp2]; (focus mt_exact hTp2)
        mt_splitl [hSas2]; (focus mt_exact hSas2)
        mt_splitl [hSm2]; (focus mt_exact hSm2)
        mt_splitl [hAdd2]; (focus mt_exact hAdd2)
        mt_splitl [hRemT2]; (focus mt_exact hRemT2)
        mt_splitl [hArgsT2]; (focus mt_exact hArgsT2)
        mt_splitl [hStksT2]; (focus mt_exact hStksT2)
        mt_intro %rb' %hEnd hMT' hR' hEx' hAdd'
        have hEnd' : rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.sp = rb.sp := by
          rcases hEnd with ⟨a, b, c⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [a]; reg_proj [rb54, rb53, rb52, h2_x23, hx23]
          · rw [b]; reg_proj [rb54, rb53, rb52, h2_x24]
          · rw [c]; reg_proj [rb54, rb53, rb52, h2_sp]
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor MutexKvExtra) hEnd'))
        mt_splitl []; (focus mt_frame); mt_intro hPd
        mt_specialize hPost2 with %rb' hPd hMT' hR' hEx' hAdd'
        mt_exact hPost2
    · -- Child worker obligation (`kv_worker_spec`)
      intro childTid childRb stackBytes' _ hcx0 hcsp _ hclen
      dsimp only [P_child]
      mt_start as ⟨#hRet, ⟨⟨#hRTc, ⟨#hMuc, ⟨#hFinc, ⟨#hWgc, ⟨#hIncc, ⟨#hGetc, ⟨#hWc, ⟨hA0c, ⟨hA1c, ⟨hTokc, hRemc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨_, ⟨hStkc, ⟨hRegsc, ⟨hExc, ⟨_, ⟨_, ⟨_, #hErc⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (kv_worker_spec rt (γ := γ) (γWg := γWg) (keys := keys) ⟨w, hw_lt⟩ hn_le hw_pos hw_le hStkAlign hclen hcx0 hcsp)
      mt_splitl []; · mt_exact hRTc
      mt_splitl []; · mt_exact hMuc
      mt_splitl []; · mt_exact hFinc
      mt_splitl []; · mt_exact hWgc
      mt_splitl []; · mt_exact hIncc
      mt_splitl []; · mt_exact hGetc
      mt_splitl []; · mt_exact hWc
      mt_splitl []; · mt_exact hErc
      mt_splitl []; · mt_modintro; mt_exact hRet
      mt_splitl [hStkc]; · mt_exact hStkc
      mt_splitl [hRegsc]; · mt_exact hRegsc
      mt_splitl [hExc]; · mt_exact hExc
      mt_splitl [hA0c]; · mt_exact hA0c
      mt_splitl [hA1c]; · mt_exact hA1c
      mt_splitl [hTokc]; · mt_exact hTokc
      mt_exact hRemc

/-! ## 3. Post-Wait Verification Tail (`0x1010584` → `0x10105fc`) -/

private theorem ev_bCond_77 (rb : MachineRegs) (hf : ConditionHolds .NE rb.pstate = false) :
    evalPureWord? 0x10105cc#64 0x54000301#32 rb = some (0x10105d0#64, rb) :=
  evalPureWord?_of_dec (inst := .bCond .NE 0x60#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, hf])

private theorem ev_bCond_79 (rb : MachineRegs) (hf : ConditionHolds .HI rb.pstate = false) :
    evalPureWord? 0x10105d4#64 0x540002c8#32 rb = some (0x10105d8#64, rb) :=
  evalPureWord?_of_dec (inst := .bCond .HI 0x58#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, hf])

private theorem ev_bCond_81 (rb : MachineRegs) (hf : ConditionHolds .NE rb.pstate = false) :
    evalPureWord? 0x10105dc#64 0x54000281#32 rb = some (0x10105e0#64, rb) :=
  evalPureWord?_of_dec (inst := .bCond .NE 0x50#64) (by decide) (by decide)
    (by simp [AtomSep.evalPureInstr?, hf])

private theorem c_main_tally_and_verify
    {stop : MtState → List Arm64.Effect → Prop}
    {keys : List (BitVec 64)} {n : Nat} {t : KvTable} {sp1 : BitVec 64} {rbT : MachineRegs}
    (hn_pos : 0 < n) (hn_le : n ≤ 16384)
    (htot_eq : kvTotal t = n) (hdist_le : kvDistinct t ≤ kvTotal t)
    (hwsum_eq : kvWeightedSum t = sumU64 keys)
    (hall_keys : ∀ i < n, 0 < kvGet t (keys.getD i 0#64))
    (hx8_T : rbT.x8 = kvWeightedSum t)
    (hx9_T : rbT.x9 = BitVec.ofNat 64 (kvDistinct t))
    (hx10_T : rbT.x10 = BitVec.ofNat 64 (kvTotal t))
    (hx23_T_val : rbT.x23 = BitVec.ofNat 64 n)
    (hx24_T_val : rbT.x24 = sumU64 keys)
    (hsp_T_val : rbT.sp = sp1) :
    iprop(codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
          codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
          erasedTrace ∗
          regsOwnAt mainTid rbT ∗
          ptsToKv gKvAddr (.own 1) t ∗
          bigSepRange 0 n (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)) ∗
          (∀ rbV : MachineRegs, ⌜rbV.sp = sp1⌝ -∗ regsOwnAt mainTid rbV -∗
            wpStop Program.pureMem stop mainTid ⊤ 0x10105fc#64)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10105c8#64 := by
  mt_start as ⟨#hGetC, ⟨#hMC, ⟨#hEr, ⟨hRegs, ⟨hKvFinal, ⟨hKeysFinal, hPost⟩⟩⟩⟩⟩⟩
  -- Check 1: `cmp x10, x23; b.ne panic` (`kvTotal t = n`)
  mkv_pure hMC hEr hRegs 76 0x10105cc#64 (ev_cmp_x10_x23 0x10105c8#64 rbT)
  let rb76 := rbT.setPState (AsmCore.AddWithCarry64 (rbT.readReg64 .x10) (~~~(rbT.readReg64 .x23)) true).2
  have hcond77 : ConditionHolds .NE rb76.pstate = false := by
    have hp76 : rb76.pstate = (AsmCore.AddWithCarry64 (rbT.readReg64 .x10) (~~~(rbT.readReg64 .x23)) true).2 := rfl
    rw [hp76, AtomSep.conditionHolds_NE_sub64]
    reg_proj [hx10_T, hx23_T_val, htot_eq]
    simp
  mkv_pure hMC hEr hRegs 77 0x10105d0#64 (ev_bCond_77 rb76 hcond77)
  -- Check 2: `cmp x9, x23; b.hi panic` (`kvDistinct t ≤ n`)
  mkv_pure hMC hEr hRegs 78 0x10105d4#64 (ev_cmp_x9_x23 0x10105d0#64 rb76)
  let rb78 := rb76.setPState (AsmCore.AddWithCarry64 (rb76.readReg64 .x9) (~~~(rb76.readReg64 .x23)) true).2
  have hcond79 : ConditionHolds .HI rb78.pstate = false := by
    have hp78 : rb78.pstate = (AsmCore.AddWithCarry64 (rb76.readReg64 .x9) (~~~(rb76.readReg64 .x23)) true).2 := rfl
    rw [hp78, AtomSep.conditionHolds_HI_sub64]
    reg_proj [rb76, hx9_T, hx23_T_val]
    simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : kvDistinct t < 2 ^ 64)]
    omega
  mkv_pure hMC hEr hRegs 79 0x10105d8#64 (ev_bCond_79 rb78 hcond79)
  -- Check 3: `cmp x8, x24; b.ne panic` (`kvWeightedSum t = sumU64 keys`)
  mkv_pure hMC hEr hRegs 80 0x10105dc#64 (ev_cmp_x8_x24 0x10105d8#64 rb78)
  let rb80 := rb78.setPState (AsmCore.AddWithCarry64 (rb78.readReg64 .x8) (~~~(rb78.readReg64 .x24)) true).2
  have hcond81 : ConditionHolds .NE rb80.pstate = false := by
    have hp80 : rb80.pstate = (AsmCore.AddWithCarry64 (rb78.readReg64 .x8) (~~~(rb78.readReg64 .x24)) true).2 := rfl
    rw [hp80, AtomSep.conditionHolds_NE_sub64]
    reg_proj [rb78, rb76, hx8_T, hx24_T_val, hwsum_eq]
    simp
  mkv_pure hMC hEr hRegs 81 0x10105e0#64 (ev_bCond_81 rb80 hcond81)
  -- 82..83: `nop; adr x19, g_keys`
  mkv_pure hMC hEr hRegs 82 0x10105e4#64 (ev_nop 0x10105e0#64 rb80)
  mkv_pure hMC hEr hRegs 83 0x10105e8#64 (ev_adr_x19_gKeys rb80)
  let rb83 := rb80.writeReg64 .x19 gKeysAddr
  -- Run Loop 3 (`c_main_verify_loop`)
  mt_apply (c_main_verify_loop hn_le (by omega) hall_keys n 0 rb83 hn_pos (Nat.zero_add _)
    (by reg_proj [rb83]; rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    (by reg_proj [rb83, rb80, rb78, rb76, hx23_T_val]))
  mt_splitl []; (focus mt_exact hGetC)
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hKvFinal]; (focus mt_exact hKvFinal)
  mt_splitl [hKeysFinal]; (focus mt_exact hKeysFinal)
  mt_intro %rbV %hspV hRegs
  have hspV' : rbV.sp = sp1 := by
    rw [hspV]; reg_proj [rb83, rb80, rb78, rb76, hsp_T_val]
  mt_apply (entails_cut (pure_intro (PROP := MtIPropFor MutexKvExtra) hspV'))
  mt_splitl []; (focus mt_frame); mt_intro hSpPure
  mt_specialize hPost with %rbV hSpPure hRegs
  mt_exact hPost

private theorem c_main_scan_inst
    {stop : MtState → List Arm64.Effect → Prop}
    {t : KvTable} {rb64 : MachineRegs}
    (hpos_t : KvPosCounts t) (htot_le : kvTotal t ≤ 16384)
    (hx8 : rb64.x8 = 0#64) (hx9 : rb64.x9 = 0#64) (hx10 : rb64.x10 = 0#64)
    (hx11 : rb64.x11 = gKvAddr + 8#64) (hx12 : rb64.x12 = BitVec.ofNat 64 kvCap) :
    iprop(codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb64 ∗ ptsToKv gKvAddr (.own 1) t ∗
          (∀ rb' : MachineRegs,
            ⌜rb'.x8 = kvWeightedSum t ∧
              rb'.x9 = BitVec.ofNat 64 (kvDistinct t) ∧
              rb'.x10 = BitVec.ofNat 64 (kvTotal t) ∧
              rb'.x23 = rb64.x23 ∧ rb'.x24 = rb64.x24 ∧ rb'.sp = rb64.sp⌝ -∗
            regsOwnAt mainTid rb' -∗ ptsToKv gKvAddr (.own 1) t -∗
            wpStop Program.pureMem stop mainTid ⊤ 0x10105c8#64)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x101059c#64 :=
  c_main_scan_loop hpos_t htot_le kvCap 0 rb64 kvCap_pos (Nat.zero_add _)
    (by rw [hx8, kvWeightedSumPrefix_zero])
    (by rw [hx9, kvDistinctPrefix_zero])
    (by rw [hx10, kvTotalPrefix_zero])
    (by rw [hx11, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) hx12

private theorem kvTableMatches_nil {keys : List (BitVec 64)} {n : Nat} {t : KvTable}
    (h : KvTableMatches keys n [] t) :
    kvTotal t = n ∧ kvDistinct t ≤ kvTotal t ∧ kvWeightedSum t = sumU64 keys ∧
    KvPosCounts t ∧ (∀ j < n, 0 < kvGet t (keys.getD j 0#64)) := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, h2, ?_, h4, fun j hj => h5 j hj (by simp)⟩
  · rw [List.length_nil, Nat.add_zero] at h1; exact h1
  · rw [sumIdxKeys_nil, BitVec.add_zero] at h3; exact h3

private theorem c_main_run_scan_and_tally
    {stop : MtState → List Arm64.Effect → Prop}
    {keys : List (BitVec 64)} {n : Nat} {t : KvTable} {sp1 : BitVec 64} {rb64 : MachineRegs}
    (hn_pos : 0 < n) (hn_le : n ≤ 16384)
    (hMatches : KvTableMatches keys n [] t)
    (hx8 : rb64.x8 = 0#64) (hx9 : rb64.x9 = 0#64) (hx10 : rb64.x10 = 0#64)
    (hx11 : rb64.x11 = gKvAddr + 8#64) (hx12 : rb64.x12 = BitVec.ofNat 64 kvCap)
    (hx23 : rb64.x23 = BitVec.ofNat 64 n) (hx24 : rb64.x24 = sumU64 keys) (hsp : rb64.sp = sp1) :
    iprop(codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
          codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
          erasedTrace ∗
          regsOwnAt mainTid rb64 ∗
          ptsToKv gKvAddr (.own 1) t ∗
          bigSepRange 0 n (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)) ∗
          (∀ rbV : MachineRegs, ⌜rbV.sp = sp1⌝ -∗ regsOwnAt mainTid rbV -∗
            wpStop Program.pureMem stop mainTid ⊤ 0x10105fc#64)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x101059c#64 := by
  obtain ⟨htot_eq, hdist_le, hwsum_eq, hpos_t, hall_keys⟩ := kvTableMatches_nil hMatches
  have htot_le : kvTotal t ≤ 16384 := by rw [htot_eq]; exact hn_le
  mt_start as ⟨#hGetC, ⟨#hMC, ⟨#hEr, ⟨hRegs, ⟨hKvFinal, ⟨hKeysFinal, hPost⟩⟩⟩⟩⟩⟩
  mt_apply (c_main_scan_inst hpos_t htot_le hx8 hx9 hx10 hx11 hx12)
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hKvFinal]; (focus mt_exact hKvFinal)
  mt_intro %rbT %hScanRes hRegs hKvFinal
  rcases hScanRes with ⟨hx8_T, hx9_T, hx10_T, hx23_T, hx24_T, hsp_T⟩
  mt_apply (c_main_tally_and_verify hn_pos hn_le htot_eq hdist_le hwsum_eq hall_keys
    hx8_T hx9_T hx10_T (hx23_T.trans hx23) (hx24_T.trans hx24) (hsp_T.trans hsp))
  mt_splitl []; (focus mt_exact hGetC)
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hKvFinal]; (focus mt_exact hKvFinal)
  mt_splitl [hKeysFinal]; (focus mt_exact hKeysFinal)
  mt_exact hPost

private theorem c_main_verify_and_exit
    {stop : MtState → List Arm64.Effect → Prop}
    {keys : List (BitVec 64)} {n : Nat} {t : KvTable} {sp1 : BitVec 64} {rbW : MachineRegs}
    (hn_pos : 0 < n) (hn_le : n ≤ 16384)
    (hMatches : KvTableMatches keys n [] t)
    (hx23_W : rbW.x23 = BitVec.ofNat 64 n)
    (hx24_W : rbW.x24 = sumU64 keys)
    (hsp_W : rbW.sp = sp1) :
    iprop(codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
          codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
          erasedTrace ∗
          regsOwnAt mainTid rbW ∗
          ptsToKv gKvAddr (.own 1) t ∗
          bigSepRange 0 n (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)) ∗
          (∀ rbV : MachineRegs, ⌜rbV.sp = sp1⌝ -∗ regsOwnAt mainTid rbV -∗
            wpStop Program.pureMem stop mainTid ⊤ 0x10105fc#64)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x1010584#64 := by
  mt_start as ⟨#hGetC, ⟨#hMC, ⟨#hEr, ⟨hRegs, ⟨hKvFinal, ⟨hKeysFinal, hPost⟩⟩⟩⟩⟩⟩
  -- 59..64: setup scan loop (`x8 := 0`, `x9 := 0`, `x10 := 0`, `x11 := gKvAddr + 8`, `x12 := 32768`)
  mkv_pure hMC hEr hRegs 59 0x1010588#64 (ev_mov_x8_xzr 0x1010584#64 rbW)
  let rb59 := rbW.writeReg64 .x8 0#64
  mkv_pure hMC hEr hRegs 60 0x101058c#64 (ev_mov_x9_xzr 0x1010588#64 rb59)
  let rb60 := rb59.writeReg64 .x9 0#64
  mkv_pure hMC hEr hRegs 61 0x1010590#64 (ev_mov_x10_xzr 0x101058c#64 rb60)
  let rb61 := rb60.writeReg64 .x10 0#64
  mkv_pure hMC hEr hRegs 62 0x1010594#64 (ev_adrp_x11_kv rb61)
  let rb62 := rb61.writeReg64 .x11 0x1020000#64
  mkv_pure hMC hEr hRegs 63 0x1010598#64 (ev_add_x11_648 0x1010594#64 rb62)
  let rb63 := rb62.writeReg64 .x11 (rb62.readReg64 .x11 + 0x648#64)
  mkv_pure hMC hEr hRegs 64 0x101059c#64 (ev_mov_w12_32768 0x1010598#64 rb63)
  let rb64 := rb63.writeReg64 .x12 32768#64
  mt_apply (c_main_run_scan_and_tally (sp1 := sp1) (rb64 := rb64) hn_pos hn_le hMatches
    (by reg_proj [rb64, rb63, rb62, rb61, rb60, rb59])
    (by reg_proj [rb64, rb63, rb62, rb61, rb60])
    (by reg_proj [rb64, rb63, rb62, rb61])
    (by reg_proj [rb64, rb63, rb62, gKvAddr]; rfl)
    (by reg_proj [rb64, kvCap])
    (by reg_proj [rb64, rb63, rb62, rb61, rb60, rb59, hx23_W])
    (by reg_proj [rb64, rb63, rb62, rb61, rb60, rb59, hx24_W])
    (by reg_proj [rb64, rb63, rb62, rb61, rb60, rb59, hsp_W]))
  mt_splitl []; (focus mt_exact hGetC)
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hKvFinal]; (focus mt_exact hKvFinal)
  mt_splitl [hKeysFinal]; (focus mt_exact hKeysFinal)
  mt_exact hPost

/-! ## 4. Worker Init, Spawn, Wait & Extract (`0x10104f4` → `0x10105fc`) -/

private theorem c_main_run_workers
    (rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {keys : List (BitVec 64)} {n gotLen : Nat} {sp1 : BitVec 64}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rbP : MachineRegs}
    (hn_pos : 0 < n) (hn_le : n ≤ 16384)
    (hgot_le : gotLen ≤ 65536) (hn_eq : n = gotLen / 4) (hkeys_len : keys.length = n)
    (hx20_P_val : rbP.x20 = BitVec.ofNat 64 gotLen)
    (hx23_P_val : rbP.x23 = BitVec.ofNat 64 n)
    (hx24_P_val : rbP.x24 = sumU64 keys)
    (hsp_P_val : rbP.sp = sp1) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
          codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
          codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
          codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
          erasedTrace ∗
          singleThread (Extra := MutexKvExtra) (.own 1) ∗
          regsOwnAt mainTid rbP ∗
          exclMonAt mainTid none ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ptsToBytes gKvAddr (.own 1) (List.replicate (24 * kvCap) 0#8) ∗
          bigSepRange 0 n (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)) ∗
          ptsToBytes gKvMuAddr (.own 1) (List.replicate 4 0#8) ∗
          ptsToBytes gWgAddr (.own 1) (List.replicate 4 0#8) ∗
          ptsToBytes gArgsAddr (.own 1) (List.replicate 64 0#8) ∗
          ptsToBytes gStacksAddr (.own 1) (List.replicate 32768 0#8) ∗
          (∀ rbV : MachineRegs, ⌜rbV.sp = sp1⌝ -∗ regsOwnAt mainTid rbV -∗
            wpStop Program.pureMem stop mainTid ⊤ 0x10105fc#64)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10104f4#64 := by
  mt_start as ⟨#hRT, ⟨#hIncC, ⟨#hGetC, ⟨#hWC, ⟨#hMC, ⟨#hEr, ⟨hSingle, ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm,
    ⟨hGKv, ⟨hKeysParsed, ⟨hGMu, ⟨hGWg, ⟨hGArgs, ⟨hGStks, hPost⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 23..25: `nop; adr x0, g_kv_mu; bl mt_mutex_init`
  mkv_pure hMC hEr hRegs 23 0x10104f8#64 (ev_nop 0x10104f4#64 rbP)
  mkv_pure hMC hEr hRegs 24 0x10104fc#64 (ev_adr_x0_gKvMu rbP)
  let rb24 := rbP.writeReg64 .x0 gKvMuAddr
  mkv_pure hMC hEr hRegs 25 mtMutexInitPc (ev_bl_mutex_init rb24)
  let rbMuInit := rb24.writeReg64 .x30 0x1010500#64
  mt_apply (entails_cut (ptsToBytes4_to_ptsTo32 (Extra := MutexKvExtra) gKvMuAddr (.own 1) (List.replicate 4 0#8) rfl))
  mt_splitl [hGMu]; (focus mt_exact hGMu); mt_intro hMu32
  mt_apply (rt.mutex_init_spec (pc := mtMutexInitPc) (m := gKvMuAddr)
    (old := Arm64.word32OfBytesLE (List.replicate 4 0#8) 0) (rb := rbMuInit) (r := none)
    rfl (by reg_proj [rbMuInit, rb24]))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hMu32]; (focus mt_exact hMu32)
  mt_intro hRegs hEx hMu32
  have hpcMu : rbMuInit.x30 = 0x1010500#64 := by reg_proj [rbMuInit]
  rw [hpcMu]
  -- 26..29: `nop; adr x19, g_wg; mov x0, x19; bl mt_wg_init`
  mkv_pure hMC hEr hRegs 26 0x1010504#64 (ev_nop 0x1010500#64 rbMuInit)
  mkv_pure hMC hEr hRegs 27 0x1010508#64 (ev_adr_x19_gWg rbMuInit)
  let rb27 := rbMuInit.writeReg64 .x19 gWgAddr
  mkv_pure hMC hEr hRegs 28 0x101050c#64 (ev_mov_x0_x19 0x1010508#64 rb27)
  let rb28 := rb27.writeReg64 .x0 (rb27.readReg64 .x19)
  mkv_pure hMC hEr hRegs 29 mtWgInitPc (ev_bl_wg_init rb28)
  let rbWgInit := rb28.writeReg64 .x30 0x1010510#64
  mt_apply (entails_cut (ptsToBytes4_to_ptsTo32 (Extra := MutexKvExtra) gWgAddr (.own 1) (List.replicate 4 0#8) rfl))
  mt_splitl [hGWg]; (focus mt_exact hGWg); mt_intro hWg32
  mt_apply (rt.wg_init_spec (pc := mtWgInitPc) (wg := gWgAddr)
    (old := Arm64.word32OfBytesLE (List.replicate 4 0#8) 0) (rb := rbWgInit) (r := none)
    rfl (by reg_proj [rbWgInit, rb28, rb27]))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hWg32]; (focus mt_exact hWg32)
  mt_intro hRegs hEx hWg32
  have hpcWg : rbWgInit.x30 = 0x1010510#64 := by reg_proj [rbWgInit]
  rw [hpcWg]
  -- Allocate ghost protocol (`kvGhost_alloc` + `rt.mutex_alloc` + `rt.wg_alloc`)
  let workers := kvWorkers n
  have hw_pos : 0 < workers := by unfold workers kvWorkers; split <;> omega
  have hw_le : workers ≤ n := by unfold workers kvWorkers; split <;> omega
  have hw_le4 : workers ≤ 4 := by unfold workers kvWorkers; split <;> omega
  mt_apply (entails_cut (ptsToKv_of_zero_bytes (Extra := MutexKvExtra) gKvAddr))
  mt_splitl [hGKv]; (focus mt_exact hGKv); mt_intro hKvEmpty
  mt_apply (entails_cut (kvGhost_alloc N_kv_fin ⊤ keys (by omega)))
  mt_splitl [hKvEmpty]; (focus mt_exact hKvEmpty); mt_intro hModG
  mt_mod hModG as hGhost0
  mt_cases hGhost0 as ⟨%γ, ⟨#hFinInv, ⟨hMuInv, ⟨hClaim, hRemSet⟩⟩⟩⟩
  rw [hkeys_len] at *
  mt_apply (entails_cut (rt.mutex_alloc N_kv_mu ⊤ (m := gKvMuAddr) (kvMutexInv γ keys n) rfl))
  mt_splitl [hMu32, hMuInv]
  · mt_splitl [hMu32]; · mt_exact hMu32
    mt_exact hMuInv
  mt_intro hModMu
  mt_mod hModMu as hMu
  mt_apply (entails_cut (rt.wg_alloc N_kv_wg ⊤ (wg := gWgAddr) workers (kvWgPost γ keys n workers)
    rfl (by decide) (by omega)))
  mt_splitl [hWg32]; (focus mt_exact hWg32); mt_intro hModWg
  mt_mod hModWg as hWgAlloc
  mt_cases hWgAlloc as ⟨%γWg, ⟨#hWg, ⟨hAdder, hWaiter⟩⟩⟩
  -- Partition `g_keys` + `remSet`, `g_args`, `g_stacks` across `workers`
  mt_apply (entails_cut (bigSepRange_sep (Extra := MutexKvExtra) 0 n
    (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64))
    (setElem γ.remSet)).2)
  mt_splitl [hKeysParsed, hRemSet]
  · mt_splitl [hKeysParsed]; · mt_exact hKeysParsed
    mt_exact hRemSet
  mt_intro hKR
  mt_apply (entails_cut ((bigSepRange_partition (Extra := MutexKvExtra) n workers hw_pos
    (fun j => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                    setElem γ.remSet j))).1.trans
    (bigSepFin_eq_bigSepRange0 workers (fun w =>
      bigSepRange (kvStart n workers w) (kvStop n workers w - kvStart n workers w)
        (fun j => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64) ∗
                        setElem γ.remSet j)))).1))
  mt_splitl [hKR]; (focus mt_exact hKR); mt_intro hRemParts
  have h4eq : 4 = workers + (4 - workers) := by omega
  mt_apply (entails_cut (((ptsToBytes_gArgs_split (Extra := MutexKvExtra) gArgsAddr).trans
    (entails_of_eq (congrArg (fun k => bigSepRange (Extra := MutexKvExtra) 0 k
      (fun w => iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w)) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w) + 8#64) (.own 1) 0#64))) h4eq))).trans
    (bigSepRange_append 0 workers (4 - workers)
      (fun w => iprop(ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w)) (.own 1) 0#64 ∗
                      ptsTo64 (gArgsAddr + BitVec.ofNat 64 (16 * w) + 8#64) (.own 1) 0#64))).1))
  mt_splitl [hGArgs]; (focus mt_exact hGArgs)
  mt_intro ⟨hArgsW, _⟩
  mt_apply (entails_cut (((ptsToBytes_gStacks_split (Extra := MutexKvExtra) gStacksAddr).trans
    (entails_of_eq (congrArg (fun k => bigSepRange (Extra := MutexKvExtra) 0 k
      (fun w => ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * w)) (.own 1) (List.replicate 8192 0#8))) h4eq))).trans
    (bigSepRange_append 0 workers (4 - workers)
      (fun w => ptsToBytes (gStacksAddr + BitVec.ofNat 64 (8192 * w)) (.own 1) (List.replicate 8192 0#8))).1))
  mt_splitl [hGStks]; (focus mt_exact hGStks)
  mt_intro ⟨hStksW, _⟩
  -- 30..40: compute `workers = kvWorkers n`, addresses `g_args`, `g_stacks + 8192`, `kv_worker`
  mkv_pure hMC hEr hRegs 30 0x1010514#64 (ev_cmp_x20_16 0x1010510#64 rbWgInit)
  let rb30 := rbWgInit.setPState (AsmCore.AddWithCarry64 (rbWgInit.readReg64 .x20) (~~~16#64) true).2
  mkv_pure hMC hEr hRegs 31 0x1010518#64 (ev_mov_w8_4 0x1010514#64 rb30)
  let rb31 := rb30.writeReg64 .x8 4#64
  mkv_pure hMC hEr hRegs 32 0x101051c#64 (ev_mov_x25_xzr 0x1010518#64 rb31)
  let rb32 := rb31.writeReg64 .x25 0#64
  mkv_pure hMC hEr hRegs 33 0x1010520#64 (ev_csel_x26_lo 0x101051c#64 rb32)
  let rb33 := rb32.writeReg64 .x26 (if ConditionHolds .CC rb32.pstate then rb32.readReg64 .x23 else rb32.readReg64 .x8)
  mkv_pure hMC hEr hRegs 34 0x1010524#64 (ev_adrp_x20_args rb33)
  let rb34 := rb33.writeReg64 .x20 0x1110000#64
  mkv_pure hMC hEr hRegs 35 0x1010528#64 (ev_add_x20_648 0x1010524#64 rb34)
  let rb35 := rb34.writeReg64 .x20 (rb34.readReg64 .x20 + 0x648#64)
  mkv_pure hMC hEr hRegs 36 0x101052c#64 (ev_adrp_x21_stacks rb35)
  let rb36 := rb35.writeReg64 .x21 0x1112000#64
  mkv_pure hMC hEr hRegs 37 0x1010530#64 (ev_add_x21_690 0x101052c#64 rb36)
  let rb37 := rb36.writeReg64 .x21 (rb36.readReg64 .x21 + 0x690#64)
  mkv_pure hMC hEr hRegs 38 0x1010534#64 (ev_nop 0x1010530#64 rb37)
  mkv_pure hMC hEr hRegs 39 0x1010538#64 (ev_adr_x22_worker rb37)
  let rb39 := rb37.writeReg64 .x22 kvWorkerPc
  mkv_pure hMC hEr hRegs 40 0x101053c#64 (ev_mov_x27_x26 0x1010538#64 rb39)
  let rb40 := rb39.writeReg64 .x27 (rb39.readReg64 .x26)
  have hx26_workers : rb33.x26 = BitVec.ofNat 64 workers := by
    have hcond_eq : ConditionHolds .CC rb32.pstate = decide (n < 4) := by
      have hp32 : rb32.pstate = (AsmCore.AddWithCarry64 (rbWgInit.readReg64 .x20) (~~~16#64) true).2 := by
        reg_proj [rb32, rb31, rb30]
      rw [hp32, AtomSep.AddWithCarry64_eq, AtomSep.conditionHolds_CC_sub]
      have hx20w : rbWgInit.readReg64 .x20 = BitVec.ofNat 64 gotLen := by
        reg_proj [rbWgInit, rb28, rb27, rbMuInit, rb24, hx20_P_val]
      rw [hx20w]
      have hlt_iff : (BitVec.ofNat 64 gotLen < 16#64) ↔ n < 4 := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 by rfl,
          Nat.mod_eq_of_lt (by omega : gotLen < 2 ^ 64)]
        omega
      exact decide_eq_decide.mpr hlt_iff
    have hrb33_x26 : rb33.x26 = if ConditionHolds .CC rb32.pstate then rb32.readReg64 .x23 else rb32.readReg64 .x8 := by
      reg_proj [rb33]
    have hx23w : rb32.readReg64 .x23 = BitVec.ofNat 64 n := by
      reg_proj [rb32, rb31, rb30, rbWgInit, rb28, rb27, rbMuInit, rb24, hx23_P_val]
    have hx8w : rb32.readReg64 .x8 = 4#64 := by
      reg_proj [rb32, rb31]
    rw [hrb33_x26, hcond_eq, hx23w, hx8w]
    dsimp only [workers, kvWorkers]
    by_cases hlt4 : n < 4 <;> simp [hlt4]
  -- Run Spawn Loop (`0x101053c`)
  mt_apply (c_main_spawn_loop rt (γ := γ) (γWg := γWg) (keys := keys) (n := n) (workers := workers)
    (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm) hn_le hw_pos hw_le hw_le4 workers 0 rb40 none hw_pos (Nat.zero_add _)
    (by reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, rb33, rb32, rb31, rb30, rbWgInit, rb28, rb27])
    (by reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, gArgsAddr]; rfl)
    (by reg_proj [rb40, rb39, rb37, rb36, gStacksAddr]; rfl)
    (by reg_proj [rb40, rb39])
    (by reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, rb33, rb32, rb31, rb30, rbWgInit, rb28, rb27, rbMuInit, rb24, hx23_P_val])
    (by reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, rb33, rb32]; rw [Nat.zero_mul])
    (by reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, hx26_workers])
    (by reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, hx26_workers]))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl [hMu]; (focus mt_exact hMu)
  mt_splitl []; (focus mt_exact hFinInv)
  mt_splitl []; (focus mt_exact hWg)
  mt_splitl []; (focus mt_exact hIncC)
  mt_splitl []; (focus mt_exact hGetC)
  mt_splitl []; (focus mt_exact hWC)
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hSingle]; (focus (mt_apply BI.or_intro_l; mt_exact hSingle))
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hTp]; (focus mt_exact hTp)
  mt_splitl [hSas]; (focus mt_exact hSas)
  mt_splitl [hSm]; (focus mt_exact hSm)
  mt_splitl [hAdder]; (focus mt_exact hAdder)
  mt_splitl [hRemParts]; (focus mt_exact hRemParts)
  mt_splitl [hArgsW]; (focus mt_exact hArgsW)
  mt_splitl [hStksW]; (focus mt_exact hStksW)
  mt_intro %rbS %hSpwRes _ hRegs _ hAdder
  rcases hSpwRes with ⟨hx23_S, hx24_S, hsp_S⟩
  have hx23_S_val : rbS.x23 = BitVec.ofNat 64 n := by
    rw [hx23_S]; reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, rb33, rb32, rb31, rb30, rbWgInit, rb28, rb27, rbMuInit, rb24, hx23_P_val]
  have hx24_S_val : rbS.x24 = sumU64 keys := by
    rw [hx24_S]; reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, rb33, rb32, rb31, rb30, rbWgInit, rb28, rb27, rbMuInit, rb24, hx24_P_val]
  have hsp_S_val : rbS.sp = sp1 := by
    rw [hsp_S]; reg_proj [rb40, rb39, rb37, rb36, rb35, rb34, rb33, rb32, rb31, rb30, rbWgInit, rb28, rb27, rbMuInit, rb24, hsp_P_val]
  -- 56 (`0x1010578`): `nop` (mint `£ 1` for `rt.wg_wait_spec`!); 57: `adr x0, g_wg`; 58: `bl mt_wg_wait`
  mkv_pure_lc hMC hEr hRegs hLc 56 0x101057c#64 (ev_nop 0x1010578#64 rbS)
  mkv_pure hMC hEr hRegs 57 0x1010580#64 (ev_adr_x0_gWg rbS)
  let rb57 := rbS.writeReg64 .x0 gWgAddr
  mkv_pure hMC hEr hRegs 58 mtWgWaitPc (ev_bl_wg_wait rb57)
  let rbWait := rb57.writeReg64 .x30 0x1010584#64
  mt_apply (rt.wg_wait_spec (N := N_kv_wg) (pc := mtWgWaitPc) (wg := gWgAddr) (γ := γWg) (M := workers)
    (Q := kvWgPost γ keys n workers) (rb := rbWait)
    rfl CoPset.subseteq_top
    (by reg_proj [rbWait, rb57]))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hWg)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hLc]; (focus mt_exact hLc)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hAdder]; (focus mt_exact hAdder)
  mt_splitl [hWaiter]; (focus mt_exact hWaiter)
  mt_intro %rbW %hcalW hRegs _ hWgDoneAll
  have hpcW : rbWait.x30 = 0x1010584#64 := by reg_proj [rbWait]
  rw [hpcW]
  have hx23_W : rbW.x23 = BitVec.ofNat 64 n := by
    rw [hcalW.2.2.2.2.1]; reg_proj [rbWait, rb57, hx23_S_val]
  have hx24_W : rbW.x24 = sumU64 keys := by
    rw [hcalW.2.2.2.2.2.1]; reg_proj [rbWait, rb57, hx24_S_val]
  have hsp_W : rbW.sp = sp1 := by
    rw [hcalW.sp_eq]; reg_proj [rbWait, rb57, hsp_S_val]
  -- Reassemble `g_keys` + `doneSet` tokens and extract final `ptsToKv` from `kvFinInv`!
  have hUnpackWg : bigSepFin workers (kvWgPost γ keys n workers) ⊢
      iprop(bigSepRange 0 n (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) (keys.getD j 0#64)) ∗
            bigSepRange 0 n (setElem γ.doneSet)) := by
    have hfun : kvWgPost γ keys n workers = fun w =>
        bigSepRange (kvStart n workers w.val) (kvStop n workers w.val - kvStart n workers w.val)
          (fun i => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) (keys.getD i 0#64) ∗
                          setElem γ.doneSet i)) := funext (kvWgPost_def γ keys n workers)
    rw [hfun]
    exact (bigSepRange_partition n workers hw_pos _).2.trans (bigSepRange_sep 0 n _ _).1
  mt_apply (entails_cut hUnpackWg); mt_splitl [hWgDoneAll]; (focus mt_exact hWgDoneAll)
  mt_intro ⟨hKeysFinal, hDoneAll⟩
  mt_apply (entails_cut (kvGhost_extract (N_fin := N_kv_fin) (γ := γ) (keys := keys) (n := n) CoPset.subseteq_top))
  mt_splitl [hClaim, hDoneAll]
  · mt_splitl []; · mt_exact hFinInv
    mt_splitl [hClaim]; · mt_exact hClaim
    mt_exact hDoneAll
  mt_intro hModEx
  mt_mod hModEx as hExOut
  mt_cases hExOut as ⟨%t, ⟨hKvFinal, %hMatches⟩⟩
  mt_apply (c_main_verify_and_exit hn_pos hn_le hMatches hx23_W hx24_W hsp_W)
  mt_splitl []; · mt_exact hGetC
  mt_splitl []; · mt_exact hMC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hKvFinal]; · mt_exact hKvFinal
  mt_splitl [hKeysFinal]; · mt_exact hKeysFinal
  mt_exact hPost

/-! ## 5. Staged Prologue, Saved Stack Frame, & Full Parametric `c_main` Specification (`0x1010498`, 104 insns) -/

private def mainSavedStack (sp1 retPc v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64) :
    MtIPropFor MutexKvExtra :=
  iprop(ptsTo64 sp1 (.own 1) retPc ∗ ptsTo64 (sp1 + 8#64) (.own 1) v1 ∗
        ptsTo64 (sp1 + 16#64) (.own 1) v2 ∗ ptsTo64 (sp1 + 24#64) (.own 1) v3 ∗
        ptsTo64 (sp1 + 32#64) (.own 1) v4 ∗ ptsTo64 (sp1 + 40#64) (.own 1) v5 ∗
        ptsTo64 (sp1 + 48#64) (.own 1) v6 ∗ ptsTo64 (sp1 + 56#64) (.own 1) v7 ∗
        ptsTo64 (sp1 + 64#64) (.own 1) v8 ∗ ptsTo64 (sp1 + 72#64) (.own 1) v9)

private theorem c_main_epilogue_bundle
    {stop : MtState → List Arm64.Effect → Prop}
    {sp1 retPc v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64} {rb : MachineRegs}
    (hsp : rb.sp = sp1) (halign : sp1.toNat % 16 = 0) :
    iprop(codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          mainSavedStack sp1 retPc v1 v2 v3 v4 v5 v6 v7 v8 v9 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10105fc#64 := by
  mt_start as ⟨#hMC, ⟨#hEr, ⟨hRegs, ⟨hSaved, hRet⟩⟩⟩⟩
  unfold mainSavedStack
  mt_cases hSaved as ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, hS9⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (c_main_epilogue (sp1 := sp1) (retPc := retPc)
    (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5)
    (v6 := v6) (v7 := v7) (v8 := v8) (v9 := v9) (rb := rb) hsp halign)
  mt_splitl []; · mt_exact hMC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS2]; · mt_exact hS2
  mt_splitl [hS3]; · mt_exact hS3
  mt_splitl [hS4]; · mt_exact hS4
  mt_splitl [hS5]; · mt_exact hS5
  mt_splitl [hS6]; · mt_exact hS6
  mt_splitl [hS7]; · mt_exact hS7
  mt_splitl [hS8]; · mt_exact hS8
  mt_splitl [hS9]; · mt_exact hS9
  mt_exact hRet

private theorem c_main_prologue_and_read
    (rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {stdinBs stkBs : List (BitVec 8)} {sp0 retPc : BitVec 64} {rb : MachineRegs}
    (hsp16 : sp0.toNat % 16 = 0) (hstk80 : stkBs.length = 80)
    (hsp : rb.sp = sp0) (hx30 : rb.x30 = retPc) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
          erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (sp0 - 80#64) (.own 1) stkBs ∗
          ptsToBytes gDataAddr (.own 1) (List.replicate 65536 0#8) ∗
          (∀ rb1 : MachineRegs,
            ⌜rb1.sp = sp0 - 80#64 ∧ rb1.x0 = BitVec.ofNat 64 (stdinBs.take 65536).length⌝ -∗
            regsOwnAt mainTid rb1 -∗ exclMonAt mainTid none -∗
            ptsToBytes gDataAddr (.own 1) (stdinBs.take 65536 ++ (List.replicate 65536 0#8).drop (stdinBs.take 65536).length) -∗
            mainSavedStack (sp0 - 80#64) retPc rb.x27 rb.x26 rb.x25 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 -∗
            wpStop Program.pureMem stop mainTid ⊤ 0x10104bc#64)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ cMainPc := by
  let sp1 := sp0 - 80#64
  have hsp1_al : sp1.toNat % 16 = 0 := mod16_sub_const hsp16 80#64 rfl
  mt_start as ⟨#hRT, ⟨#hMC, ⟨#hEr, ⟨hRegs, ⟨hEx, ⟨hIn, ⟨hStk, ⟨hGData, hK⟩⟩⟩⟩⟩⟩⟩⟩
  -- Unpack 80-byte main stack frame into 10 64-bit slots
  mt_apply (entails_cut (ptsToBytes80_to_slots sp1 stkBs hstk80))
  mt_splitl [hStk]; (focus mt_exact hStk)
  mt_intro ⟨%s0, ⟨%s1, ⟨%s2, ⟨%s3, ⟨%s4, ⟨%s5, ⟨%s6, ⟨%s7, ⟨%s8, ⟨%s9,
    ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, hS9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0: `stp x30, x27, [sp, #-0x50]!`
  have hc0 : codeWords (Extra := MutexKvExtra) cMainPc cMainWords ⊢ codeWord 0x1010498#64 0xa9bb6ffe#32 :=
    codeWords_lookup 0 rfl rfl
  mt_apply (wpStop_stp64_preIdx (pc := 0x1010498#64) (ea := sp1) (off := -0x50#64)
    (word := 0xa9bb6ffe#32) (old1 := s0) (old2 := s1) (rn := .sp) (rt1 := .x30) (rt2 := .x27)
    (rb := rb) (r := none) rfl (by decide) (fun _ => by rw [hsp]; exact hsp16)
    (by simp only [sp1, MachineRegs.readReg64, hsp, BitVec.sub_eq_add_neg]))
  mt_splitl []; (focus (mt_apply hc0; mt_exact hMC))
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS0]; (focus mt_exact hS0)
  mt_splitl [hS1]; (focus mt_exact hS1)
  mt_intro hRegs hEx hS0 hS1
  let rb0 := rb.writeReg64 .sp sp1
  -- 1..3: `nop; adr x0, g_data; mov w1, #65536`
  mkv_pure hMC hEr hRegs 1 0x10104a0#64 (ev_nop 0x101049c#64 rb0)
  mkv_pure hMC hEr hRegs 2 0x10104a4#64 (ev_adr_x0_gData rb0)
  let rb2 := rb0.writeReg64 .x0 gDataAddr
  mkv_pure hMC hEr hRegs 3 0x10104a8#64 (ev_mov_w1_65536 0x10104a4#64 rb2)
  let rb3 := rb2.writeReg64 .x1 65536#64
  -- 4..7: save `x26..x19`
  mt_apply (wpStop_cw_stp64_offset (ea := sp1 + 16#64) (ea2 := sp1 + 24#64)
    (old1 := s2) (old2 := s3) (rb := rb3) (r := none)
    4 0x10104a8#64 0x10104ac#64 0xa90167fa#32 .sp .x26 .x25 16#64
    (fun _ => by reg_proj [rb3, rb2, rb0, hsp1_al])
    (by reg_proj [rb3, rb2, rb0]) (bv64_add_const sp1 16#64 8#64 24#64 rfl) (by decide))
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS2]; (focus mt_exact hS2)
  mt_splitl [hS3]; (focus mt_exact hS3)
  mt_intro hRegs hEx hS2 hS3
  mt_apply (wpStop_cw_stp64_offset (ea := sp1 + 32#64) (ea2 := sp1 + 40#64)
    (old1 := s4) (old2 := s5) (rb := rb3) (r := none)
    5 0x10104ac#64 0x10104b0#64 0xa9025ff8#32 .sp .x24 .x23 32#64
    (fun _ => by reg_proj [rb3, rb2, rb0, hsp1_al])
    (by reg_proj [rb3, rb2, rb0]) (bv64_add_const sp1 32#64 8#64 40#64 rfl) (by decide))
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS4]; (focus mt_exact hS4)
  mt_splitl [hS5]; (focus mt_exact hS5)
  mt_intro hRegs hEx hS4 hS5
  mt_apply (wpStop_cw_stp64_offset (ea := sp1 + 48#64) (ea2 := sp1 + 56#64)
    (old1 := s6) (old2 := s7) (rb := rb3) (r := none)
    6 0x10104b0#64 0x10104b4#64 0xa90357f6#32 .sp .x22 .x21 48#64
    (fun _ => by reg_proj [rb3, rb2, rb0, hsp1_al])
    (by reg_proj [rb3, rb2, rb0]) (bv64_add_const sp1 48#64 8#64 56#64 rfl) (by decide))
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS6]; (focus mt_exact hS6)
  mt_splitl [hS7]; (focus mt_exact hS7)
  mt_intro hRegs hEx hS6 hS7
  mt_apply (wpStop_cw_stp64_offset (ea := sp1 + 64#64) (ea2 := sp1 + 72#64)
    (old1 := s8) (old2 := s9) (rb := rb3) (r := none)
    7 0x10104b4#64 0x10104b8#64 0xa9044ff4#32 .sp .x20 .x19 64#64
    (fun _ => by reg_proj [rb3, rb2, rb0, hsp1_al])
    (by reg_proj [rb3, rb2, rb0]) (bv64_add_const sp1 64#64 8#64 72#64 rfl) (by decide))
  mt_splitl []; (focus mt_exact hMC)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hS8]; (focus mt_exact hS8)
  mt_splitl [hS9]; (focus mt_exact hS9)
  mt_intro hRegs hEx hS8 hS9
  -- 8: `bl mt_read_stdin_limit`
  mkv_pure hMC hEr hRegs 8 readStdinPc (ev_bl_read_stdin rb3)
  let rbRead := rb3.writeReg64 .x30 0x10104bc#64
  have hReadSpec := rt.read_stdin_limit_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (buf := gDataAddr) (rb := rbRead)
    (rem := stdinBs) (oldBuf := List.replicate 65536 0#8) (limit := 65536) (r := none)
    (by reg_proj [rbRead, rb3, rb2])
    (by reg_proj [rbRead, rb3])
    (by rw [List.length_replicate]) (by decide) (by rw [List.length_replicate]; decide)
  dsimp only at hReadSpec
  mt_apply hReadSpec
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hIn]; (focus mt_exact hIn)
  mt_splitl [hGData]; (focus mt_exact hGData)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_intro %rb1 %hReadRes hRegs _ hDataBuf hEx
  rcases hReadRes with ⟨hcal1, hx0_1⟩
  have hpc1 : rbRead.x30 = 0x10104bc#64 := by reg_proj [rbRead]
  rw [hpc1]
  have hProps : rb1.sp = sp0 - 80#64 ∧ rb1.x0 = BitVec.ofNat 64 (stdinBs.take 65536).length :=
    ⟨by rw [hcal1.sp_eq]; reg_proj [rbRead, rb3, rb2, rb0, sp1], hx0_1⟩
  rw [show rb.readReg64 .x30 = retPc by reg_proj [hx30],
      show rb.readReg64 .x27 = rb.x27 by reg_proj [],
      show rb3.readReg64 .x26 = rb.x26 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x25 = rb.x25 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x24 = rb.x24 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x23 = rb.x23 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x22 = rb.x22 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x21 = rb.x21 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x20 = rb.x20 by reg_proj [rb3, rb2, rb0],
      show rb3.readReg64 .x19 = rb.x19 by reg_proj [rb3, rb2, rb0]]
  mt_apply (entails_cut (pure_intro (PROP := MtIPropFor MutexKvExtra) hProps))
  mt_splitl []; (focus mt_frame); mt_intro hPropsP
  mt_specialize hK with %rb1 hPropsP hRegs hEx hDataBuf
  mt_apply hK
  unfold mainSavedStack
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS2]; · mt_exact hS2
  mt_splitl [hS3]; · mt_exact hS3
  mt_splitl [hS4]; · mt_exact hS4
  mt_splitl [hS5]; · mt_exact hS5
  mt_splitl [hS6]; · mt_exact hS6
  mt_splitl [hS7]; · mt_exact hS7
  mt_splitl [hS8]; · mt_exact hS8
  mt_exact hS9

/-- Full parametric Hoare triple for `c_main()` at `0x1010498`. -/
public theorem c_main_spec
    (rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {stdinBs stkBs : List (BitVec 8)} {sp0 retPc : BitVec 64}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    {rb : MachineRegs}
    (hsp16 : sp0.toNat % 16 = 0)
    (hstk80 : stkBs.length = 80)
    (hsp : rb.sp = sp0)
    (hx30 : rb.x30 = retPc) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := MutexKvExtra) kvIncLockedPc kvIncLockedWords ∗
          codeWords (Extra := MutexKvExtra) kvGetLockedPc kvGetLockedWords ∗
          codeWords (Extra := MutexKvExtra) kvWorkerPc kvWorkerWords ∗
          codeWords (Extra := MutexKvExtra) cMainPc cMainWords ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid dqTp tp ∗
          ownMtFrag (atTid mainTid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid mainTid (fragSigMask sm)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (sp0 - 80#64) (.own 1) stkBs ∗
          ptsToBytes gKvAddr (.own 1) (List.replicate 786432 0#8) ∗
          ptsToBytes gKeysAddr (.own 1) (List.replicate 131072 0#8) ∗
          ptsToBytes gKvMuAddr (.own 1) (List.replicate 4 0#8) ∗
          ptsToBytes gWgAddr (.own 1) (List.replicate 4 0#8) ∗
          ptsToBytes gDataAddr (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes gArgsAddr (.own 1) (List.replicate 64 0#8) ∗
          ptsToBytes gStacksAddr (.own 1) (List.replicate 32768 0#8) ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ cMainPc := by
  let sp1 := sp0 - 80#64
  have hsp1_al : sp1.toNat % 16 = 0 := mod16_sub_const hsp16 80#64 rfl
  mt_start as ⟨#hRT, ⟨#hIncC, ⟨#hGetC, ⟨#hWC, ⟨#hMC, ⟨#hEr, ⟨hSingle,
    ⟨hRegs, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨hStk, ⟨hGKv, ⟨hGKeys, ⟨hGMu, ⟨hGWg, ⟨hGData, ⟨hGArgs, ⟨hGStks, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (c_main_prologue_and_read rt (stdinBs := stdinBs) (stkBs := stkBs) hsp16 hstk80 hsp hx30)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hMC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hGData]; · mt_exact hGData
  mt_intro %rb1 %hReadProps hRegs hEx hDataBuf hSaved
  rcases hReadProps with ⟨hsp1_eq, hx0_1⟩
  let got := stdinBs.take 65536
  have hgot_le : got.length ≤ 65536 := List.length_take_le _ _
  let n := got.length / 4
  have hn_le : n ≤ 16384 := by omega
  -- 9: `lsr x23, x0, #2`
  mkv_pure hMC hEr hRegs 9 0x10104c0#64 (ev_lsr_x23_x0_2 0x10104bc#64 rb1)
  let rb9 := rb1.writeReg64 .x23 (rb1.readReg64 .x0 >>> (2 : Nat))
  have hlsr_eq : rb1.x0 >>> (2 : Nat) = BitVec.ofNat 64 n := by
    rw [hx0_1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
    dsimp only [got] at hgot_le
    dsimp only [n, got]
    omega
  -- 10: `cbz x23, 0x10105fc`
  by_cases hn0 : n = 0
  · -- Early return when `n = 0`!
    mkv_pure hMC hEr hRegs 10 0x10105fc#64 (ev_cbz_x23_taken rb9 (by reg_proj [rb9, hlsr_eq, hn0]))
    mt_apply (c_main_epilogue_bundle (sp1 := sp1) (retPc := retPc)
      (v1 := rb.x27) (v2 := rb.x26) (v3 := rb.x25) (v4 := rb.x24) (v5 := rb.x23)
      (v6 := rb.x22) (v7 := rb.x21) (v8 := rb.x20) (v9 := rb.x19) (rb := rb9)
      (by reg_proj [rb9, hsp1_eq, sp1]) hsp1_al)
    mt_splitl []; · mt_exact hMC
    mt_splitl []; · mt_exact hEr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hRet
  · -- Non-empty case: `1 ≤ n ≤ 16384`
    have hn_pos : 0 < n := by omega
    have hn_nz : rb9.readReg64 .x23 ≠ 0#64 := by
      have hrb9_23 : rb9.readReg64 .x23 = BitVec.ofNat 64 n := by
        reg_proj [rb9, hlsr_eq]
      rw [hrb9_23]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
      omega
    mkv_pure hMC hEr hRegs 10 0x10104c4#64 (ev_cbz_x23_notTaken rb9 hn_nz)
    -- 11..17: setup parse loop (`x20 := len`, `x24 := 0`, `x8 := g_data`, `x9 := g_keys`, `x10 := n`)
    mkv_pure hMC hEr hRegs 11 0x10104c8#64 (ev_mov_x20_x0 0x10104c4#64 rb9)
    let rb11 := rb9.writeReg64 .x20 (rb9.readReg64 .x0)
    mkv_pure hMC hEr hRegs 12 0x10104cc#64 (ev_mov_x24_xzr 0x10104c8#64 rb11)
    let rb12 := rb11.writeReg64 .x24 0#64
    mkv_pure hMC hEr hRegs 13 0x10104d0#64 (ev_nop 0x10104cc#64 rb12)
    mkv_pure hMC hEr hRegs 14 0x10104d4#64 (ev_adr_x8_gData rb12)
    let rb14 := rb12.writeReg64 .x8 gDataAddr
    mkv_pure hMC hEr hRegs 15 0x10104d8#64 (ev_nop 0x10104d4#64 rb14)
    mkv_pure hMC hEr hRegs 16 0x10104dc#64 (ev_adr_x9_gKeys rb14)
    let rb16 := rb14.writeReg64 .x9 gKeysAddr
    mkv_pure hMC hEr hRegs 17 0x10104e0#64 (ev_mov_x10_x23 0x10104dc#64 rb16)
    let rb17 := rb16.writeReg64 .x10 (rb16.readReg64 .x23)
    -- Convert `g_keys` zero bytes to `bigSepRange 0 16384`, split at `n`
    mt_apply (entails_cut (ptsToBytes_rep8_to_bigSepRange gKeysAddr 16384 (by decide)))
    mt_splitl [hGKeys]; (focus (rw [show 8 * 16384 = 131072 from rfl]; mt_exact hGKeys))
    mt_intro hKeys16k
    mt_apply (entails_cut (bigSepRange_append (Extra := MutexKvExtra) 0 n (16384 - n)
      (fun j => ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * j)) (.own 1) 0#64)).1)
    mt_splitl [hKeys16k]; (focus (rw [show n + (16384 - n) = 16384 by omega]; mt_exact hKeys16k))
    mt_intro ⟨hKeysN, _⟩
    -- Run Loop 1 (`c_main_parse_loop`)
    let dataBuf := got ++ (List.replicate 65536 0#8).drop got.length
    have hdbLen : dataBuf.length = 65536 := by
      simp only [dataBuf, List.length_append, List.length_drop, List.length_replicate]; omega
    mt_apply (c_main_parse_loop n 0 dataBuf 0#64 rb17 none hn_pos hn_le
      (by rw [hdbLen]; omega) (Nat.le_of_eq hdbLen)
      (by reg_proj [rb17, rb16, rb14]; rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (by reg_proj [rb17, rb16]; rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (by reg_proj [rb17, rb16, rb14, rb12, rb11, rb9, hlsr_eq])
      (by reg_proj [rb17, rb16, rb14, rb12]))
    mt_splitl []; (focus mt_exact hMC)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hDataBuf]; (focus (rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; mt_exact hDataBuf))
    mt_splitl [hKeysN]; (focus mt_exact hKeysN)
    mt_intro %rbP %keys %hParseRes hRegs hEx hKeysParsed
    rcases hParseRes with ⟨hkeys_len, hx24_P, hx20_P, hx23_P, hsp_P⟩
    have hx20_P_val : rbP.x20 = BitVec.ofNat 64 got.length := by
      rw [hx20_P]; reg_proj [rb17, rb16, rb14, rb12, rb11, rb9, hx0_1, got]
    have hx23_P_val : rbP.x23 = BitVec.ofNat 64 n := by
      rw [hx23_P]; reg_proj [rb17, rb16, rb14, rb12, rb11, rb9, hlsr_eq]
    have hx24_P_val : rbP.x24 = sumU64 keys := by simpa using hx24_P
    have hsp_P_val : rbP.sp = sp1 := by
      rw [hsp_P]; reg_proj [rb17, rb16, rb14, rb12, rb11, rb9, hsp1_eq, sp1]
    -- Normalize `j - 0 = j` in `hKeysParsed`
    simp only [Nat.sub_zero]
    mt_apply (c_main_run_workers rt (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm)
      hn_pos hn_le hgot_le rfl hkeys_len hx20_P_val hx23_P_val hx24_P_val hsp_P_val)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hIncC)
    mt_splitl []; (focus mt_exact hGetC)
    mt_splitl []; (focus mt_exact hWC)
    mt_splitl []; (focus mt_exact hMC)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hSingle]; (focus mt_exact hSingle)
    mt_splitl [hRegs]; (focus mt_exact hRegs)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hTp]; (focus mt_exact hTp)
    mt_splitl [hSas]; (focus mt_exact hSas)
    mt_splitl [hSm]; (focus mt_exact hSm)
    mt_splitl [hGKv]; (focus mt_exact hGKv)
    mt_splitl [hKeysParsed]; (focus mt_exact hKeysParsed)
    mt_splitl [hGMu]; (focus mt_exact hGMu)
    mt_splitl [hGWg]; (focus mt_exact hGWg)
    mt_splitl [hGArgs]; (focus mt_exact hGArgs)
    mt_splitl [hGStks]; (focus mt_exact hGStks)
    mt_intro %rbV %hspV hRegs
    mt_apply (c_main_epilogue_bundle (sp1 := sp1) (retPc := retPc)
      (v1 := rb.x27) (v2 := rb.x26) (v3 := rb.x25) (v4 := rb.x24) (v5 := rb.x23)
      (v6 := rb.x22) (v7 := rb.x21) (v8 := rb.x20) (v9 := rb.x19) (rb := rbV) hspV hsp1_al)
    mt_splitl []; · mt_exact hMC
    mt_splitl []; · mt_exact hEr
    mt_splitl [hRegs]; · mt_exact hRegs
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hRet

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
