/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs

import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Logic.Hoare
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# ALU, Test, Mov, & Unary Lowering Soundness (`ProofLib.X86.Lowering.CertAluMem`)

Soundness of `stepAluInsn?`, `stepTestInsn?`, `stepMovInsn?`, `stepMovzxInsn?`, `stepMovsxInsn?`,
`stepMovsxdInsn?`, `stepLeaInsn?`, `stepAluExtInsn?`, `stepTestMemInsn?`, and `stepUnaryInsn?`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 Reg8 XmmReg CondCode X86Regs OpSize baseDispAddr)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

set_option hygiene false in
local macro "split_step" : tactic => `(tactic| (split at hStep <;> try contradiction))
set_option hygiene false in
local macro "unpack_step" : tactic =>
  `(tactic| (simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩))

private theorem cert_computeArith8_flags (isAdd : Bool) (a8 b8 : BitVec 8) (df : Bool) :
    let res8 := if isAdd then a8 + b8 else a8 - b8
    let pair := if isAdd then X86.computeAdd .B8 (a8.zeroExtend 64) (b8.zeroExtend 64) false df
                else X86.computeSub .B8 (a8.zeroExtend 64) (b8.zeroExtend 64) false df
    pair.1 = res8.zeroExtend 64 ∧
    pair.2.cf = evalOvfPred (if isAdd then .addU else .subU) .w8 a8 b8 ∧
    pair.2.pf = (bvPopcnt res8 % 2 == 0) ∧
    pair.2.zf = (res8 == 0#8) ∧
    pair.2.sf = evalCmpPred .slt .w8 res8 0#8 ∧
    pair.2.of = evalOvfPred (if isAdd then .addS else .subS) .w8 a8 b8 ∧
    pair.2.df = df := by
  have hAM : a8.zeroExtend 64 &&& 0x00000000000000ff#64 = a8.zeroExtend 64 := by
    rw [cert_and_mask8, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide)]
  have hBM : b8.zeroExtend 64 &&& 0x00000000000000ff#64 = b8.zeroExtend 64 := by
    rw [cert_and_mask8, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide)]
  cases isAdd
  · -- sub
    have hRes : (a8.zeroExtend 64 - b8.zeroExtend 64 - 0#64) &&& 0x00000000000000ff#64 =
        (a8 - b8).zeroExtend 64 := by
      rw [BitVec.sub_zero, cert_and_mask8]; exact cert_zext_sub_mask (by decide) a8 b8
    have hT8 : ∀ x : BitVec 8, x.truncate 8 = x := fun x => BitVec.setWidth_eq x
    dsimp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, hAM, hBM, hRes, Nat.add_zero,
      cert_zext_toNat (by decide : 8 ≤ 64), cert_zext_trunc8 (by decide : 8 ≤ 8), hT8,
      cert_zext_eq_zero (by decide : 8 ≤ 64),
      cert_zext_getLsbD_last (by decide : 8 ≤ 64) _ (by decide)]
    exact ⟨trivial, cert_subU_cf_eq .w8 a8 b8, cert_parity8_eq (a8 - b8), trivial,
      cert_getLsbD_last_eq_slt .w8 (a8 - b8), cert_subS_of_eq .w8 a8 b8, trivial⟩
  · -- add
    have hRes : BitVec.ofNat 64 (a8.toNat + b8.toNat) &&& 0x00000000000000ff#64 =
        (a8 + b8).zeroExtend 64 := by rw [cert_and_mask8]; exact cert_zext_add_mask (by decide) a8 b8
    have hT8 : ∀ x : BitVec 8, x.truncate 8 = x := fun x => BitVec.setWidth_eq x
    dsimp only [X86.computeAdd, X86.opSizeMask, X86.OpSize.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, hAM, hBM, cert_zext_toNat (by decide : 8 ≤ 64),
      Nat.add_zero, hRes, cert_zext_trunc8 (by decide : 8 ≤ 8), hT8,
      cert_zext_eq_zero (by decide : 8 ≤ 64),
      cert_zext_getLsbD_last (by decide : 8 ≤ 64) _ (by decide)]
    exact ⟨trivial, cert_addU_cf_eq .w8 a8 b8, cert_parity8_eq (a8 + b8), trivial,
      cert_getLsbD_last_eq_slt .w8 (a8 + b8), cert_addS_of_eq .w8 a8 b8, trivial⟩

private theorem cert_computeArith32_flags (isAdd : Bool) (a32 b32 : BitVec 32) (df : Bool) :
    let res32 := if isAdd then a32 + b32 else a32 - b32
    let pair := if isAdd then X86.computeAdd .D32 (a32.zeroExtend 64) (b32.zeroExtend 64) false df
                else X86.computeSub .D32 (a32.zeroExtend 64) (b32.zeroExtend 64) false df
    pair.1 = res32.zeroExtend 64 ∧
    pair.2.cf = evalOvfPred (if isAdd then .addU else .subU) .w32 a32 b32 ∧
    pair.2.pf = (bvPopcnt (res32.truncate 8) % 2 == 0) ∧
    pair.2.zf = (res32 == 0#32) ∧
    pair.2.sf = evalCmpPred .slt .w32 res32 0#32 ∧
    pair.2.of = evalOvfPred (if isAdd then .addS else .subS) .w32 a32 b32 ∧
    pair.2.df = df := by
  have hAM : a32.zeroExtend 64 &&& 0x00000000ffffffff#64 = a32.zeroExtend 64 := by
    rw [cert_and_mask32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide)]
  have hBM : b32.zeroExtend 64 &&& 0x00000000ffffffff#64 = b32.zeroExtend 64 := by
    rw [cert_and_mask32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide)]
  cases isAdd
  · have hRes : (a32.zeroExtend 64 - b32.zeroExtend 64 - 0#64) &&& 0x00000000ffffffff#64 =
        (a32 - b32).zeroExtend 64 := by
      rw [BitVec.sub_zero, cert_and_mask32]; exact cert_zext_sub_mask (by decide) a32 b32
    dsimp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, hAM, hBM, hRes, Nat.add_zero,
      cert_zext_toNat (by decide : 32 ≤ 64), cert_zext_trunc8 (by decide : 8 ≤ 32),
      cert_zext_eq_zero (by decide : 32 ≤ 64),
      cert_zext_getLsbD_last (by decide : 32 ≤ 64) _ (by decide)]
    exact ⟨trivial, cert_subU_cf_eq .w32 a32 b32, cert_parity8_eq ((a32 - b32).truncate 8), trivial,
      cert_getLsbD_last_eq_slt .w32 (a32 - b32), cert_subS_of_eq .w32 a32 b32, trivial⟩
  · have hRes : BitVec.ofNat 64 (a32.toNat + b32.toNat) &&& 0x00000000ffffffff#64 =
        (a32 + b32).zeroExtend 64 := by rw [cert_and_mask32]; exact cert_zext_add_mask (by decide) a32 b32
    dsimp only [X86.computeAdd, X86.opSizeMask, X86.OpSize.bits]
    simp only [Bool.false_eq_true, ↓reduceIte, hAM, hBM, cert_zext_toNat (by decide : 32 ≤ 64),
      Nat.add_zero, hRes, cert_zext_trunc8 (by decide : 8 ≤ 32),
      cert_zext_eq_zero (by decide : 32 ≤ 64),
      cert_zext_getLsbD_last (by decide : 32 ≤ 64) _ (by decide)]
    exact ⟨trivial, cert_addU_cf_eq .w32 a32 b32, cert_parity8_eq ((a32 + b32).truncate 8), trivial,
      cert_getLsbD_last_eq_slt .w32 (a32 + b32), cert_addS_of_eq .w32 a32 b32, trivial⟩

private theorem cert_computeSub16_flags (a16 b16 : BitVec 16) (df : Bool) :
    let res16 := a16 - b16
    let pair := X86.computeSub .W16 (a16.zeroExtend 64) (b16.zeroExtend 64) false df
    pair.1 = res16.zeroExtend 64 ∧
    pair.2.cf = evalOvfPred .subU .w16 a16 b16 ∧
    pair.2.pf = (bvPopcnt (res16.truncate 8) % 2 == 0) ∧
    pair.2.zf = (res16 == 0#16) ∧
    pair.2.sf = evalCmpPred .slt .w16 res16 0#16 ∧
    pair.2.of = evalOvfPred .subS .w16 a16 b16 ∧
    pair.2.df = df := by
  have hAM : a16.zeroExtend 64 &&& 0x000000000000ffff#64 = a16.zeroExtend 64 := by
    rw [cert_and_mask16, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide)]
  have hBM : b16.zeroExtend 64 &&& 0x000000000000ffff#64 = b16.zeroExtend 64 := by
    rw [cert_and_mask16, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide)]
  have hRes : (a16.zeroExtend 64 - b16.zeroExtend 64 - 0#64) &&& 0x000000000000ffff#64 =
      (a16 - b16).zeroExtend 64 := by
    rw [BitVec.sub_zero, cert_and_mask16]; exact cert_zext_sub_mask (by decide) a16 b16
  dsimp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, hAM, hBM, hRes, Nat.add_zero,
    cert_zext_toNat (by decide : 16 ≤ 64), cert_zext_trunc8 (by decide : 8 ≤ 16),
    cert_zext_eq_zero (by decide : 16 ≤ 64),
    cert_zext_getLsbD_last (by decide : 16 ≤ 64) _ (by decide)]
  exact ⟨trivial, cert_subU_cf_eq .w16 a16 b16, cert_parity8_eq ((a16 - b16).truncate 8), trivial,
    cert_getLsbD_last_eq_slt .w16 (a16 - b16), cert_subS_of_eq .w16 a16 b16, trivial⟩

private theorem cert_computeLogic_flags8 (r8 : BitVec 8) (df : Bool) :
    let rf := (X86.computeLogicFlags .B8 (r8.zeroExtend 64) df).1
    rf.cf = false ∧ rf.pf = (bvPopcnt r8 % 2 == 0) ∧ rf.zf = (r8 == 0#8) ∧
    rf.sf = evalCmpPred .slt .w8 r8 0#8 ∧ rf.of = false ∧ rf.df = df := by
  have hRM : r8.zeroExtend 64 &&& 0x00000000000000ff#64 = r8.zeroExtend 64 := by
    rw [cert_and_mask8, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide)]
  have hT8 : r8.truncate 8 = r8 := BitVec.setWidth_eq r8
  dsimp only [X86.computeLogicFlags, X86.opSizeMask, X86.OpSize.bits]
  simp only [hRM, cert_zext_trunc8 (by decide : 8 ≤ 8), hT8,
    cert_zext_eq_zero (by decide : 8 ≤ 64),
    cert_zext_getLsbD_last (by decide : 8 ≤ 64) _ (by decide)]
  exact ⟨trivial, cert_parity8_eq r8, trivial, cert_getLsbD_last_eq_slt .w8 r8, trivial, trivial⟩
private theorem cert_computeLogic_flags16 (r16 : BitVec 16) (df : Bool) :
    let rf := (X86.computeLogicFlags .W16 (r16.zeroExtend 64) df).1
    rf.cf = false ∧ rf.pf = (bvPopcnt (r16.truncate 8) % 2 == 0) ∧ rf.zf = (r16 == 0#16) ∧
    rf.sf = evalCmpPred .slt .w16 r16 0#16 ∧ rf.of = false ∧ rf.df = df := by
  have hRM : r16.zeroExtend 64 &&& 0x000000000000ffff#64 = r16.zeroExtend 64 := by
    rw [cert_and_mask16, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide)]
  dsimp only [X86.computeLogicFlags, X86.opSizeMask, X86.OpSize.bits]
  simp only [hRM, cert_zext_trunc8 (by decide : 8 ≤ 16), cert_zext_eq_zero (by decide : 16 ≤ 64),
    cert_zext_getLsbD_last (by decide : 16 ≤ 64) _ (by decide)]
  exact ⟨trivial, cert_parity8_eq (r16.truncate 8), trivial, cert_getLsbD_last_eq_slt .w16 r16, trivial, trivial⟩
private theorem cert_computeLogic_flags32 (r32 : BitVec 32) (df : Bool) :
    let rf := (X86.computeLogicFlags .D32 (r32.zeroExtend 64) df).1
    rf.cf = false ∧ rf.pf = (bvPopcnt (r32.truncate 8) % 2 == 0) ∧ rf.zf = (r32 == 0#32) ∧
    rf.sf = evalCmpPred .slt .w32 r32 0#32 ∧ rf.of = false ∧ rf.df = df := by
  have hRM : r32.zeroExtend 64 &&& 0x00000000ffffffff#64 = r32.zeroExtend 64 := by
    rw [cert_and_mask32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide)]
  dsimp only [X86.computeLogicFlags, X86.opSizeMask, X86.OpSize.bits]
  simp only [hRM, cert_zext_trunc8 (by decide : 8 ≤ 32), cert_zext_eq_zero (by decide : 32 ≤ 64),
    cert_zext_getLsbD_last (by decide : 32 ≤ 64) _ (by decide)]
  exact ⟨trivial, cert_parity8_eq (r32.truncate 8), trivial, cert_getLsbD_last_eq_slt .w32 r32, trivial, trivial⟩
private theorem cert_computeLogic_flags64 (r64 : BitVec 64) (df : Bool) :
    let rf := (X86.computeLogicFlags .Q64 r64 df).1
    rf.cf = false ∧ rf.pf = (bvPopcnt (r64.truncate 8) % 2 == 0) ∧ rf.zf = (r64 == 0#64) ∧
    rf.sf = evalCmpPred .slt .w64 r64 0#64 ∧ rf.of = false ∧ rf.df = df := by
  dsimp only [X86.computeLogicFlags, X86.opSizeMask, X86.OpSize.bits]
  simp only [cert_and_mask64]
  exact ⟨trivial, cert_parity8_eq (r64.truncate 8), trivial, cert_getLsbD_last_eq_slt .w64 r64, trivial, trivial⟩

set_option hygiene false in
local macro "alu_l1_rule" r:ident : tactic =>
  `(tactic| (split_step; split_step; rename_i vD vS hD hS; unpack_step; rw [symAluFlags_toMap]; exact $r ctx hext hpos hle15 hdec hD hS))
set_option hygiene false in
local macro "alu_l1_rule1" r:ident : tactic =>
  `(tactic| (split_step; split_step; rename_i vD hD; unpack_step; rw [symAluFlags_toMap]; exact $r ctx hext hpos hle15 hdec hD))
set_option hygiene false in
local macro "alu_logic64_imm" f:term : tactic =>
  `(tactic| (
    rename_i d imm; split_step; split_step; rename_i vD hD; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := true) hext hpos hle15 hdec
      (fun rb => let r := $f (rb.readReg64 d) imm; (r, (X86.computeLogicFlags .Q64 r rb.rflags.df).1))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize,
          X86.opSizeMask, cert_and_mask64, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeLogic_flags64 ($f (rb.readReg64 d) imm) rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu64ImmLogicOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))
set_option hygiene false in
local macro "alu_logic32_reg" f:term : tactic =>
  `(tactic| (
    refine cert_l1_alu_flags ctx (afUndef := true) hext hpos hle15 hdec
      (fun rb => let r32 := $f ((rb.readReg64 d).truncate 32) ((rb.readReg64 sR).truncate 32)
        (r32.zeroExtend 64, (X86.computeLogicFlags .D32 (r32.zeroExtend 64) rb.rflags.df).1))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86.opSizeMask, cert_and_mask32,
          trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeLogic_flags32 ($f ((rb.readReg64 d).truncate 32) ((rb.readReg64 sR).truncate 32)) rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu32LogicOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))
set_option hygiene false in
local macro "alu_logic32_imm" f:term : tactic =>
  `(tactic| (
    rename_i d imm; split_step; split_step; rename_i vD hD; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := true) hext hpos hle15 hdec
      (fun rb => let r32 := $f ((rb.readReg64 d).truncate 32) (imm.truncate 32)
        (r32.zeroExtend 64, (X86.computeLogicFlags .D32 (r32.zeroExtend 64) rb.rflags.df).1))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86.opSizeMask, cert_and_mask32,
          trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeLogic_flags32 ($f ((rb.readReg64 d).truncate 32) (imm.truncate 32)) rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu32ImmLogicOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))
set_option hygiene false in
local macro "alu_arith8_reg" isAdd:ident "," cfFn:ident "," opFn:term : tactic =>
  `(tactic| (
    rename_i d sR; split_step; rename_i hCond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    split_step; rename_i vD vS hD hS; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := false) hext hpos hle15 hdec
      (fun rb => let a8 := (rb.readReg64 d.toReg64).truncate 8; let b8 := (rb.readReg64 sR.toReg64).truncate 8
        let p := $cfFn .B8 (a8.zeroExtend 64) (b8.zeroExtend 64) false rb.rflags.df
        (bvInsertBits 0 8 (rb.readReg64 d.toReg64) (($opFn a8 b8).zeroExtend 64), p.2))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        have h1 := (cert_computeArith8_flags $isAdd ((s.readReg64 d.toReg64).truncate 8) ((s.readReg64 sR.toReg64).truncate 8) s.rflags.df).1
        simp only [Bool.false_eq_true, ↓reduceIte, X86.CpuState.readReg64] at h1
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, cert_readReg8_low s hCond.1.2,
          cert_readReg8_low s hCond.2, cert_writeReg8_low s hCond.1.2, h1,
          trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64, X86.RFlagsMask.none]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeArith8_flags $isAdd ((rb.readReg64 d.toReg64).truncate 8) ((rb.readReg64 sR.toReg64).truncate 8) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hcf hpf hzf hsf hof
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu8ArithOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))
set_option hygiene false in
local macro "alu_logic8_reg" f:term : tactic =>
  `(tactic| (
    rename_i d sR; split_step; rename_i hCond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    split_step; rename_i vD vS hD hS; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := true) hext hpos hle15 hdec
      (fun rb => let r8 := $f ((rb.readReg64 d.toReg64).truncate 8) ((rb.readReg64 sR.toReg64).truncate 8)
        (bvInsertBits 0 8 (rb.readReg64 d.toReg64) (r8.zeroExtend 64), (X86.computeLogicFlags .B8 (r8.zeroExtend 64) rb.rflags.df).1))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, cert_readReg8_low s hCond.1.2, cert_readReg8_low s hCond.2,
          cert_writeReg8_low s hCond.1.2, X86.opSizeMask, cert_and_mask8,
          trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeLogic_flags8 ($f ((rb.readReg64 d.toReg64).truncate 8) ((rb.readReg64 sR.toReg64).truncate 8)) rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu8LogicOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))
set_option hygiene false in
local macro "alu_arith8_imm" isAdd:ident "," cfFn:ident "," opFn:term : tactic =>
  `(tactic| (
    rename_i d imm; split_step; rename_i hCond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    split_step; rename_i vD hD; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := false) hext hpos hle15 hdec
      (fun rb => let a8 := (rb.readReg64 d.toReg64).truncate 8; let b8 := imm.truncate 8
        let p := $cfFn .B8 (a8.zeroExtend 64) (b8.zeroExtend 64) false rb.rflags.df
        (bvInsertBits 0 8 (rb.readReg64 d.toReg64) (($opFn a8 b8).zeroExtend 64), p.2))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        have h1 := (cert_computeArith8_flags $isAdd ((s.readReg64 d.toReg64).truncate 8) (imm.truncate 8) s.rflags.df).1
        simp only [Bool.false_eq_true, ↓reduceIte, X86.CpuState.readReg64] at h1
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, cert_readReg8_low s hCond.2, cert_writeReg8_low s hCond.2,
          X86.opSizeMask, cert_and_mask8, h1,
          trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64, X86.RFlagsMask.none]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeArith8_flags $isAdd ((rb.readReg64 d.toReg64).truncate 8) (imm.truncate 8) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hcf hpf hzf hsf hof
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu8ImmArithOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))
set_option hygiene false in
local macro "alu_logic8_imm" f:term : tactic =>
  `(tactic| (
    rename_i d imm; split_step; rename_i hCond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    split_step; rename_i vD hD; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := true) hext hpos hle15 hdec
      (fun rb => let r8 := $f ((rb.readReg64 d.toReg64).truncate 8) (imm.truncate 8)
        (bvInsertBits 0 8 (rb.readReg64 d.toReg64) (r8.zeroExtend 64), (X86.computeLogicFlags .B8 (r8.zeroExtend 64) rb.rflags.df).1))
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, cert_readReg8_low s hCond.2, cert_writeReg8_low s hCond.2,
          X86.opSizeMask, cert_and_mask8,
          trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeLogic_flags8 ($f ((rb.readReg64 d.toReg64).truncate 8) (imm.truncate 8)) rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu8ImmLogicOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, rfl, by rw [hcf]; rfl, by rw [hpf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl⟩)))

/-- Soundness of `stepAluInsn?`. -/
public theorem stepAluInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : X86.AluOp} {sz : OpSize}
    {dst : X86.RmOperand} {src : X86.Operand}
    {m mNext : SymLocs} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu op sz dst src, bs.length))
    (hStep : stepAluInsn? m op sz dst src = some (expOps, nPush, mNext)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepAluInsn? at hStep
  split at hStep
  · alu_l1_rule l1_rule_add_reg64_reg64
  · alu_l1_rule l1_rule_sub_reg64_reg64
  · alu_l1_rule l1_rule_and_reg64_reg64
  · alu_l1_rule l1_rule_or_reg64_reg64
  · alu_l1_rule l1_rule_xor_reg64_reg64
  · split_step; split_step; rename_i vD vS vCf hD hS hCf; unpack_step
    rw [symAluFlags_toMap]; exact l1_rule_adc_reg64_reg64 ctx hext hpos hle15 hdec hD hS hCf
  · split_step; split_step; rename_i vD vS vCf hD hS hCf; unpack_step
    rw [symAluFlags_toMap]; exact l1_rule_sbb_reg64_reg64 ctx hext hpos hle15 hdec hD hS hCf
  · split_step; rename_i vD vS hD hS; unpack_step
    unfold symCmpFlags; rw [SymLocs.toMap_setMany, SymLocs.toMap_kill, SymLocs.toMap_shift]
    exact l1_rule_cmp_reg64_reg64 ctx hext hpos hle15 hdec hD hS
  · alu_l1_rule1 l1_rule_add_reg64_imm
  · alu_l1_rule1 l1_rule_sub_reg64_imm
  · alu_logic64_imm (· &&& ·)
  · alu_logic64_imm (· ||| ·)
  · alu_logic64_imm (· ^^^ ·)
  · -- cmp Q64 reg imm
    rename_i d imm; split_step; rename_i vD hD; unpack_step; unfold symCmpFlags
    refine cert_l1_cmp ctx hext hpos hle15 hdec
      (fun rb => (X86.computeSub .Q64 (rb.readReg64 d) imm false rb.rflags.df).2) (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.CpuState.readRegSize, X86.opSizeMask, cert_and_mask64,
          X86.EvalResult.pure, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        let a := rb.readReg64 d; let r := a - imm
        have hCf := cert_subU_cf_eq .w64 a imm; have hSf := cert_getLsbD_last_eq_slt .w64 r
        have hOf := cert_subS_of_eq .w64 a imm; have hPf := cert_parity8_eq (r.truncate 8)
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, cmpReg64ImmOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl,
          by simp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits, cert_and_mask64, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, a] at hCf ⊢; exact congrArg Val.bool hCf.symm,
          by simp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits, cert_and_mask64, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rfl,
          by simp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits, cert_and_mask64, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, a, r] at hSf ⊢; exact congrArg Val.bool hSf.symm,
          by simp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits, cert_and_mask64, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, a] at hOf ⊢; exact congrArg Val.bool hOf.symm,
          by simp only [X86.computeSub, X86.opSizeMask, X86.OpSize.bits, cert_and_mask64, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, a, r] at hPf ⊢; exact congrArg Val.bool hPf.symm⟩)
  · alu_l1_rule l1_rule_add_reg32_reg32
  · -- sub D32 reg reg
    rename_i d sR; split_step; split_step; rename_i vD vS hD hS; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := false) hext hpos hle15 hdec
      (fun rb => X86.computeSub .D32 (((rb.readReg64 d).truncate 32).zeroExtend 64) (((rb.readReg64 sR).truncate 32).zeroExtend 64) false rb.rflags.df)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        have h1 := (cert_computeArith32_flags false ((s.readReg64 d).truncate 32) ((s.readReg64 sR).truncate 32) s.rflags.df).1
        simp only [Bool.false_eq_true, ↓reduceIte, X86.CpuState.readReg64] at h1
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, h1,
          trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64, X86.RFlagsMask.none]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeArith32_flags false ((rb.readReg64 d).truncate 32) ((rb.readReg64 sR).truncate 32) rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, _⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 h5 h6
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu32ArithOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [h1]; rfl, by rw [h2]; rfl, by rw [h3]; rfl, by rw [h4]; rfl, by rw [h5]; rfl, by rw [h6]; rfl⟩)
  · rename_i d sR; split_step; split_step; rename_i vD vS hD hS; unpack_step; alu_logic32_reg (· &&& ·)
  · rename_i d sR; split_step; split_step; rename_i vD vS hD hS; unpack_step; alu_logic32_reg (· ||| ·)
  · -- xor D32 reg reg (self or general)
    rename_i d sR; split at hStep
    · contradiction
    · split at hStep
      · rename_i hSelf; have hEqR := reg64_toNat_inj (beq_iff_eq.mp hSelf); subst hEqR; unpack_step
        rw [symAluFlags_toMap]; exact l1_rule_xor_reg32_self ctx hext hpos hle15 hdec
      · split_step; rename_i vD vS hD hS; unpack_step; alu_logic32_reg (· ^^^ ·)
  · -- cmp D32 reg reg
    rename_i d sR; split_step; rename_i vD vS hD hS; unpack_step; unfold symCmpFlags
    refine cert_l1_cmp ctx hext hpos hle15 hdec
      (fun rb => (X86.computeSub .D32 (((rb.readReg64 d).truncate 32).zeroExtend 64) (((rb.readReg64 sR).truncate 32).zeroExtend 64) false rb.rflags.df).2)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.EvalResult.pure, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeArith32_flags false ((rb.readReg64 d).truncate 32) ((rb.readReg64 sR).truncate 32) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hcf hpf hzf hsf hof
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, cmpReg32Reg32Ops, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [hcf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl, by rw [hpf]; rfl⟩)
  · -- add D32 reg imm
    rename_i d imm; split_step; split_step; rename_i vD hD; unpack_step
    refine cert_l1_alu_flags ctx (afUndef := false) hext hpos hle15 hdec
      (fun rb => X86.computeAdd .D32 (((rb.readReg64 d).truncate 32).zeroExtend 64) ((imm.truncate 32).zeroExtend 64) false rb.rflags.df)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        have h1 := (cert_computeArith32_flags true ((s.readReg64 d).truncate 32) (imm.truncate 32) s.rflags.df).1
        simp only [↓reduceIte, X86.CpuState.readReg64] at h1
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32,
          X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86.opSizeMask, cert_and_mask32, h1,
          trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64, X86.RFlagsMask.none]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeArith32_flags true ((rb.readReg64 d).truncate 32) (imm.truncate 32) rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, _⟩
        simp only [↓reduceIte] at h1 h2 h3 h4 h5 h6
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, alu32ImmArithOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [h1]; rfl, by rw [h2]; rfl, by rw [h3]; rfl, by rw [h4]; rfl, by rw [h5]; rfl, by rw [h6]; rfl⟩)
  · alu_l1_rule1 l1_rule_sub_reg32_imm
  · alu_logic32_imm (· &&& ·)
  · alu_logic32_imm (· ||| ·)
  · alu_logic32_imm (· ^^^ ·)
  · split_step; rename_i vD hD; unpack_step
    unfold symCmpFlags; rw [SymLocs.toMap_setMany, SymLocs.toMap_kill, SymLocs.toMap_shift]
    exact l1_rule_cmp_reg32_imm ctx hext hpos hle15 hdec hD
  · -- cmp W16 reg reg
    rename_i d sR; split_step; rename_i vD vS hD hS; unpack_step; unfold symCmpFlags
    refine cert_l1_cmp ctx hext hpos hle15 hdec
      (fun rb => (X86.computeSub .W16 (((rb.readReg64 d).truncate 16).zeroExtend 64) (((rb.readReg64 sR).truncate 16).zeroExtend 64) false rb.rflags.df).2)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, X86.readOperand,
          X86.CpuState.readRegSize, X86.CpuState.readReg16, X86.EvalResult.pure, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeSub16_flags ((rb.readReg64 d).truncate 16) ((rb.readReg64 sR).truncate 16) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, cmpReg16Reg16Ops, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [hcf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl, by rw [hpf]; rfl⟩)
  · -- cmp W16 reg imm
    rename_i d imm; split_step; rename_i vD hD; unpack_step; unfold symCmpFlags
    refine cert_l1_cmp ctx hext hpos hle15 hdec
      (fun rb => (X86.computeSub .W16 (((rb.readReg64 d).truncate 16).zeroExtend 64) ((imm.truncate 16).zeroExtend 64) false rb.rflags.df).2)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, X86.readOperand,
          X86.CpuState.readRegSize, X86.CpuState.readReg16, X86.opSizeMask, cert_and_mask16, X86.EvalResult.pure, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeSub16_flags ((rb.readReg64 d).truncate 16) (imm.truncate 16) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, cmpReg16ImmOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [hcf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl, by rw [hpf]; rfl⟩)
  · alu_arith8_reg true, X86.computeAdd, (· + ·)
  · alu_arith8_reg false, X86.computeSub, (· - ·)
  · alu_logic8_reg (· &&& ·)
  · alu_logic8_reg (· ||| ·)
  · alu_logic8_reg (· ^^^ ·)
  · -- cmp B8 reg8 reg8
    rename_i d sR; split_step; rename_i hCond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    split_step; rename_i vD vS hD hS; unpack_step; unfold symCmp8Flags
    refine cert_l1_cmp ctx hext hpos hle15 hdec
      (fun rb => (X86.computeSub .B8 (((rb.readReg64 d.toReg64).truncate 8).zeroExtend 64) (((rb.readReg64 sR.toReg64).truncate 8).zeroExtend 64) false rb.rflags.df).2)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, X86.readOperand,
          cert_readReg8_low s hCond.1, cert_readReg8_low s hCond.2, X86.EvalResult.pure, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
        rcases cert_computeArith8_flags false ((rb.readReg64 d.toReg64).truncate 8) ((rb.readReg64 sR.toReg64).truncate 8) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hcf hpf hzf hsf hof
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, cmpReg8Reg8Ops, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [hcf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl, by rw [hpf]; rfl⟩)
  · alu_arith8_imm true, X86.computeAdd, (· + ·)
  · alu_arith8_imm false, X86.computeSub, (· - ·)
  · alu_logic8_imm (· &&& ·)
  · alu_logic8_imm (· ||| ·)
  · alu_logic8_imm (· ^^^ ·)
  · -- cmp B8 reg8 imm
    rename_i d imm; split_step; rename_i hLow; have hLowF := (Bool.not_eq_true' _).mp hLow
    split_step; rename_i vD hD; unpack_step; unfold symCmp8Flags
    refine cert_l1_cmp ctx hext hpos hle15 hdec
      (fun rb => (X86.computeSub .B8 (((rb.readReg64 d.toReg64).truncate 8).zeroExtend 64) ((imm.truncate 8).zeroExtend 64) false rb.rflags.df).2)
      (fun _ => rfl)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, X86.readOperand,
          cert_readReg8_low s hLowF, X86.opSizeMask, cert_and_mask8, X86.EvalResult.pure, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64]))
      (fun rb env k hag => by
        have hA := cert_lookup_gpr hag hD
        rcases cert_computeArith8_flags false ((rb.readReg64 d.toReg64).truncate 8) (imm.truncate 8) rb.rflags.df with ⟨_, hcf, hpf, hzf, hsf, hof, _⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hcf hpf hzf hsf hof
        exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, cmpReg8ImmOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt]; rfl),
          rfl, by rw [hcf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl, by rw [hpf]; rfl⟩)
  · contradiction

set_option hygiene false in
local macro "test_arm" n:num "," sz:term "," flLem:ident "," opsDef:term "," expr:term "," readTac:tactic "," lkTac:tactic : tactic =>
  `(tactic| (
    refine cert_l1_test ctx (n := $n) hext hpos hle15 hdec
      (fun rb => (X86.computeLogicFlags $sz ($expr rb) rb.rflags.df).1) (fun _ => rfl)
      (fun rb s hRun hRip hRb => by subst hRb; $readTac)
      (fun rb env k hag => by
        $lkTac
        rcases $flLem _ rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, _⟩
        exact ⟨_, cert_wpOps_evalPureOps_rest ctx _ _ _ _ _ (by
          simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, $opsDef:term, certEvalPureOps, CorePureOp.isDiv, envGetList, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, *]; rfl),
          rfl, fun _ => ⟨by rw [hcf]; rfl, by rw [hzf]; rfl, by rw [hsf]; rfl, by rw [hof]; rfl, by rw [hpf]; rfl⟩⟩)))

/-- Soundness of `stepTestInsn?`. -/
public theorem stepTestInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {sz : OpSize}
    {lhs : X86.RmOperand} {rhs : X86.Operand}
    {m mNext : SymLocs} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test sz lhs rhs, bs.length))
    (hStep : stepTestInsn? m sz lhs rhs = some (expOps, nPush, mNext)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepTestInsn? at hStep
  split at hStep
  · split_step; rename_i vL vR hL hR; unpack_step
    unfold symTestFlags; rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]
    exact l1_rule_test_reg64_reg64 ctx hext hpos hle15 hdec hL hR
  · rename_i l imm; split_step; rename_i vL hL; unpack_step; unfold symTestFlags
    test_arm 9, .Q64, cert_computeLogic_flags64, testReg64ImmOps, (fun rb => rb.readReg64 l &&& imm),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, X86.CpuState.readRegSize, X86.opSizeMask, cert_and_mask64, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL)
  · rename_i l r; split_step; rename_i vL vR hL hR; unpack_step; unfold symTestFlags
    test_arm 10, .D32, cert_computeLogic_flags32, testReg32Reg32Ops, (fun rb => ((rb.readReg64 l).truncate 32 &&& (rb.readReg64 r).truncate 32).zeroExtend 64),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.opSizeMask, cert_and_mask32, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL; have hB := cert_lookup_gpr hag hR)
  · rename_i l imm; split_step; rename_i vL hL; unpack_step; unfold symTestFlags
    test_arm 10, .D32, cert_computeLogic_flags32, testReg32ImmOps, (fun rb => ((rb.readReg64 l).truncate 32 &&& imm.truncate 32).zeroExtend 64),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.opSizeMask, cert_and_mask32, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL)
  · rename_i l r; split_step; rename_i vL vR hL hR; unpack_step; unfold symTestFlags
    test_arm 10, .W16, cert_computeLogic_flags16, testReg16Reg16Ops, (fun rb => ((rb.readReg64 l).truncate 16 &&& (rb.readReg64 r).truncate 16).zeroExtend 64),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg16, X86.opSizeMask, cert_and_mask16, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL; have hB := cert_lookup_gpr hag hR)
  · rename_i l imm; split_step; rename_i vL hL; unpack_step; unfold symTestFlags
    test_arm 10, .W16, cert_computeLogic_flags16, testReg16ImmOps, (fun rb => ((rb.readReg64 l).truncate 16 &&& imm.truncate 16).zeroExtend 64),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg16, X86.opSizeMask, cert_and_mask16, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL)
  · rename_i l r; split_step; rename_i hCond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    split_step; rename_i vL vR hL hR; unpack_step; unfold symTest8Flags
    test_arm 9, .B8, cert_computeLogic_flags8, testReg8Reg8Ops, (fun rb => ((rb.readReg64 l.toReg64).truncate 8 &&& (rb.readReg64 r.toReg64).truncate 8).zeroExtend 64),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, cert_readReg8_low s hCond.1, cert_readReg8_low s hCond.2, X86.opSizeMask, cert_and_mask8, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL; have hB := cert_lookup_gpr hag hR)
  · rename_i l imm; split_step; rename_i hLow; have hLowF := (Bool.not_eq_true' _).mp hLow
    split_step; rename_i vL hL; unpack_step; unfold symTest8Flags
    test_arm 9, .B8, cert_computeLogic_flags8, testReg8ImmOps, (fun rb => ((rb.readReg64 l.toReg64).truncate 8 &&& imm.truncate 8).zeroExtend 64),
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalTest, X86.readRmOperand, X86.readOperand, cert_readReg8_low s hLowF, X86.opSizeMask, cert_and_mask8, X86.computeLogicFlags, hRip, cert_ofState_readReg64, cert_ofState_rflags, X86.CpuState.readReg64])),
      (have hA := cert_lookup_gpr hag hL)
  · contradiction

private theorem stepSimG_undef_gpr (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {code : X86.SepProp} {G : X86Regs → List Val → Prop}
    {PostPc : BitVec 64 → X86Regs → List Val → Prop}
    {m mNext : SymLocs} {ops : List Op} (d : Reg64)
    (hG : ∀ rb env v, G rb env → G rb (v :: env))
    (hSim : X86L1StepSimG ctx code pc G PostPc
      (((m.shift 1).set (.gpr d) 0).toMap) mNext.toMap ops) :
    X86L1StepSimG ctx code pc G PostPc m.toMap mNext.toMap (.undef (.int .w64) :: ops) := by
  intro rb env k hGuard
  let v0 : Val := .int .w64 (rb.readReg64 d)
  refine l1_start fun hag => ?_
  have hag1 : x86EnvAgrees (((m.shift 1).set (.gpr d) 0).toMap) (v0 :: env) rb := by
    rw [SymLocs.toMap_set, SymLocs.toMap_shift]
    exact x86EnvAgrees_pushBind hag rfl (fun _ _ _ => rfl)
  have hStep0 :
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef (.int .w64) :: ops) env k ⊢
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops (v0 :: env) k := by
    simp only [wpOps, wpOp]
    refine X86.Entails.trans (X86.sepForall_elim _ v0) ?_
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := v0.ty = .int .w64) rfl X86.Entails.rfl) ?_
    exact X86.sepImp_mp_symm _ _
  refine X86.Reaches.mono_pre
    (by
      refine X86.Entails.trans
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hStep0))) ?_
      unfold x86EnvMatch
      refine X86.Entails.trans ?_
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left hag1 X86.Entails.rfl)))
      sep_perm)
    (hSim rb (v0 :: env) k (hG rb env v0 hGuard))

private theorem symLocs_shift_set_undef_eq (m : SymLocs) (d : Reg64) (k : Nat) :
    ((((m.shift 1).set (.gpr d) 0).shift k).set (.gpr d) 0).toMap =
      ((m.shift (k + 1)).set (.gpr d) 0).toMap := by
  funext l
  rw [SymLocs.toMap_set, SymLocs.toMap_set, SymLocs.toMap_shift, SymLocs.toMap_shift,
      SymLocs.toMap_set, SymLocs.toMap_shift]
  simp only [setLocMap, shiftLocMap]
  by_cases hEq : l = .gpr d
  · simp [hEq]
  · simp only [hEq, ↓reduceIte]
    cases m.toMap l with
    | none => rfl
    | some v => exact congrArg some (Nat.add_assoc v 1 k |>.trans (congrArg (v + ·) (Nat.add_comm 1 k)))

/-- Soundness of `stepMovInsn?` (reg, imm, `mov dst, rsp` via alloca, and general SIB loads/stores). -/
public theorem stepMovInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {sz : OpSize}
    {dst : X86.RmOperand} {src : X86.Operand}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov sz dst src, bs.length))
    (hStep : stepMovInsn? m rspAllocaOff? sz dst src = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepMovInsn? at hStep
  split at hStep
  · -- mov Q64 reg reg (including `mov dst, rsp` via alloca!)
    rename_i d sR
    split at hStep
    · contradiction
    · cases hRspS : (sR == .rsp) <;> cases hOff : rspAllocaOff?
      · rw [hRspS, hOff] at hStep; dsimp only at hStep
        split_step; rename_i vS hS; unpack_step
        rw [SymLocs.toMap_set]
        exact cert_stepSim_to_guard (l1_rule_mov_reg64_reg64 ctx hext hpos hle15 hdec hS)
      · rw [hRspS, hOff] at hStep; dsimp only at hStep
        split_step; rename_i vS hS; unpack_step
        rw [SymLocs.toMap_set]
        exact cert_stepSim_to_guard (l1_rule_mov_reg64_reg64 ctx hext hpos hle15 hdec hS)
      · rw [hRspS, hOff] at hStep; dsimp only at hStep
        split_step; rename_i vS hS; unpack_step
        rw [SymLocs.toMap_set]
        exact cert_stepSim_to_guard (l1_rule_mov_reg64_reg64 ctx hext hpos hle15 hdec hS)
      · rename_i off
        rw [hRspS, hOff] at hStep
        have hsEq : sR = .rsp := reg64_eq_of_beq hRspS
        subst hsEq
        unpack_step
        refine cert_l1_gpr_det ctx hext hpos hle15 hdec (fun rb => rb.readReg64 .rsp)
          (fun rb s hRun hRip hRb => by
            subst hRb
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
              X86.CpuState.readRegSize, X86.CpuState.writeRegSize, X86.EvalResult.pure, hRip, cert_ofState_readReg64, X86.CpuState.readReg64]))
          (fun rb env k hG _ => by
            have hEq := hG off rfl
            refine ⟨[.int .w64 (rb.readReg64 .rsp)], ?_, rfl, rfl⟩
            simp [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, hEq, cert_wpOps_nil])
  · -- mov D32 reg reg
    split_step; split_step; rename_i vS hS; unpack_step
    rw [SymLocs.toMap_set, SymLocs.toMap_shift]
    exact cert_stepSim_to_guard (l1_rule_mov_reg32_reg32 ctx hext hpos hle15 hdec hS)
  · -- mov W16 reg reg
    rename_i d sR
    split_step
    split at hStep
    · rename_i vD vS hD hS
      unpack_step
      rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact cert_stepSim_to_guard (l1_rule_mov_reg16_reg16 ctx hext hpos hle15 hdec hD hS)
    · rename_i vS hD hS
      unpack_step
      have hNe : sR ≠ d := by intro hEq; subst hEq; rw [hD] at hS; cases hS
      let m1 := (m.shift 1).set (.gpr d) 0
      have hD1 : m1.lookup (.gpr d) = some 0 := by simp [m1, SymLocs.lookup_set_self]
      have hS1 : m1.lookup (.gpr sR) = some (vS + 1) := by
        simp [m1, SymLocs.lookup_set_ne _ 0 (show X86Loc.gpr sR ≠ .gpr d from fun h => hNe (X86Loc.gpr.inj h)),
          SymLocs.lookup_shift, hS]
      rw [← symLocs_shift_set_undef_eq m d 3]
      refine stepSimG_undef_gpr ctx d (fun _ _ _ h => h) ?_
      change X86L1StepSimG ctx (X86.codeAt pc bs) pc _ _ m1.toMap ((m1.shift 3).set (.gpr d) 0).toMap _
      rw [SymLocs.toMap_set (m1.shift 3), SymLocs.toMap_shift 3 m1]
      exact cert_stepSim_to_guard (l1_rule_mov_reg16_reg16 ctx hext hpos hle15 hdec hD1 hS1)
    · contradiction
  · -- mov B8 reg8 reg8
    rename_i d sR
    split_step
    rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    have hCore : ∀ (m0 : SymLocs) (vD vS : VarId),
        m0.lookup (.gpr d.toReg64) = some vD → m0.lookup (.gpr sR.toReg64) = some vS →
        X86L1StepSimG ctx (X86.codeAt pc bs) pc
          (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
          (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
          m0.toMap ((m0.shift 3).set (.gpr d.toReg64) 0).toMap (movReg8Reg8Ops vD vS) := by
      intro m0 vD vS hD hS
      refine cert_l1_gpr_det ctx hext hpos hle15 hdec
        (fun rb => bvInsertBits 0 8 (rb.readReg64 d.toReg64)
          (((rb.readReg64 sR.toReg64).truncate 8).zeroExtend 64))
        (fun rb s hRun hRip hRb => by
          subst hRb
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
            cert_readReg8_low s hCond.2, cert_writeReg8_low s hCond.1.2,
            trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.EvalResult.pure, hRip, cert_ofState_readReg64, X86.CpuState.readReg64]))
        (fun rb env k _ hag => by
          have hA := cert_lookup_gpr hag hD; have hB := cert_lookup_gpr hag hS
          refine ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
            simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, movReg8Reg8Ops, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, hB, evalCorePureOp, argAt, Val.asInt]; rfl), rfl, rfl⟩)
    split at hStep
    · rename_i vD vS hD hS
      unpack_step
      exact hCore m vD vS hD hS
    · rename_i vS hD hS
      unpack_step
      have hNe : sR.toReg64 ≠ d.toReg64 := by intro hEq; rw [hEq, hD] at hS; cases hS
      let m1 := (m.shift 1).set (.gpr d.toReg64) 0
      have hD1 : m1.lookup (.gpr d.toReg64) = some 0 := by simp [m1, SymLocs.lookup_set_self]
      have hS1 : m1.lookup (.gpr sR.toReg64) = some (vS + 1) := by
        simp [m1, SymLocs.lookup_set_ne _ 0 (show X86Loc.gpr sR.toReg64 ≠ .gpr d.toReg64 from fun h => hNe (X86Loc.gpr.inj h)),
          SymLocs.lookup_shift, hS]
      rw [← symLocs_shift_set_undef_eq m d.toReg64 3]
      exact stepSimG_undef_gpr ctx d.toReg64 (fun _ _ _ h => h) (hCore m1 0 (vS + 1) hD1 hS1)
    · contradiction
  · -- mov Q64 reg imm
    split_step
    unpack_step
    rw [SymLocs.toMap_set, SymLocs.toMap_shift]
    exact cert_stepSim_to_guard (l1_rule_mov_reg64_imm ctx hext hpos hle15 hdec)
  · -- mov D32 reg imm
    rename_i d imm
    split_step
    unpack_step
    refine cert_l1_gpr_det ctx hext hpos hle15 hdec
      (fun _ => (imm.truncate 32).zeroExtend 64)
      (fun rb s hRun hRip hRb => by
        subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
          X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86.opSizeMask, cert_and_mask32,
          trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86.EvalResult.pure, hRip]))
      (fun rb env k _ _ => by
        refine ⟨[.int .w64 ((imm.truncate 32).zeroExtend 64)], ?_, rfl, rfl⟩
        simp [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil])
  · -- mov W16 reg imm
    rename_i d imm
    split_step
    have hCore : ∀ (m0 : SymLocs) (vD : VarId), m0.lookup (.gpr d) = some vD →
        X86L1StepSimG ctx (X86.codeAt pc bs) pc
          (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
          (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
          m0.toMap ((m0.shift 2).set (.gpr d) 0).toMap (movReg16ImmOps vD (imm.truncate 16)) := by
      intro m0 vD hD
      refine cert_l1_gpr_det ctx hext hpos hle15 hdec
        (fun rb => bvInsertBits 0 16 (rb.readReg64 d) ((imm.truncate 16).zeroExtend 64))
        (fun rb s hRun hRip hRb => by
          subst hRb
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
            X86.CpuState.writeRegSize, cert_writeReg16_eq, X86.opSizeMask, cert_and_mask16,
            trunc_zext_of_le (src := .w16) (dst := .w64) (by decide), X86.EvalResult.pure, hRip, cert_ofState_readReg64, X86.CpuState.readReg64]))
        (fun rb env k _ hag => by
          have hA := cert_lookup_gpr hag hD
          refine ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
            simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, movReg16ImmOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, argAt, Val.asInt]; rfl), rfl, rfl⟩)
    split at hStep
    · rename_i vD hD
      unpack_step
      exact hCore m vD hD
    · unpack_step
      let m1 := (m.shift 1).set (.gpr d) 0
      rw [← symLocs_shift_set_undef_eq m d 2]
      exact stepSimG_undef_gpr ctx d (fun _ _ _ h => h)
        (hCore m1 0 (by simp [m1, SymLocs.lookup_set_self]))
  · -- mov B8 reg8 imm
    rename_i d imm
    split_step
    rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    have hCore : ∀ (m0 : SymLocs) (vD : VarId), m0.lookup (.gpr d.toReg64) = some vD →
        X86L1StepSimG ctx (X86.codeAt pc bs) pc
          (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
          (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
          m0.toMap ((m0.shift 2).set (.gpr d.toReg64) 0).toMap (movReg8ImmOps vD (imm.truncate 8)) := by
      intro m0 vD hD
      refine cert_l1_gpr_det ctx hext hpos hle15 hdec
        (fun rb => bvInsertBits 0 8 (rb.readReg64 d.toReg64) ((imm.truncate 8).zeroExtend 64))
        (fun rb s hRun hRip hRb => by
          subst hRb
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
            cert_writeReg8_low s hCond.2, X86.opSizeMask, cert_and_mask8,
            trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.EvalResult.pure, hRip, cert_ofState_readReg64, X86.CpuState.readReg64]))
        (fun rb env k _ hag => by
          have hA := cert_lookup_gpr hag hD
          refine ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
            simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, movReg8ImmOps, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, argAt, Val.asInt]; rfl), rfl, rfl⟩)
    split at hStep
    · rename_i vD hD
      unpack_step
      exact hCore m vD hD
    · unpack_step
      let m1 := (m.shift 1).set (.gpr d.toReg64) 0
      rw [← symLocs_shift_set_undef_eq m d.toReg64 2]
      exact stepSimG_undef_gpr ctx d.toReg64 (fun _ _ _ h => h)
        (hCore m1 0 (by simp [m1, SymLocs.lookup_set_self]))
  · -- mov Q64 reg mem (SIB)
    rename_i d addr
    split_step; split_step; rename_i aOps nA hAddr; unpack_step
    refine cert_l1_sib_load ctx (mw := .w64) (tail := []) hext hpos hle15 hdec hAddr ?_
    intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
    let v := AsmCore.word64OfBytesLE memBs 0
    refine ⟨rb.writeReg64 d v, .int .w64 v :: .int .w64 eff :: (xs ++ env), ?_, X86.Entails.rfl,
      by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 1)
           (xs := .int .w64 v :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
    intro s hRun hRipS hRb hCan hRead
    have hEff : X86.evalAddr s addr bs.length = eff := by
      rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
    have hR64 : s.mem.read64 eff = v := cert_read64_of_memBs hLen hRead
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, hEff, hCan, hR64,
      X86.writeRmOperand, X86.CpuState.writeRegSize, X86.EvalResult.pure, hRun, hRipS, ← hRb,
      X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64])
  · -- mov D32 reg mem (SIB)
    rename_i d addr
    split_step; split_step; rename_i aOps nA hAddr; unpack_step
    refine cert_l1_sib_load ctx (mw := .w32) (tail := [.pure (.zext .w32 .w64) [0]])
      hext hpos hle15 hdec hAddr ?_
    intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
    let v32 := AsmCore.word32OfBytesLE memBs 0
    refine ⟨rb.writeReg64 d (v32.zeroExtend 64),
      .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w64 eff :: (xs ++ env),
      ?_, ?_,
      by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2)
           (xs := .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w64 eff :: xs)
           (by simp [hXsLen]) rfl⟩
    · intro s hRun hRipS hRb hCan hRead
      have hEff : X86.evalAddr s addr bs.length = eff := by
        rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
      have hR32 : s.mem.read32 eff = v32 := cert_read32_of_memBs hLen hRead
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, hEff, hCan,
        hR32, X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, 
        trunc_zext_of_le (src := .w32) (dst := .w64) (by decide),
        X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip,
        X86Regs.writeReg64])
    · simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp,
        argAt, Val.asInt, v32]
      exact X86.Entails.rfl
  · -- mov W16 reg mem (SIB)
    rename_i d addr
    split_step
    have hCore : ∀ (m0 : SymLocs) (vD : VarId) (aOps : List Op) (nA : Nat),
        m0.lookup (.gpr d) = some vD → memAddrOps m0 rspAllocaOff? addr = some (aOps, nA) →
        X86L1StepSimG ctx (X86.codeAt pc bs) pc
          (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
          (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
          m0.toMap ((m0.shift (nA + 3)).set (.gpr d) 0).toMap
          (aOps ++ [.load .w16 0, .pure (.zext .w16 .w64) [0],
                    .pure (.insertBits .w64 0 16) [vD + nA + 2, 0]]) := by
      intro m0 vD aOps nA hD hAddr
      refine cert_l1_sib_load ctx (mw := .w16)
        (tail := [.pure (.zext .w16 .w64) [0], .pure (.insertBits .w64 0 16) [vD + nA + 2, 0]])
        hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v16 := AsmCore.word16OfBytesLE memBs 0
      let vOut := bvInsertBits 0 16 (rb.readReg64 d) (v16.zeroExtend 64)
      have hOld : (Val.int .w64 eff :: (xs ++ env))[vD + nA]?.getD (.int .w64 0#64) =
          .int .w64 (rb.readReg64 d) := by
        have hShift : (Val.int .w64 eff :: xs).length = nA := by simp [hXsLen]
        change envGet (Val.int .w64 eff :: (xs ++ env)) (vD + nA) = _
        rw [← hShift, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hD]
      refine ⟨rb.writeReg64 d vOut,
        .int .w64 vOut :: .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: (xs ++ env),
        ?_, ?_,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 3)
             (xs := .int .w64 vOut :: .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: xs)
             (by simp [hXsLen]) rfl⟩
      · intro s hRun hRipS hRb hCan hRead
        have hEff : X86.evalAddr s addr bs.length = eff := by
          rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
        have hR16 : s.mem.read16 eff = v16 := cert_read16_of_memBs hLen hRead
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, hEff, hCan,
          hR16, X86.writeRmOperand, X86.CpuState.writeRegSize, cert_writeReg16_eq,
          trunc_zext_of_le (src := .w16) (dst := .w64) (by decide),
          X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip,
          X86.CpuState.writeReg64, X86Regs.writeReg64, X86.CpuState.readReg64, X86Regs.readReg64, vOut])
      · simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, 
          evalCorePureOp, argAt, Val.asInt, v16, hOld, vOut, cert_wpOps_nil]
        exact X86.Entails.rfl
    split at hStep
    · rename_i vD hD
      split_step; rename_i aOps nA hAddr; unpack_step
      exact hCore m vD aOps nA hD hAddr
    · split_step
      rename_i aOps nA hAddr; unpack_step
      let m1 := (m.shift 1).set (.gpr d) 0
      rw [show nA + 4 = (nA + 3) + 1 by omega, ← symLocs_shift_set_undef_eq m d (nA + 3)]
      exact stepSimG_undef_gpr ctx d (fun _ _ _ h => h)
        (by simpa using hCore m1 0 aOps nA (by simp [m1, SymLocs.lookup_set_self]) hAddr)
  · -- mov B8 reg8 mem (SIB)
    rename_i d addr
    split_step
    rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    have hCore : ∀ (m0 : SymLocs) (vD : VarId) (aOps : List Op) (nA : Nat),
        m0.lookup (.gpr d.toReg64) = some vD → memAddrOps m0 rspAllocaOff? addr = some (aOps, nA) →
        X86L1StepSimG ctx (X86.codeAt pc bs) pc
          (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
          (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
          m0.toMap ((m0.shift (nA + 3)).set (.gpr d.toReg64) 0).toMap
          (aOps ++ [.load .w8 0, .pure (.zext .w8 .w64) [0],
                    .pure (.insertBits .w64 0 8) [vD + nA + 2, 0]]) := by
      intro m0 vD aOps nA hD hAddr
      refine cert_l1_sib_load ctx (mw := .w8)
        (tail := [.pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [vD + nA + 2, 0]])
        hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v8 := memBs.getD 0 0#8
      let vOut := bvInsertBits 0 8 (rb.readReg64 d.toReg64) (v8.zeroExtend 64)
      have hOld : (Val.int .w64 eff :: (xs ++ env))[vD + nA]?.getD (.int .w64 0#64) =
          .int .w64 (rb.readReg64 d.toReg64) := by
        have hShift : (Val.int .w64 eff :: xs).length = nA := by simp [hXsLen]
        change envGet (Val.int .w64 eff :: (xs ++ env)) (vD + nA) = _
        rw [← hShift, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hD]
      refine ⟨rb.writeReg64 d.toReg64 vOut,
        .int .w64 vOut :: .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: (xs ++ env),
        ?_, ?_,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 3)
             (xs := .int .w64 vOut :: .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: xs)
             (by simp [hXsLen]) rfl⟩
      · intro s hRun hRipS hRb hCan hRead
        have hEff : X86.evalAddr s addr bs.length = eff := by
          rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
        have hR8 : s.mem.read8 eff = v8 := cert_read8_of_memBs hLen hRead
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, hEff, hCan,
          hR8, X86.writeRmOperand, cert_writeReg8_low s hCond.2,
          trunc_zext_of_le (src := .w8) (dst := .w64) (by decide),
          X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip,
          X86.CpuState.writeReg64, X86Regs.writeReg64, X86.CpuState.readReg64, X86Regs.readReg64, vOut])
      · simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, 
          evalCorePureOp, argAt, Val.asInt, v8, hOld, vOut, cert_wpOps_nil]
        exact X86.Entails.rfl
    split at hStep
    · rename_i vD hD
      split_step; rename_i aOps nA hAddr; unpack_step
      exact hCore m vD aOps nA hD hAddr
    · split_step
      rename_i aOps nA hAddr; unpack_step
      let m1 := (m.shift 1).set (.gpr d.toReg64) 0
      rw [show nA + 4 = (nA + 3) + 1 by omega, ← symLocs_shift_set_undef_eq m d.toReg64 (nA + 3)]
      exact stepSimG_undef_gpr ctx d.toReg64 (fun _ _ _ h => h)
        (by simpa using hCore m1 0 aOps nA (by simp [m1, SymLocs.lookup_set_self]) hAddr)
  · -- mov Q64 mem reg (SIB)
    rename_i addr sR
    split_step; rename_i vS aOps nA hS hAddr; unpack_step
    have hPre := cert_l1_sib_store ctx (mw := .w64) (pre := []) (vAddr := 0) (vVal := vS + nA)
      hext hpos hle15 hdec hAddr
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hPre
    refine hPre fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
    let eff := addrEff rb addr
    have hVS : envGet (.int .w64 eff :: (xs ++ env)) (vS + nA) = .int .w64 (rb.readReg64 sR) := by
      have hL : (.int .w64 eff :: xs).length = nA := by simp [hXsLen]
      rw [← hL, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hS]
    refine ⟨.int .w64 eff :: xs, .int .w64 (rb.readReg64 sR),
      by simp only [wpOps, wpOp, cert_envGet_zero, Val.as64, hVS, List.cons_append, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl,
      by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
    have hEff : X86.evalAddr s addr bs.length = eff := by
      rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
    subst hRb; simp only [X86Regs.ofState, X86Regs.readReg64, MemW.bytes] at hCan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
      X86.writeOpSize, X86.CpuState.readRegSize, hEff, hCan, cert_write64_eq_writeBytes,
      X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState,
      X86Regs.readReg64, X86.CpuState.readReg64, hRun, hRipS, eff, addrEff])
  · -- mov D32 mem reg (SIB)
    rename_i addr sR; split_step; rename_i vS aOps nA hS hAddr; unpack_step
    have hPre := cert_l1_sib_store ctx (mw := .w32)
      (pre := [.pure (.trunc .w64 .w32) [vS + nA]]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
    simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre
    refine hPre fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
    let eff := addrEff rb addr
    have hVS : envGet (.int .w64 eff :: (xs ++ env)) (vS + nA) = .int .w64 (rb.readReg64 sR) := by
      have hL : (.int .w64 eff :: xs).length = nA := by simp [hXsLen]
      rw [← hL, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hS]
    refine ⟨.int .w32 ((rb.readReg64 sR).truncate 32) :: .int .w64 eff :: xs,
      .int .w32 ((rb.readReg64 sR).truncate 32),
      by simp only [envGetList, cert_envGet_zero, List.map, hVS, evalCorePureOp, argAt, Val.asInt, wpOps, wpOp, envGet_cons_succ, Val.as64, List.cons_append, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl,
      by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
    have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
    subst hRb; simp only [X86Regs.ofState, X86Regs.readReg64, MemW.bytes] at hCan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize,
      X86.CpuState.readRegSize, X86.CpuState.readReg32, hEff, hCan, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide),
      cert_write32_eq_writeBytes, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, hRun, hRipS, eff, addrEff])
  · -- mov W16 mem reg (SIB)
    rename_i addr sR; split_step; rename_i vS aOps nA hS hAddr; unpack_step
    have hPre := cert_l1_sib_store ctx (mw := .w16)
      (pre := [.pure (.trunc .w64 .w16) [vS + nA]]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
    simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre
    refine hPre fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
    let eff := addrEff rb addr
    have hVS : envGet (.int .w64 eff :: (xs ++ env)) (vS + nA) = .int .w64 (rb.readReg64 sR) := by
      have hL : (.int .w64 eff :: xs).length = nA := by simp [hXsLen]
      rw [← hL, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hS]
    refine ⟨.int .w16 ((rb.readReg64 sR).truncate 16) :: .int .w64 eff :: xs,
      .int .w16 ((rb.readReg64 sR).truncate 16),
      by simp only [envGetList, cert_envGet_zero, List.map, hVS, evalCorePureOp, argAt, Val.asInt, wpOps, wpOp, envGet_cons_succ, Val.as64, List.cons_append, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl,
      by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
    have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
    subst hRb; simp only [X86Regs.ofState, X86Regs.readReg64, MemW.bytes] at hCan
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize,
      X86.CpuState.readRegSize, X86.CpuState.readReg16, hEff, hCan, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide),
      cert_write16_eq_writeBytes, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, hRun, hRipS, eff, addrEff])
  · -- mov B8 mem reg8 (SIB, low or high 8-bit)
    rename_i addr sR; split_step; rename_i vS aOps nA hS hAddr
    by_cases hLow : (!sR.isHigh) = true
    · simp only [hLow, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
      have hLowF := (Bool.not_eq_true' _).mp hLow
      have hPre := cert_l1_sib_store ctx (mw := .w8)
        (pre := [.pure (.trunc .w64 .w8) [vS + nA]]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
      simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre
      refine hPre fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
      let eff := addrEff rb addr
      have hVS : envGet (.int .w64 eff :: (xs ++ env)) (vS + nA) = .int .w64 (rb.readReg64 sR.toReg64) := by
        have hL : (.int .w64 eff :: xs).length = nA := by simp [hXsLen]
        rw [← hL, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hS]
      refine ⟨.int .w8 ((rb.readReg64 sR.toReg64).truncate 8) :: .int .w64 eff :: xs,
        .int .w8 ((rb.readReg64 sR.toReg64).truncate 8),
        by simp only [envGetList, cert_envGet_zero, List.map, hVS, evalCorePureOp, argAt, Val.asInt, wpOps, wpOp, envGet_cons_succ, Val.as64, List.cons_append, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl,
        by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
      have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
      subst hRb; simp only [X86Regs.ofState, X86Regs.readReg64, MemW.bytes] at hCan
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize,
        cert_readReg8_low s hLowF, hEff, hCan, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide),
        cert_writeBytes_eq_writeOpSize hCan, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip,
        X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64, hRun, hRipS, eff, addrEff])
    · simp only [Bool.eq_false_iff.mpr hLow, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, _, rfl⟩
      have hHigh : sR.isHigh = true := by cases hH : sR.isHigh <;> simp_all
      have hPre := cert_l1_sib_store ctx (mw := .w8) (pre := readHigh8Ops (vS + nA)) (vAddr := 3) (vVal := 0) hext hpos hle15 hdec hAddr
      have hPreLen : (readHigh8Ops (vS + nA)).length = 3 := rfl
      simp only [hPreLen, Nat.add_comm 3 nA] at hPre; rw [List.append_assoc]
      refine hPre fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
      let eff := addrEff rb addr
      have hVS : envGet (.int .w64 eff :: (xs ++ env)) (vS + nA) = .int .w64 (rb.readReg64 sR.toReg64) := by
        have hL : (.int .w64 eff :: xs).length = nA := by simp [hXsLen]
        rw [← hL, ← List.cons_append, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hS]
      let shifted : BitVec 64 := rb.readReg64 sR.toReg64 >>> (8#64 : BitVec 64)
      let hi8 : BitVec 8 := shifted.truncate 8
      refine ⟨.int .w8 hi8 :: .int .w64 shifted :: .int .w64 8#64 :: .int .w64 eff :: xs, .int .w8 hi8,
        by simp only [readHigh8Ops, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv,
             envGetList, List.map, cert_envGet_zero, envGet_cons_succ, hVS, evalCorePureOp, evalBinOp,
             argAt, Val.asInt, Val.as64, wpOps, wpOp, eff, shifted, hi8]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl,
        by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
      have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
      subst hRb; simp only [X86Regs.ofState, X86Regs.readReg64, MemW.bytes] at hCan
      have hR8 : s.readReg8 sR = hi8 := by rw [readReg8_high_eq s sR hHigh]; rfl
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize,
        hR8, hEff, hCan, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), cert_writeBytes_eq_writeOpSize hCan,
        X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, hRun, hRipS, eff, addrEff])
  all_goals
    first
    | contradiction
    | (rename_i addr imm; split_step; rename_i aOps nA hAddr; unpack_step
       first
       | (have hPre := cert_l1_sib_store ctx (mw := .w64) (pre := [.pure (.const .w64 imm) []]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
          simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre; refine hPre ?_)
       | (have hPre := cert_l1_sib_store ctx (mw := .w32) (pre := [.pure (.const .w32 (imm.truncate 32)) []]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
          simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre; refine hPre ?_)
       | (have hPre := cert_l1_sib_store ctx (mw := .w16) (pre := [.pure (.const .w16 (imm.truncate 16)) []]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
          simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre; refine hPre ?_)
       | (have hPre := cert_l1_sib_store ctx (mw := .w8) (pre := [.pure (.const .w8 (imm.truncate 8)) []]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hAddr
          simp only [List.length_singleton, Nat.add_comm 1 nA, List.cons_append, List.nil_append] at hPre; refine hPre ?_)
       intro rb env xs k hSeg hRip hA32 _ hXsLen
       let eff := addrEff rb addr
       refine ⟨_ :: .int .w64 eff :: xs, _,
         by simp only [List.cons_append, evalCorePureOp, wpOps, wpOp, cert_envGet_cons_succ, cert_envGet_cons_zero, Val.as64, eff]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl,
         by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
       have hEff : X86.evalAddr s addr bs.length = eff := by
         rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
       subst hRb; simp only [X86Regs.ofState, X86Regs.readReg64, MemW.bytes] at hCan
       first
       | (have hB := cert_writeBytes_eq_writeOpSize hCan
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize,
            X86.opSizeMask, cert_and_mask8, hEff, hCan, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide),
            hB, X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, hRun, hRipS, eff, addrEff]))
       | (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize,
           X86.opSizeMask, cert_and_mask64, cert_and_mask32, cert_and_mask16, hEff, hCan,
           trunc_zext_of_le (src := .w32) (dst := .w64) (by decide),
           trunc_zext_of_le (src := .w16) (dst := .w64) (by decide),
           cert_write64_eq_writeBytes, cert_write32_eq_writeBytes, cert_write16_eq_writeBytes,
           X86.EvalResult.pure, X86.CpuState.setMem, X86.CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, hRun, hRipS, eff, addrEff]))

/-- Soundness of `stepMovzxInsn?` (reg & general SIB mem). -/
public theorem stepMovzxInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dstSz srcSz : OpSize} {dst : Reg64}
    {src : X86.RmOperand} {m mNext : SymLocs} {rspAllocaOff? : Option Int}
    {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx dstSz srcSz dst src, bs.length))
    (hStep : stepMovzxInsn? m rspAllocaOff? dstSz srcSz dst src = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepMovzxInsn? at hStep
  split at hStep
  · contradiction
  · cases dstSz with
    | B8 => cases srcSz <;> cases src <;> simp at hStep
    | W16 => cases srcSz <;> cases src <;> simp at hStep
    | D32 | Q64 =>
      cases srcSz with
      | D32 | Q64 => cases src <;> simp at hStep
      | B8 =>
        cases src with
        | reg _ => simp at hStep
        | reg8 sR =>
          dsimp only at hStep; split_step; rename_i vS hS
          by_cases hLow : (!sR.isHigh) = true
          · simp only [hLow, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
            have hLowF := (Bool.not_eq_true' _).mp hLow; rw [SymLocs.toMap_set, SymLocs.toMap_shift]
            first | exact cert_stepSim_to_guard (l1_rule_movzx_r32_r8 ctx hext hpos hle15 hLowF hdec hS)
                  | exact cert_stepSim_to_guard (l1_rule_movzx_r64_r8 ctx hext hpos hle15 hLowF hdec hS)
          · simp only [Bool.eq_false_iff.mpr hLow, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
            rcases hStep with ⟨rfl, _, rfl⟩
            have hHigh : sR.isHigh = true := by cases hH : sR.isHigh <;> simp_all
            rw [SymLocs.toMap_set, SymLocs.toMap_shift]
            first | exact cert_stepSim_to_guard (l1_rule_movzx_high8 ctx hext hpos hle15 (Or.inl rfl) hHigh hdec hS)
                  | exact cert_stepSim_to_guard (l1_rule_movzx_high8 ctx hext hpos hle15 (Or.inr rfl) hHigh hdec hS)
        | mem addr =>
          dsimp only at hStep; split_step; rename_i aOps nA hAddr; unpack_step
          refine cert_l1_sib_load ctx (mw := .w8) (tail := [.pure (.zext .w8 .w64) [0]]) hext hpos hle15 hdec hAddr ?_
          intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
          let v8 := memBs.getD 0 0#8
          refine ⟨rb.writeReg64 dst (v8.zeroExtend 64), .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: (xs ++ env),
            fun s hRun hRipS hRb hCan hRead => by
              have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
              have hR8 : s.mem.read8 eff = v8 := cert_read8_of_memBs hLen hRead
              (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR8,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86.EvalResult.pure,
                hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64]),
            by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, v8]; exact X86.Entails.rfl,
            by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2) (xs := .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
      | W16 =>
        cases src with
        | reg8 _ => simp at hStep
        | reg sR =>
          dsimp only at hStep; split_step; rename_i vS hS; unpack_step
          refine cert_l1_gpr_det ctx hext hpos hle15 hdec (fun rb => ((rb.readReg64 sR).truncate 16).zeroExtend 64)
            (fun rb s hRun hRip hRb => by
              subst hRb
              (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.CpuState.readRegSize,
                X86.CpuState.readReg16, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64,
                X86.EvalResult.pure, hRip, cert_ofState_readReg64, X86.CpuState.readReg64]))
            (fun rb env k _ hag => by
              have hA := cert_lookup_gpr hag hS
              exact ⟨_, cert_wpOps_evalPureOps_nil ctx _ _ _ _ (by
                simp [-BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, certEvalPureOps, CorePureOp.isDiv, envGetList, hA, evalCorePureOp, argAt, Val.asInt]; rfl), rfl, rfl⟩)
        | mem addr =>
          dsimp only at hStep; split_step; rename_i aOps nA hAddr; unpack_step
          refine cert_l1_sib_load ctx (mw := .w16) (tail := [.pure (.zext .w16 .w64) [0]]) hext hpos hle15 hdec hAddr ?_
          intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
          let v16 := AsmCore.word16OfBytesLE memBs 0
          refine ⟨rb.writeReg64 dst (v16.zeroExtend 64), .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: (xs ++ env),
            fun s hRun hRipS hRb hCan hRead => by
              have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
              have hR16 : s.mem.read16 eff = v16 := cert_read16_of_memBs hLen hRead
              (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR16,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64, X86.EvalResult.pure,
                hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64]),
            by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, v16]; exact X86.Entails.rfl,
            by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2) (xs := .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩

/-- Soundness of `stepMovsxInsn?` (reg & general SIB mem). -/
public theorem stepMovsxInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dstSz srcSz : OpSize} {dst : Reg64}
    {src : X86.RmOperand} {m mNext : SymLocs} {rspAllocaOff? : Option Int}
    {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx dstSz srcSz dst src, bs.length))
    (hStep : stepMovsxInsn? m rspAllocaOff? dstSz srcSz dst src = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepMovsxInsn? at hStep
  split at hStep
  · contradiction
  · split at hStep
    · split_step; rename_i hLow; split_step; rename_i vS hS; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact cert_stepSim_to_guard (l1_rule_movsx_r64_r8 ctx hext hpos hle15 ((Bool.not_eq_true' _).mp hLow) hdec hS)
    · split_step; rename_i vS hS; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact cert_stepSim_to_guard (l1_rule_movsx_r64_r16 ctx hext hpos hle15 hdec hS)
    · split_step; rename_i hLow; split_step; rename_i vS hS; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact cert_stepSim_to_guard (l1_rule_movsx_r32_r8 ctx hext hpos hle15 ((Bool.not_eq_true' _).mp hLow) hdec hS)
    · split_step; rename_i vS hS; unpack_step; rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact cert_stepSim_to_guard (l1_rule_movsx_r32_r16 ctx hext hpos hle15 hdec hS)
    · rename_i addr; split_step; rename_i aOps nA hAddr; unpack_step
      refine cert_l1_sib_load ctx (mw := .w8) (tail := [.pure (.sext .w8 .w64) [0]]) hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v8 := memBs.getD 0 0#8
      refine ⟨rb.writeReg64 dst (v8.signExtend 64), .int .w64 (v8.signExtend 64) :: .int .w8 v8 :: .int .w64 eff :: (xs ++ env),
        fun s hRun hRipS hRb hCan hRead => by
          have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR8 : s.mem.read8 eff = v8 := cert_read8_of_memBs hLen hRead
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR8,
            X86.sext64, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.CpuState.writeRegSize,
            X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64]),
        by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, v8]; exact X86.Entails.rfl,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2) (xs := .int .w64 (v8.signExtend 64) :: .int .w8 v8 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
    · rename_i addr; split_step; rename_i aOps nA hAddr; unpack_step
      refine cert_l1_sib_load ctx (mw := .w16) (tail := [.pure (.sext .w16 .w64) [0]]) hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v16 := AsmCore.word16OfBytesLE memBs 0
      refine ⟨rb.writeReg64 dst (v16.signExtend 64), .int .w64 (v16.signExtend 64) :: .int .w16 v16 :: .int .w64 eff :: (xs ++ env),
        fun s hRun hRipS hRb hCan hRead => by
          have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR16 : s.mem.read16 eff = v16 := cert_read16_of_memBs hLen hRead
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR16,
            X86.sext64, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide), X86.CpuState.writeRegSize,
            X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64]),
        by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, v16]; exact X86.Entails.rfl,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2) (xs := .int .w64 (v16.signExtend 64) :: .int .w16 v16 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
    · rename_i addr; split_step; rename_i aOps nA hAddr; unpack_step
      refine cert_l1_sib_load ctx (mw := .w8) (tail := [.pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]]) hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v8 := memBs.getD 0 0#8; let v32 := v8.signExtend 32
      refine ⟨rb.writeReg64 dst (v32.zeroExtend 64), .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w8 v8 :: .int .w64 eff :: (xs ++ env),
        fun s hRun hRipS hRb hCan hRead => by
          have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR8 : s.mem.read8 eff = v8 := cert_read8_of_memBs hLen hRead
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR8,
            X86.sext64, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.CpuState.writeRegSize,
            X86.CpuState.writeReg32, cert_sext64_trunc32 (by decide : 8 ≤ 32) v8, X86.EvalResult.pure,
            hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64, v32]),
        by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, v8, v32]; exact X86.Entails.rfl,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 3) (xs := .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w8 v8 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
    · rename_i addr; split_step; rename_i aOps nA hAddr; unpack_step
      refine cert_l1_sib_load ctx (mw := .w16) (tail := [.pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]]) hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v16 := AsmCore.word16OfBytesLE memBs 0; let v32 := v16.signExtend 32
      refine ⟨rb.writeReg64 dst (v32.zeroExtend 64), .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w16 v16 :: .int .w64 eff :: (xs ++ env),
        fun s hRun hRipS hRb hCan hRead => by
          have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
          have hR16 : s.mem.read16 eff = v16 := cert_read16_of_memBs hLen hRead
          (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hEff, hCan, hR16,
            X86.sext64, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide), X86.CpuState.writeRegSize,
            X86.CpuState.writeReg32, cert_sext64_trunc32 (by decide : 16 ≤ 32) v16, X86.EvalResult.pure,
            hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64, v32]),
        by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, v16, v32]; exact X86.Entails.rfl,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 3) (xs := .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w16 v16 :: .int .w64 eff :: xs) (by simp [hXsLen]) rfl⟩
    · contradiction

/-- Soundness of `stepMovsxdInsn?` (reg & general SIB mem). -/
public theorem stepMovsxdInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dstSz : OpSize} {dst : Reg64}
    {src : X86.RmOperand} {m mNext : SymLocs} {rspAllocaOff? : Option Int}
    {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd dstSz dst src, bs.length))
    (hStep : stepMovsxdInsn? m rspAllocaOff? dstSz dst src = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepMovsxdInsn? at hStep
  split at hStep
  · contradiction
  · split at hStep
    · -- Q64 reg
      split_step; rename_i vS hS; unpack_step
      rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact cert_stepSim_to_guard (l1_rule_movsxd_r64_r32 ctx hext hpos hle15 hdec hS)
    · -- Q64 mem (SIB)
      rename_i addr
      split_step; rename_i aOps nA hAddr; unpack_step
      refine cert_l1_sib_load ctx (mw := .w32) (tail := [.pure (.sext .w32 .w64) [0]])
        hext hpos hle15 hdec hAddr ?_
      intro rb env xs k memBs eff hSeg hRip hA32 hag hXsLen hLen
      let v32 := AsmCore.word32OfBytesLE memBs 0
      refine ⟨rb.writeReg64 dst (v32.signExtend 64),
        .int .w64 (v32.signExtend 64) :: .int .w32 v32 :: .int .w64 eff :: (xs ++ env),
        ?_, ?_,
        by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2)
             (xs := .int .w64 (v32.signExtend 64) :: .int .w32 v32 :: .int .w64 eff :: xs)
             (by simp [hXsLen]) rfl⟩
      · intro s hRun hRipS hRb hCan hRead
        have hEff : X86.evalAddr s addr bs.length = eff := by
          rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
        have hR32 : s.mem.read32 eff = v32 := cert_read32_of_memBs hLen hRead
        have hQneW : (OpSize.Q64 == OpSize.W16) = false := rfl
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, hQneW, hEff,
          hCan, hR32, X86.sext64, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide),
          X86.CpuState.writeRegSize, X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState,
          X86.CpuState.setRip, X86.CpuState.writeReg64, X86Regs.writeReg64])
      · simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp,
          argAt, Val.asInt, v32]
        exact X86.Entails.rfl
    · contradiction

/-- Soundness of `stepLeaInsn?` (64-bit & 32-bit general SIB). -/
public theorem stepLeaInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {sz : OpSize} {dst : Reg64} {addr : X86.MemAddr}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea sz dst addr, bs.length))
    (hStep : stepLeaInsn? m rspAllocaOff? sz dst addr = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepLeaInsn? at hStep
  split at hStep
  · contradiction
  · cases hSz : sz <;> rw [hSz] at hStep
    · cases hStep
    · cases hStep
    · -- D32 SIB LEA
      cases hAddr : memAddrOps m rspAllocaOff? addr with
      | none => simp [hAddr] at hStep
      | some pair =>
          rcases pair with ⟨aOps, nA⟩
          simp only [hAddr, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, _, rfl⟩
          intro rb env k hG
          refine l1_start fun hag => ?_
          obtain ⟨_, hRip, hA32, xs, hXsLen, hWp⟩ := wpOps_memAddrOps ctx hag hG hAddr
          let eff := addrEff rb addr
          let res64 : BitVec 64 := (eff.truncate 32).zeroExtend 64
          rw [hWp]
          have hTail :
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
                [.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]]
                (.int .w64 eff :: (xs ++ env)) k =
              k (.int .w64 res64 :: .int .w32 (eff.truncate 32) :: .int .w64 eff :: (xs ++ env)) := by
            simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, 
              evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil, res64]
          rw [hTail]
          refine reaches_lift_det
            (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst res64) hext hpos hle15 hdec
              fun s hRun hRipS hRb => by
                have hEff : X86.evalEffectiveOffset s addr bs.length = eff := by
                  rw [cert_evalOff_of_none s hRip hA32, cert_eff_eq_of_ofState hRb addr]
                (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hSz, hEff,
                  X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.EvalResult.pure,
                  hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip,
                  X86Regs.writeReg64, res64]))
            (by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA + 2)
                  (xs := .int .w64 res64 :: .int .w32 (eff.truncate 32) :: .int .w64 eff :: xs)
                  (by simp [hXsLen]) rfl) rfl
    · -- Q64 SIB LEA
      cases hAddr : memAddrOps m rspAllocaOff? addr with
      | none => simp [hAddr] at hStep
      | some pair =>
          rcases pair with ⟨aOps, nA⟩
          simp only [hAddr, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, _, rfl⟩
          intro rb env k hG
          refine l1_start fun hag => ?_
          obtain ⟨_, hRip, hA32, xs, hXsLen, hWp⟩ := wpOps_memAddrOps ctx (rest := []) hag hG hAddr
          let eff := addrEff rb addr
          simp only [List.append_nil, cert_wpOps_nil] at hWp
          rw [hWp]
          refine reaches_lift_det
            (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst eff) hext hpos hle15 hdec
              fun s hRun hRipS hRb => by
                have hEff : X86.evalEffectiveOffset s addr bs.length = eff := by
                  rw [cert_evalOff_of_none s hRip hA32, cert_eff_eq_of_ofState hRb addr]
                (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hSz, hEff,
                  X86.CpuState.writeRegSize, X86.EvalResult.pure,
                  hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip,
                  X86.CpuState.writeReg64, X86Regs.writeReg64]))
            (by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA)
                  (xs := .int .w64 eff :: xs) (by simp [hXsLen]) rfl) rfl

set_option maxHeartbeats 600000 in
public theorem stepAluExtInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr} {op : X86.AluOp} {sz : OpSize}
    {dst : X86.RmOperand} {src : X86.Operand}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEvalEq : ∀ s : X86.State, X86.execInstPure inst bs.length s = X86.evalAlu op sz dst src bs.length s)
    (hStep : stepAluExtInsn? m rspAllocaOff? op sz dst src = some (expOps, nPush, mNext))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepAluExtInsn? at hStep; dsimp only at hStep
  cases hDst : dst with
  | mem addr =>
      rw [hDst] at hStep; dsimp only at hStep
      cases hIsCmp : (op == .cmp) with
      | false =>
          simp only [hIsCmp, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hRop : aluOpToRmw? op with
          | none => simp [hRop] at hStep
          | some rop =>
              rw [hRop] at hStep; dsimp only at hStep
              cases hAddr : memAddrOps m rspAllocaOff? addr with
              | none => simp [hAddr] at hStep
              | some pA =>
                  rcases pA with ⟨aOps, nA⟩; rw [hAddr] at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · rename_i bOps nB vb hB
                    cases hC : aluCoreOps op (opSizeW sz) 0 (vb + 1) none with
                      | none => simp [hC] at hStep
                      | some tC =>
                          rcases tC with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩
                          rw [hC] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                          rw [show aOps ++ bOps ++ [.rmwAtm rop (opSizeMemW sz) .seqCst nB vb] ++ cOps =
                              (aOps ++ bOps) ++ (.rmwAtm rop (opSizeMemW sz) .seqCst nB vb :: cOps) by simp [List.append_assoc]]
                          refine cert_l1_mem_rmw_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) fun rb env k hG hag => ?_
                          obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ :=
                            wpOps_memAddrOps ctx (rest := bOps ++ (.rmwAtm rop (opSizeMemW sz) .seqCst nB vb :: cOps)) (k := k) hag hG hAddr
                          let eff := addrEff rb addr; let pfxA : List Val := .int .w64 eff :: xsA
                          have hPfxALen : pfxA.length = nA := by simp [pfxA, hXsALen]
                          obtain ⟨bW, xsB, hXsBLen, hWpB, hGetB, hReadSrc⟩ :=
                            cert_wpOps_aluSrcNonMem ctx (prefixVals := pfxA) (shift := nA)
                              (rest := .rmwAtm rop (opSizeMemW sz) .seqCst nB vb :: cOps) (k := k) hag hPfxALen hB
                          refine ⟨eff, .int (opSizeW sz) bW, xsB ++ pfxA,
                            by rw [List.append_assoc, hWpA]; simpa [pfxA, eff, List.append_assoc] using hWpB,
                            by rw [List.append_assoc, cert_envGet_append_ge (by omega), show nB - xsB.length = 0 by omega]; rfl,
                            hGetB, fun memBs hMemLen => ?_⟩
                          obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                          let pfx2 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: (xsB ++ pfxA)
                          have hPfx2Len : pfx2.length = nA + nB + 1 := by simp [pfx2, hXsBLen, hPfxALen]; omega
                          obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ :=
                            cert_wpOps_aluCoreOps ctx (op := op) (sz := sz) (a := aW) (b := bW) (cin := false)
                              (env := pfx2 ++ env) (rest := []) (k := k) hC (by simpa [pfx2] using hValDec)
                              (by simpa [pfx2, envGet_cons_succ, List.append_assoc] using hGetB) (by intro _ h; cases h)
                          rcases cert_evalAlu_core_match op sz aW bW false rb.rflags.df with ⟨hmRes, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                          have hRmwRes : evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW) =
                              .int (opSizeW sz) (certAluResW op (opSizeW sz) aW bW false) := by rw [hValDec]; exact cert_evalRmwVal_opSize_eq op rop hRop sz aW bW
                          let q := certAluQuad op sz aW bW false rb.rflags.df
                          refine ⟨rb.setRFlags q.2.1, 0#16, q.2.2.1, ?_, fun rbF hAg => ⟨(xsC ++ pfx2) ++ env, ?_, ?_⟩⟩
                          · intro s hRun hRipS hRb hCanW hCanR hRead
                            have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                            have hRa : X86.readRmOperand s sz (.mem addr) bs.length = .ok (aW.zeroExtend 64) := by
                              simp [X86.readRmOperand, hEff, hReadMem s.mem eff (by rwa [hMemLen] at hCanR) hRead]
                            have hWrt : X86.writeOpSize s.mem sz eff ((certAluResW op (opSizeW sz) aW bW false).zeroExtend 64) =
                                some (s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW)))) := by
                              rw [hRmwRes]; exact cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff _
                                (by rw [Val.encodeLE_length, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW; exact hCanW)
                            rw [hEvalEq s, hDst]; cases op <;> simp only [aluOpToRmw?, Option.some.injEq, reduceCtorEq] at hRop
                            all_goals
                              dsimp only [q, certAluQuad] at hmRes ⊢
                              simp only [X86.evalAlu, hRa, hReadSrc s bs.length hRb, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl,
                                hmRes, X86.writeRmOperand, hEff, hWrt, hRun, hRipS, X86.CpuState.setMem, X86.CpuState.setRip, X86.CpuState.setRFlags]
                              subst hRb; simp [X86Regs.ofState, X86Regs.setRFlags]
                          · rw [show Val.decodeLE (opSizeMemW sz) memBs :: (xsB ++ pfxA ++ env) = pfx2 ++ env by simp [pfx2, List.append_assoc],
                                show cOps = cOps ++ [] by simp, hWpC, cert_wpOps_nil]; simpa [List.append_assoc] using X86.Entails.rfl
                          · exact cert_envAgrees_killAf_flags (xs := xsC ++ pfx2) hag (by simp [hXsCLen, hPfx2Len]; omega) hAg
                              (certAluQuad_noU op sz aW bW false rb.rflags.df)
                              (by rw [List.append_assoc]; exact hCf) (by rw [List.append_assoc]; exact hPf)
                              (by rw [List.append_assoc]; exact hZf) (by rw [List.append_assoc]; exact hSf)
                              (by rw [List.append_assoc]; exact hOf) hmCf hmPf hmZf hmSf hmOf hmDf
      | true =>
        have hOpCmp : op = .cmp := by cases op <;> first | rfl | cases hIsCmp
        subst hOpCmp; simp only [hIsCmp, ↓reduceIte] at hStep
        cases hAddr : memAddrOps m rspAllocaOff? addr with
        | none => simp [hAddr] at hStep
        | some pA =>
            rcases pA with ⟨aOps, nA⟩; rw [hAddr] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · rename_i bOps nB vb hB
              cases hC : aluCoreOps .cmp (opSizeW sz) nB vb none with
                | none => simp [hC] at hStep
                | some tC =>
                    rcases tC with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩
                    rw [hC] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                    rw [show aOps ++ [.load (opSizeMemW sz) 0] ++ bOps ++ cOps = aOps ++ (.load (opSizeMemW sz) 0 :: (bOps ++ cOps)) by simp [List.append_assoc]]
                    refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) fun rb env k hG hag => ?_
                    obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ := wpOps_memAddrOps ctx (rest := .load (opSizeMemW sz) 0 :: (bOps ++ cOps)) (k := k) hag hG hAddr
                    let eff := addrEff rb addr
                    refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
                    obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                    let pfx : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA
                    have hPfxLen : pfx.length = nA + 1 := by simp [pfx, hXsALen]
                    obtain ⟨bW, xsB, hXsBLen, hWpB, hGetB, hReadSrc⟩ :=
                      cert_wpOps_aluSrcNonMem ctx (prefixVals := pfx) (shift := nA + 1) (rest := cOps) (k := k) hag hPfxLen hB
                    have hGetA : envGet (xsB ++ pfx ++ env) nB = .int (opSizeW sz) aW := by
                      rw [List.append_assoc, cert_envGet_append_ge (by omega), show nB - xsB.length = 0 by omega]; simpa [pfx] using hValDec
                    obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ :=
                      cert_wpOps_aluCoreOps ctx (op := .cmp) (sz := sz) (a := aW) (b := bW) (cin := false) (rest := []) (k := k) hC hGetA hGetB (by intro _ h; cases h)
                    rcases cert_evalAlu_core_match .cmp sz aW bW false rb.rflags.df with ⟨_, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                    let flags := (X86.computeSub sz (aW.zeroExtend 64) (bW.zeroExtend 64) false rb.rflags.df).2
                    refine ⟨rb.setRFlags flags, 0#16, X86.RFlagsMask.none, ?_, fun rbF hAg => ⟨(xsC ++ xsB ++ pfx) ++ env, ?_, ?_⟩⟩
                    · intro s hRun hRipS hRb hCan hRead
                      have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                      simp [hEvalEq, X86.evalAlu, hDst, X86.readRmOperand, hEff, hReadMem s.mem eff hCan hRead,
                        hReadSrc s bs.length hRb, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl,
                        hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.setRFlags, flags]
                    · rw [show Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsA ++ env) = pfx ++ env by simp [pfx],
                          hWpB, show cOps = cOps ++ [] by simp, hWpC, cert_wpOps_nil]; simpa [List.append_assoc] using X86.Entails.rfl
                    · exact cert_envAgrees_killAf_flags (xs := xsC ++ xsB ++ pfx) hag (by simp [hXsCLen, hXsBLen, hPfxLen]; omega) hAg
                        ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simpa [List.append_assoc] using hCf) (by simpa [List.append_assoc] using hPf)
                        (by simpa [List.append_assoc] using hZf) (by simpa [List.append_assoc] using hSf)
                        (by simpa [List.append_assoc] using hOf) hmCf hmPf hmZf hmSf hmOf hmDf
  | reg _ | reg8 _ =>
      rw [hDst] at hStep; dsimp only at hStep; rw [← hDst] at hStep
      cases hRm : rmRegOfSize? sz dst with
      | none => simp [hRm] at hStep
      | some d =>
          rw [hRm] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · cases hLkD : m.lookup (.gpr d) with
            | none => simp [hLkD] at hStep
            | some vD =>
                rw [hLkD] at hStep; dsimp only at hStep
                generalize hTr : truncGprSizeOps sz vD = trA; rcases trA with ⟨aOps, nA, va0⟩
                rw [hTr] at hStep; dsimp only at hStep
                -- Shared step-semantics and post-agreement helper for register-destination ALU (both mem-src and pure-src)
                have hRegDstExec : ∀ (rb : X86Regs) (bW : BitVec (opSizeW sz).bits) (s : X86.State),
                    let aW := (rb.readReg64 d).truncate (opSizeW sz).bits
                    let q := certAluQuad op sz aW bW rb.rflags.cf rb.rflags.df
                    let res64 := certRes64 (rb.readReg64 d) sz (certAluResW op (opSizeW sz) aW bW rb.rflags.cf)
                    let rb' := if op = .cmp then rb.setRFlags q.2.1 else (rb.writeReg64 d res64).setRFlags q.2.1
                    s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
                    X86.readOperand s sz src bs.length = .ok (bW.zeroExtend 64) →
                    let r := X86.execInstPure inst bs.length s
                    r.state.status = .Running ∧ r.state.rip = pc + BitVec.ofNat 64 bs.length ∧
                    X86Regs.ofState r.state = rb' ∧ r.state.mem = s.mem ∧
                    r.state.fsBase = s.fsBase ∧ r.state.gsBase = s.gsBase ∧ r.state.os = s.os ∧
                    r.undefGpr = 0#16 ∧ r.undefFlags = q.2.2.1 := by
                  intro rb bW s aW q res64 rb' hRun hRipS hRb hRbSrc
                  have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1
                  have hWr := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 (certAluResW op (opSizeW sz) aW bW rb.rflags.cf)
                  rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWr
                  have hmR := (cert_evalAlu_core_match op sz aW bW rb.rflags.cf rb.rflags.df).1
                  by_cases hCmp : op = .cmp
                  · subst hCmp
                    simp [hEvalEq, X86.evalAlu, hRa, hRbSrc, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl,
                      hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.setRFlags,
                      X86Regs.setRFlags, rb', q, certAluQuad, aW]
                  · have hEval : X86.evalAlu op sz dst src bs.length s =
                        { state := ((s.writeReg64 d res64).setRFlags q.2.1).setRip (pc + BitVec.ofNat 64 bs.length)
                          undefFlags := q.2.2.1, undefGpr := 0#16 } := by
                      unfold X86.evalAlu
                      rw [hRa, hRbSrc, hRipS, show s.rflags.cf = rb.rflags.cf by rw [← hRb]; rfl,
                          show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl]
                      cases op with
                      | cmp => exact absurd rfl hCmp
                      | add | adc | sub | sbb | and | or | xor => dsimp only [q, certAluQuad, aW] at hmR ⊢; rw [hmR, hWr]; simp [res64]
                    simp [hEvalEq, hEval, hRun, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64,
                      X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, rb', hCmp]
                have hRegDstPost : ∀ (rb rbF : X86Regs) (env pfx xsC : List Val) (nP nC : Nat)
                    (vRes vCf vPf vZf vSf vOf : VarId) (wOps : List Op) (nW vRes64 : Nat) (mTarget : SymLocs)
                    (bW : BitVec (opSizeW sz).bits) (k : List Val → X86.SepProp),
                    let aW := (rb.readReg64 d).truncate (opSizeW sz).bits
                    let q := certAluQuad op sz aW bW rb.rflags.cf rb.rflags.df
                    let resW := certAluResW op (opSizeW sz) aW bW rb.rflags.cf
                    let res64 := certRes64 (rb.readReg64 d) sz resW
                    let rb' := if op = .cmp then rb.setRFlags q.2.1 else (rb.writeReg64 d res64).setRFlags q.2.1
                    x86EnvAgrees m.toMap env rb → pfx.length = nP → xsC.length = nC →
                    X86Regs.agreeExcept 0#16 q.2.2.1 rb' rbF →
                    envGet (xsC ++ pfx ++ env) vRes = .int (opSizeW sz) resW →
                    envGet (xsC ++ pfx ++ env) vCf = .bool (certAluCfOut op (opSizeW sz) aW bW rb.rflags.cf) →
                    envGet (xsC ++ pfx ++ env) vPf = .bool (bvPopcnt (resW.truncate 8) % 2 == 0) →
                    envGet (xsC ++ pfx ++ env) vZf = .bool (resW == BitVec.ofNat (opSizeW sz).bits 0) →
                    envGet (xsC ++ pfx ++ env) vSf = .bool (evalCmpPred .slt (opSizeW sz) resW (BitVec.ofNat (opSizeW sz).bits 0)) →
                    envGet (xsC ++ pfx ++ env) vOf = .bool (certAluOfOut op (opSizeW sz) aW bW rb.rflags.cf) →
                    (if op = .cmp then wOps = [] ∧ nW = 0 ∧
                        mTarget = ((m.shift (nP + nC)).kill (.flag .af)).setMany
                          [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]
                     else (wOps, nW, vRes64) = writeGprSizeOps sz (vD + nP + nC) vRes ∧
                        mTarget = symAluFlags m d (nP + nC + nW) vRes64 (vCf + nW) (vPf + nW) (vZf + nW) (vSf + nW) (vOf + nW)) →
                    ∃ env', wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit wOps (xsC ++ pfx ++ env) k ⊢ k env' ∧
                      x86EnvAgrees mTarget.toMap env' rbF := by
                  intro rb rbF env pfx xsC nP nC vRes vCf vPf vZf vSf vOf wOps nW vRes64 mTarget bW k
                    aW q resW res64 rb' hag hPL hCL hAg hRes hCf hPf hZf hSf hOf hBr
                  rcases cert_evalAlu_core_match op sz aW bW rb.rflags.cf rb.rflags.df with ⟨_, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                  have hNoU := certAluQuad_noU op sz aW bW rb.rflags.cf rb.rflags.df
                  by_cases hCmp : op = .cmp
                  · dsimp only [rb'] at hAg; simp only [hCmp, ↓reduceIte] at hBr hAg; rcases hBr with ⟨rfl, rfl, rfl⟩
                    refine ⟨(xsC ++ pfx) ++ env, by simpa [cert_wpOps_nil] using X86.Entails.rfl,
                      cert_envAgrees_killAf_flags (xs := xsC ++ pfx) hag (by simp only [List.length_append, hCL, hPL]; omega) hAg hNoU
                        hCf hPf hZf hSf hOf hmCf hmPf hmZf hmSf hmOf hmDf⟩
                  · dsimp only [rb'] at hAg; simp only [hCmp, ↓reduceIte] at hBr hAg; rcases hBr with ⟨hW, rfl⟩
                    have hOld : envGet (xsC ++ pfx ++ env) (vD + nP + nC) = .int .w64 (rb.readReg64 d) := by
                      rw [show vD + nP + nC = vD + (xsC ++ pfx).length by rw [List.length_append, hCL, hPL]; ac_rfl, envGet_append_right]
                      exact cert_lookup_gpr hag hLkD
                    have hWpW := cert_wpOps_writeGprSizeOps ctx sz (vD + nP + nC) vRes (rb.readReg64 d) resW (rest := []) (k := k) hOld hRes
                    rw [← hW] at hWpW; dsimp only at hWpW; rcases hWpW with ⟨xsW, hXsWLen, hWpW', hGetRes64⟩
                    have hSh : ∀ v, envGet ((xsW ++ xsC ++ pfx) ++ env) (v + nW) = envGet (xsC ++ pfx ++ env) v := fun v => by
                      rw [show (xsW ++ xsC ++ pfx) ++ env = xsW ++ (xsC ++ pfx ++ env) by simp [List.append_assoc],
                          ← hXsWLen, envGet_append_shift]
                    refine ⟨(xsW ++ xsC ++ pfx) ++ env,
                      by rw [show wOps = wOps ++ [] by simp, hWpW', cert_wpOps_nil]; simpa [List.append_assoc] using X86.Entails.rfl,
                      cert_envAgrees_killAf_reg_flags (xs := xsW ++ xsC ++ pfx) hag (by simp only [List.length_append, hXsWLen, hCL, hPL]; omega) hAg hNoU
                        (by simpa [List.append_assoc] using hGetRes64)
                        (by rw [hSh]; exact hCf) (by rw [hSh]; exact hPf) (by rw [hSh]; exact hZf)
                        (by rw [hSh]; exact hSf) (by rw [hSh]; exact hOf) hmCf hmPf hmZf hmSf hmOf hmDf⟩
                have hGetCfGen : ∀ (rb : X86Regs) (env pfx : List Val) (nP : Nat),
                    x86EnvAgrees m.toMap env rb → pfx.length = nP →
                    ∀ v, (if (op == .adc || op == .sbb) then (m.lookup (.flag .cf)).map (· + nP) else none) = some v →
                    envGet (pfx ++ env) v = .bool rb.rflags.cf := by
                  intro rb env pfx nP hag hPL v hv
                  split at hv
                  · cases hLkCf : m.lookup (.flag .cf) with
                    | none => simp [hLkCf] at hv
                    | some vCf0 =>
                        simp only [hLkCf, Option.map_some, Option.some.injEq] at hv; subst hv
                        rw [← hPL, envGet_append_right]; exact hag (.flag .cf) vCf0 hLkCf
                  · cases hv
                by_cases hSrcMem : ∃ addr, src = .mem addr
                · rcases hSrcMem with ⟨addr, hSrc⟩; rw [hSrc] at hStep; dsimp only at hStep
                  cases hAddr : memAddrOps (m.shift nA) rspAllocaOff? addr with
                  | none => simp [hAddr] at hStep
                  | some pAddr =>
                      rcases pAddr with ⟨addrOps, nAddr⟩; rw [hAddr] at hStep; dsimp only at hStep
                      cases hC : aluCoreOps op (opSizeW sz) (va0 + (nAddr + 1)) 0
                          (if (op == .adc || op == .sbb) then (m.lookup (.flag .cf)).map (· + nA + (nAddr + 1)) else none) with
                      | none => rw [hC] at hStep; cases hStep
                      | some tC =>
                          rcases tC with ⟨cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; dsimp only at hStep
                          have hRunMem : ∀ (wOps : List Op) (nW vRes64 : Nat) (mTarget : SymLocs),
                              (if op = .cmp then wOps = [] ∧ nW = 0 ∧
                                  mTarget = ((m.shift (nA + (nAddr + 1) + nC)).kill (.flag .af)).setMany
                                    [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]
                               else (wOps, nW, vRes64) = writeGprSizeOps sz (vD + nA + (nAddr + 1) + nC) vRes ∧
                                  mTarget = symAluFlags m d (nA + (nAddr + 1) + nC + nW) vRes64 (vCf + nW) (vPf + nW) (vZf + nW) (vSf + nW) (vOf + nW)) →
                              X86L1StepSimG ctx (X86.codeAt pc bs) pc
                                (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
                                (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mTarget.toMap
                                ((aOps ++ addrOps) ++ (.load (opSizeMemW sz) 0 :: (cOps ++ wOps))) := by
                            intro wOps nW vRes64 mTarget hBranch
                            refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) fun rb env k hG hag => ?_
                            have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d)
                              (rest := addrOps ++ (.load (opSizeMemW sz) 0 :: (cOps ++ wOps))) (k := k) (cert_lookup_gpr hag hLkD)
                            rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsA, hXsALen, hWpA, hGetA0⟩
                            have hagA : x86EnvAgrees (m.shift nA).toMap (xsA ++ env) rb := by
                              rw [SymLocs.toMap_shift, ← hXsALen]; exact x86EnvAgrees_push_list hag xsA
                            obtain ⟨hSeg, hRip, hA32, xsAddr, hXsAddrLen, hWpAddr⟩ :=
                              wpOps_memAddrOps ctx (rest := .load (opSizeMemW sz) 0 :: (cOps ++ wOps)) hagA hG hAddr
                            let eff := addrEff rb addr
                            refine ⟨eff, xsAddr ++ xsA, by rw [List.append_assoc, hWpA, hWpAddr, List.append_assoc], fun memBs hMemLen => ?_⟩
                            obtain ⟨bW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                            let aW := (rb.readReg64 d).truncate (opSizeW sz).bits
                            let midVals : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsAddr
                            have hMidLen : midVals.length = nAddr + 1 := by simp [midVals, hXsAddrLen]
                            obtain ⟨xsC, hXsCLen, hWpC, hResC, hCfC, hPfC, hZfC, hSfC, hOfC⟩ :=
                              cert_wpOps_aluCoreOps ctx (op := op) (sz := sz) (a := aW) (b := bW) (cin := rb.rflags.cf) (rest := wOps) (k := k) hC
                                (by rw [← hMidLen, envGet_append_shift]; exact hGetA0)
                                (by simpa [midVals] using hValDec)
                                (fun v hv => by
                                  rw [← List.append_assoc]
                                  exact hGetCfGen rb env (midVals ++ xsA) (nA + (nAddr + 1)) hag (by simp [hMidLen, hXsALen]; omega) v
                                    (by simpa [Nat.add_assoc] using hv))
                            let q := certAluQuad op sz aW bW rb.rflags.cf rb.rflags.df
                            let res64 := certRes64 (rb.readReg64 d) sz (certAluResW op (opSizeW sz) aW bW rb.rflags.cf)
                            refine ⟨if op = .cmp then rb.setRFlags q.2.1 else (rb.writeReg64 d res64).setRFlags q.2.1, 0#16, q.2.2.1,
                              fun s hRun hRipS hRb hCan hRead => hRegDstExec rb bW s hRun hRipS hRb (by
                                have hEff : X86.evalAddr s addr bs.length = eff := by rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                                simp [hSrc, X86.readOperand, hEff, hReadMem s.mem eff hCan hRead]),
                              fun rbF hAg => ?_⟩
                            obtain ⟨env', hEnt, hAg'⟩ := hRegDstPost rb rbF env (midVals ++ xsA) xsC (nA + (nAddr + 1)) nC
                              vRes vCf vPf vZf vSf vOf wOps nW vRes64 mTarget bW k hag (by simp [hMidLen, hXsALen]; omega) hXsCLen hAg
                              (by simpa [List.append_assoc] using hResC) (by simpa [List.append_assoc] using hCfC)
                              (by simpa [List.append_assoc] using hPfC) (by simpa [List.append_assoc] using hZfC)
                              (by simpa [List.append_assoc] using hSfC) (by simpa [List.append_assoc] using hOfC)
                              (by simpa [Nat.add_assoc] using hBranch)
                            refine ⟨env', ?_, hAg'⟩
                            rw [show Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsAddr ++ xsA ++ env) = midVals ++ (xsA ++ env) by simp [midVals, List.append_assoc], hWpC]
                            simpa [List.append_assoc] using hEnt
                          by_cases hCmpB : (op == .cmp) = true
                          · have hCmp : op = .cmp := by cases op <;> first | rfl | exact absurd hCmpB (by decide)
                            simp only [hCmpB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                            rcases hStep with ⟨rfl, _, rfl⟩; simpa [List.append_assoc] using hRunMem [] 0 0 _ (by simp [hCmp])
                          · have hCmp : op ≠ .cmp := fun h => hCmpB (by rw [h]; rfl)
                            simp only [hCmpB] at hStep
                            generalize hWr : writeGprSizeOps sz (vD + nA + (nAddr + 1) + nC) vRes = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                            rw [hWr] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                            simpa [List.append_assoc] using hRunMem wOps nW vRes64 _ (by simp [hCmp, hWr])
                · split at hStep
                  · cases hStep
                  · rename_i bOps nB vb hBRaw
                    cases hC : aluCoreOps op (opSizeW sz) (va0 + nB) vb
                          (if (op == .adc || op == .sbb) then (m.lookup (.flag .cf)).map (· + nA + nB) else none) with
                      | none => rw [hC] at hStep; cases hStep
                      | some tC =>
                          rcases tC with ⟨cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; dsimp only at hStep
                          have hRunPure : ∀ (wOps : List Op) (nW vRes64 : Nat) (mTarget : SymLocs),
                              (if op = .cmp then wOps = [] ∧ nW = 0 ∧
                                  mTarget = ((m.shift (nA + nB + nC)).kill (.flag .af)).setMany
                                    [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]
                               else (wOps, nW, vRes64) = writeGprSizeOps sz (vD + nA + nB + nC) vRes ∧
                                  mTarget = symAluFlags m d (nA + nB + nC + nW) vRes64 (vCf + nW) (vPf + nW) (vZf + nW) (vSf + nW) (vOf + nW)) →
                              X86L1StepSim ctx (X86.codeAt pc bs) pc
                                (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mTarget.toMap
                                (aOps ++ bOps ++ cOps ++ wOps) := by
                            intro wOps nW vRes64 mTarget hBranch
                            refine cert_l1_pure_undef ctx hext hpos hle15 hdec (hdet := hdet) (hnoHi32 := hnoHi32) fun rb env k hag => ?_
                            have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d)
                              (rest := bOps ++ cOps ++ wOps) (k := k) (cert_lookup_gpr hag hLkD)
                            rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsA, hXsALen, hWpA, hGetA0⟩
                            obtain ⟨bW, xsB, hXsBLen, hWpB, hGetB, hReadSrc⟩ :=
                              cert_wpOps_aluSrcNonMem ctx (sz := sz) (src := src) (bOps := bOps) (nB := nB) (vb := vb)
                                (prefixVals := xsA) (shift := nA) (rest := cOps ++ wOps) (k := k) hag hXsALen
                                (by cases src with | mem a => exact absurd ⟨a, rfl⟩ hSrcMem | imm _ | reg _ | reg8 _ => exact hBRaw)
                            let aW := (rb.readReg64 d).truncate (opSizeW sz).bits
                            obtain ⟨xsC, hXsCLen, hWpC, hResC, hCfC, hPfC, hZfC, hSfC, hOfC⟩ :=
                              cert_wpOps_aluCoreOps ctx (op := op) (sz := sz) (a := aW) (b := bW) (cin := rb.rflags.cf) (rest := wOps) (k := k) hC
                                (by rw [List.append_assoc, ← hXsBLen, envGet_append_shift]; exact hGetA0) hGetB
                                (fun v hv => hGetCfGen rb env (xsB ++ xsA) (nA + nB) hag (by simp [hXsBLen, hXsALen]; omega) v (by simpa [Nat.add_assoc] using hv))
                            let q := certAluQuad op sz aW bW rb.rflags.cf rb.rflags.df
                            let res64 := certRes64 (rb.readReg64 d) sz (certAluResW op (opSizeW sz) aW bW rb.rflags.cf)
                            refine ⟨if op = .cmp then rb.setRFlags q.2.1 else (rb.writeReg64 d res64).setRFlags q.2.1, 0#16, q.2.2.1,
                              fun s hRun hRipS hRb => hRegDstExec rb bW s hRun hRipS hRb (hReadSrc s bs.length hRb),
                              fun rbF hAg => ?_⟩
                            obtain ⟨env', hEnt, hAg'⟩ := hRegDstPost rb rbF env (xsB ++ xsA) xsC (nA + nB) nC
                              vRes vCf vPf vZf vSf vOf wOps nW vRes64 mTarget bW k hag (by simp [hXsBLen, hXsALen]; omega) hXsCLen hAg
                              (by simpa [List.append_assoc] using hResC) (by simpa [List.append_assoc] using hCfC)
                              (by simpa [List.append_assoc] using hPfC) (by simpa [List.append_assoc] using hZfC)
                              (by simpa [List.append_assoc] using hSfC) (by simpa [List.append_assoc] using hOfC)
                              (by simpa [Nat.add_assoc] using hBranch)
                            refine ⟨env', ?_, hAg'⟩
                            rw [show aOps ++ bOps ++ cOps ++ wOps = aOps ++ (bOps ++ cOps ++ wOps) by simp [List.append_assoc],
                                hWpA, show bOps ++ cOps ++ wOps = bOps ++ (cOps ++ wOps) by simp [List.append_assoc], hWpB, hWpC]
                            simpa [List.append_assoc] using hEnt
                          by_cases hCmpB : (op == .cmp) = true
                          · have hCmp : op = .cmp := by cases op <;> first | rfl | exact absurd hCmpB (by decide)
                            simp only [hCmpB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                            rcases hStep with ⟨rfl, _, rfl⟩
                            exact cert_stepSim_to_guard (by simpa [List.append_nil] using hRunPure [] 0 0 _ (by simp [hCmp]))
                          · have hCmp : op ≠ .cmp := fun h => hCmpB (by rw [h]; rfl)
                            simp only [hCmpB] at hStep
                            generalize hWr : writeGprSizeOps sz (vD + nA + nB + nC) vRes = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                            rw [hWr] at hStep; rcases hStep with ⟨rfl, _, rfl⟩
                            exact cert_stepSim_to_guard (hRunPure wOps nW vRes64 _ (by simp [hCmp, hWr]))

/-- Soundness of `stepTestMemInsn?` (`.test sz (.mem addr) rhs` across all widths). -/
public theorem stepTestMemInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {sz : OpSize}
    {lhs : X86.RmOperand} {rhs : X86.Operand}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test sz lhs rhs, bs.length))
    (hStep : stepTestMemInsn? m rspAllocaOff? sz lhs rhs = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepTestMemInsn? at hStep
  cases lhs with
  | reg _ | reg8 _ => simp at hStep
  | mem addr =>
      dsimp only at hStep
      cases hAddr : memAddrOps m rspAllocaOff? addr with
      | none => simp [hAddr] at hStep
      | some pA =>
          rcases pA with ⟨aOps, nA⟩
          rw [hAddr] at hStep; dsimp only at hStep
          split at hStep
          · cases hStep
          · rename_i bOps nB vb hB
            cases hC : aluCoreOps .and (opSizeW sz) nB vb none with
              | none => simp [hC] at hStep
              | some tC =>
                  rcases tC with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩
                  rw [hC] at hStep
                  simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, _, rfl⟩
                  rw [show aOps ++ [.load (opSizeMemW sz) 0] ++ bOps ++ cOps =
                      aOps ++ (.load (opSizeMemW sz) 0 :: (bOps ++ cOps)) by simp [List.append_assoc]]
                  refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec ?_
                  intro rb env k hG hag
                  obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ :=
                    wpOps_memAddrOps ctx (rest := .load (opSizeMemW sz) 0 :: (bOps ++ cOps)) (k := k) hag hG hAddr
                  let eff := addrEff rb addr
                  refine ⟨eff, xsA, by simpa [eff] using hWpA, fun memBs hMemLen => ?_⟩
                  obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                  let pfx : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA
                  have hPfxLen : pfx.length = nA + 1 := by simp [pfx, hXsALen]
                  obtain ⟨bW, xsB, hXsBLen, hWpB, hGetB, hReadSrc⟩ :=
                    cert_wpOps_aluSrcNonMem ctx (prefixVals := pfx) (shift := nA + 1) (rest := cOps) (k := k) hag hPfxLen hB
                  have hGetA : envGet (xsB ++ pfx ++ env) nB = .int (opSizeW sz) aW := by
                    rw [List.append_assoc, show nB = 0 + xsB.length by omega, envGet_append_right]
                    simpa [pfx] using hValDec
                  obtain ⟨xsC, hXsCLen, hWpC, _, hCfC, hPfC, hZfC, hSfC, hOfC⟩ :=
                    cert_wpOps_aluCoreOps ctx (op := .and) (sz := sz) (a := aW) (b := bW) (cin := false) (rest := []) (k := k) hC hGetA hGetB (by intro _ h; cases h)
                  have hAndEq : (aW.zeroExtend 64 &&& bW.zeroExtend 64) &&& X86.opSizeMask sz = (aW &&& bW).zeroExtend 64 := by
                    apply BitVec.eq_of_getLsbD_eq; intro i hi
                    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, cert_opSizeMask_getLsbD sz i hi,
                      hi, decide_true, Bool.true_and]
                    by_cases hlt : i < (opSizeW sz).bits
                    · simp [hlt]
                    · simp [hlt, cert_getLsbD_ge _ _ (Nat.le_of_not_lt hlt)]
                  rcases cert_computeLogic_all sz (aW &&& bW) rb.rflags.df with ⟨hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, hmU⟩
                  let flags := (X86.computeLogicFlags sz ((aW &&& bW).zeroExtend 64) rb.rflags.df).1
                  refine ⟨rb.setRFlags flags, 0#16, { af := true }, ?_, fun rbF hAg => ?_⟩
                  · intro s hRun hRipS hRb hCan hRead
                    have hEff : X86.evalAddr s addr bs.length = eff := by
                      rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                    have hRa : X86.readRmOperand s sz (.mem addr) bs.length = .ok (aW.zeroExtend 64) := by
                      simp [X86.readRmOperand, hEff, hReadMem s.mem eff hCan hRead]
                    have hRbSrc := hReadSrc s bs.length hRb
                    have hDfS : s.rflags.df = rb.rflags.df := by rw [← hRb]; rfl
                    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalTest, hRa, hRbSrc, hAndEq,
                      hDfS, hmU, hRun, hRipS, X86.CpuState.setRip, X86.CpuState.setRFlags])
                    subst hRb
                    simp [X86Regs.ofState, X86Regs.setRFlags, flags]
                  · refine ⟨(xsC ++ xsB ++ pfx) ++ env, ?_, ?_⟩
                    · rw [show Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsA ++ env) = pfx ++ env by simp [pfx],
                        hWpB, show cOps = cOps ++ [] by simp, hWpC, cert_wpOps_nil]
                      simpa [List.append_assoc] using X86.Entails.rfl
                    · refine cert_envAgrees_killAll_setMany (ks := [.flag .af]) (n := nA + 1 + nB + nC) hag
                        (by simp [hXsCLen, hXsBLen, hPfxLen]; omega) ?_ ?_
                      · intro l v hm
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
                        simp only [envGet, List.getD_eq_getElem?_getD, List.append_assoc] at hCfC hPfC hZfC hSfC hOfC
                        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          simp only [envGet, List.getD_eq_getElem?_getD, List.append_assoc,
                            hCfC, hPfC, hZfC, hSfC, hOfC, x86LocEnv, cert_rflags_setRFlags,
                            ← cert_ag_cf hAg (by rfl), ← cert_ag_pf hAg (by rfl), ← cert_ag_zf hAg (by rfl),
                            ← cert_ag_sf hAg (by rfl), ← cert_ag_of hAg (by rfl), flags,
                            hmCf, hmPf, hmZf, hmSf, hmOf, certAluResW, certAluCfOut, certAluOfOut]
                      · intro l hNotU hNotK
                        cases l with
                        | gpr r => simp [x86LocEnv, cert_ag_gpr hAg r (by simp)]
                        | xmm x => simp [x86LocEnv, cert_ag_xmm hAg x]
                        | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
                        | flag f => cases f with
                          | df => simp only [x86LocEnv, ← cert_ag_df hAg, cert_rflags_setRFlags, flags, hmDf]
                          | af => simp at hNotK
                          | cf | pf | zf | sf | of => simp at hNotU

/-- Shared soundness for `[lock] inc/dec [addr]` across all widths (`B8`/`W16`/`D32`/`Q64`). -/
public theorem stepUnaryMemIncDec_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr} {op : X86.UnaryOp} {sz : OpSize}
    {addr : X86.MemAddr} {m mNext : SymLocs} {rspAllocaOff? : Option Int}
    {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hEvalEq : ∀ s : X86.State, X86.execInstPure inst bs.length s = X86.evalUnary op sz (.mem addr) bs.length s)
    (hStep : stepUnaryInsn? m rspAllocaOff? op sz (.mem addr) = some (expOps, nPush, mNext))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  have hCore : ∀ (isInc : Bool),
      (op = if isInc then .inc else .dec) →
      stepUnaryInsn? m rspAllocaOff? (if isInc then .inc else .dec) sz (.mem addr) = some (expOps, nPush, mNext) →
      X86L1StepSimG ctx (X86.codeAt pc bs) pc
        (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
        (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
    intro isInc hOpEq hM
    replace hM :
        (match memAddrOps m rspAllocaOff? addr with
         | none => none
         | some (aOps, nA) =>
             let aOp : X86.AluOp := if isInc then .add else .sub
             let rop : RmwOp := if isInc then .add else .sub
             match aluCoreOps aOp (opSizeW sz) 0 1 none with
             | none => none
             | some (cOps, nC, _, _, vPf, vZf, vSf, vOf) =>
                 let nTot := nA + 2 + nC
                 let mNext' := ((m.shift nTot).kill (.flag .af)).setMany
                   [(.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]
                 some (aOps ++ [constSizeOp sz 1#64, .rmwAtm rop (opSizeMemW sz) .seqCst 1 0] ++ cOps,
                       nTot, mNext')) = some (expOps, nPush, mNext) := by
      cases isInc <;> cases sz <;> exact hM
    cases hAddr : memAddrOps m rspAllocaOff? addr with
    | none => simp [hAddr] at hM
    | some pA =>
        rcases pA with ⟨aOps, nA⟩
        rw [hAddr] at hM; dsimp only at hM
        let aOp : X86.AluOp := if isInc then .add else .sub
        let rop : RmwOp := if isInc then .add else .sub
        cases hC : aluCoreOps aOp (opSizeW sz) 0 1 none with
        | none => simp [aOp, hC] at hM
        | some tC =>
            rcases tC with ⟨cOps, nC, vRes, _, vPf, vZf, vSf, vOf⟩
            simp only [aOp, hC, Option.some.injEq, Prod.mk.injEq] at hM
            rcases hM with ⟨rfl, _, rfl⟩
            rw [show aOps ++ [constSizeOp sz 1#64, .rmwAtm rop (opSizeMemW sz) .seqCst 1 0] ++ cOps =
                (aOps ++ [constSizeOp sz 1#64]) ++ (.rmwAtm rop (opSizeMemW sz) .seqCst 1 0 :: cOps) by
                  simp [List.append_assoc]]
            refine cert_l1_mem_rmw_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := hdet) (hnoHi32 := hnoHi32) (hnoLdmxcsr := hnoLdmxcsr) ?_
            intro rb env k hG hag
            obtain ⟨hSeg, hRip, hA32, xsA, hXsALen, hWpA⟩ :=
              wpOps_memAddrOps ctx
                (rest := [constSizeOp sz 1#64] ++ (.rmwAtm rop (opSizeMemW sz) .seqCst 1 0 :: cOps))
                (k := k) hag hG hAddr
            let eff := addrEff rb addr
            let oneW : BitVec (opSizeW sz).bits := BitVec.ofNat (opSizeW sz).bits 1
            have hOneTr : (1#64 : BitVec 64).truncate (opSizeW sz).bits = oneW := by cases sz <;> rfl
            have hOneZ : oneW.zeroExtend 64 = 1#64 := by cases sz <;> rfl
            let pfx1 : List Val := .int (opSizeW sz) oneW :: .int .w64 eff :: xsA
            refine ⟨eff, .int (opSizeW sz) oneW, pfx1, ?_, rfl, rfl, fun memBs hMemLen => ?_⟩
            · rw [List.append_assoc, hWpA]
              simpa [pfx1, eff, hOneTr] using cert_wpOps_constSizeOp ctx sz 1#64
                (rest := .rmwAtm rop (opSizeMemW sz) .seqCst 1 0 :: cOps) (env := .int .w64 eff :: (xsA ++ env)) (k := k)
            · obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
              let pfx2 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: pfx1
              have hPfx2Len : pfx2.length = nA + 2 := by simp [pfx2, pfx1, hXsALen]
              have hGetA0 : envGet (pfx2 ++ env) 0 = .int (opSizeW sz) aW := by simpa [pfx2] using hValDec
              obtain ⟨xsC, hXsCLen, hWpC, _, _, hPfC, hZfC, hSfC, hOfC⟩ :=
                cert_wpOps_aluCoreOps ctx (op := aOp) (sz := sz) (a := aW) (b := oneW) (cin := false)
                  (rest := []) (k := k) hC hGetA0 rfl (by intro _ h; cases h)
              let resW : BitVec (opSizeW sz).bits := if isInc then aW + oneW else aW - oneW
              let pair := if isInc then X86.computeAdd sz (aW.zeroExtend 64) 1#64 false rb.rflags.df
                else X86.computeSub sz (aW.zeroExtend 64) 1#64 false rb.rflags.df
              have hPair : pair.1 = resW.zeroExtend 64 ∧
                  pair.2.pf = (bvPopcnt (resW.truncate 8) % 2 == 0) ∧
                  pair.2.zf = (resW == BitVec.ofNat (opSizeW sz).bits 0) ∧
                  pair.2.sf = evalCmpPred .slt (opSizeW sz) resW (BitVec.ofNat (opSizeW sz).bits 0) ∧
                  pair.2.of = evalOvfPred (if isInc then .addS else .subS) (opSizeW sz) aW oneW ∧
                  pair.2.df = rb.rflags.df := by
                cases isInc
                · rcases cert_computeSub_all sz aW oneW false rb.rflags.df with ⟨h1, _, h3, h4, h5, h6, h7⟩
                  rcases cert_evalSbb_false (opSizeW sz) aW oneW with ⟨ea, _, eo⟩
                  simp only [hOneZ, ea, eo] at h1 h3 h4 h5 h6 h7
                  exact ⟨h1, h3, h4, h5, h6, h7⟩
                · rcases cert_computeAdd_all sz aW oneW false rb.rflags.df with ⟨h1, _, h3, h4, h5, h6, h7⟩
                  rcases cert_evalAdc_false (opSizeW sz) aW oneW with ⟨ea, _, eo⟩
                  simp only [hOneZ, ea, eo] at h1 h3 h4 h5 h6 h7
                  exact ⟨h1, h3, h4, h5, h6, h7⟩
              have hRmwRes : evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs)
                  (.int (opSizeW sz) oneW) = .int (opSizeW sz) resW := by
                rw [hValDec]
                cases isInc
                · exact cert_evalRmwVal_opSize_eq .sub .sub rfl sz aW oneW
                · exact cert_evalRmwVal_opSize_eq .add .add rfl sz aW oneW
              let flags : X86.RFlags := { pair.2 with cf := rb.rflags.cf }
              refine ⟨rb.setRFlags flags, 0#16, X86.RFlagsMask.none, ?_, fun rbF hAg => ?_⟩
              · intro s hRun hRipS hRb hCanW hCanR hRead
                have hEff : X86.evalAddr s addr bs.length = eff := by
                  rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
                have hRa : X86.readRmOperand s sz (.mem addr) bs.length = .ok (aW.zeroExtend 64) := by
                  simp [X86.readRmOperand, hEff, hReadMem s.mem eff (by rwa [hMemLen] at hCanR) hRead]
                have hCfS : s.rflags.cf = rb.rflags.cf := by rw [← hRb]; rfl
                have hDfS : s.rflags.df = rb.rflags.df := by rw [← hRb]; rfl
                have hWrt : X86.writeOpSize s.mem sz eff (resW.zeroExtend 64) =
                    some (s.mem.writeBytes eff
                      (Val.encodeLE (opSizeMemW sz)
                        (evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs)
                          (.int (opSizeW sz) oneW)))) := by
                  rw [hRmwRes]
                  have hCW : s.mem.canWrite eff sz.bytes = true := by
                    rw [Val.encodeLE_length, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW
                    exact hCanW
                  exact cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff resW hCW
                rw [hEvalEq s, hOpEq]
                cases isInc
                · simp only [X86.evalUnary, hRa, hDfS, hCfS, Bool.false_eq_true, ↓reduceIte]
                  rw [show (X86.computeSub sz (aW.zeroExtend 64) 1#64 false rb.rflags.df).1 = resW.zeroExtend 64 from hPair.1]
                  simp [X86.writeRmOperand, hEff, hWrt, X86.EvalResult.pure, hRun, hRipS, ← hRb,
                    X86Regs.ofState, X86.CpuState.setMem, X86.CpuState.setRip,
                    X86.CpuState.setRFlags, X86Regs.setRFlags, flags, pair]
                · simp only [X86.evalUnary, hRa, hDfS, hCfS, ↓reduceIte]
                  rw [show (X86.computeAdd sz (aW.zeroExtend 64) 1#64 false rb.rflags.df).1 = resW.zeroExtend 64 from hPair.1]
                  simp [X86.writeRmOperand, hEff, hWrt, X86.EvalResult.pure, hRun, hRipS, ← hRb,
                    X86Regs.ofState, X86.CpuState.setMem, X86.CpuState.setRip,
                    X86.CpuState.setRFlags, X86Regs.setRFlags, flags, pair]
              · have hRbEq : rbF = rb.setRFlags flags := X86Regs.agreeExcept_zero_iff.mp hAg
                subst hRbEq
                refine ⟨(xsC ++ pfx2) ++ env, ?_, ?_⟩
                · rw [show Val.decodeLE (opSizeMemW sz) memBs :: (pfx1 ++ env) = pfx2 ++ env by simp [pfx2],
                    show cOps = cOps ++ [] by simp, hWpC, cert_wpOps_nil]
                  simpa [List.append_assoc] using X86.Entails.rfl
                · refine cert_envAgrees_killAll_setMany (ks := [.flag .af]) (n := nA + 2 + nC) hag
                    (by simp [hXsCLen, hPfx2Len]; omega) ?_ ?_
                  · intro l v hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
                    simp only [envGet, List.getD_eq_getElem?_getD] at hPfC hZfC hSfC hOfC
                    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      (cases isInc <;>
                        simp [List.append_assoc, hPfC, hZfC, hSfC, hOfC, x86LocEnv, X86Regs.setRFlags,
                          flags, hPair.2.1, hPair.2.2.1, hPair.2.2.2.1, hPair.2.2.2.2.1, aOp, resW])
                  · intro l hNotU hNotK
                    cases l with
                    | gpr _ | xmm _ | ymmHi _ => rfl
                    | flag f => cases f with
                      | cf => simp [x86LocEnv, flags]
                      | df => simp [x86LocEnv, flags, hPair.2.2.2.2.2]
                      | af => simp at hNotK
                      | pf | zf | sf | of => simp at hNotU
  cases op with
  | not | neg => cases sz <;> simp [stepUnaryInsn?] at hStep
  | inc => exact hCore true rfl hStep
  | dec => exact hCore false rfl hStep
private theorem stepUnaryInsn?_sound_reg (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : X86.UnaryOp} {sz : OpSize} {dst : X86.RmOperand}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary op sz dst, bs.length))
    (hNotMem : ∀ addr, dst ≠ .mem addr)
    (hStep : stepUnaryInsn? m rspAllocaOff? op sz dst = some (expOps, nPush, mNext)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  -- Fast-path existing Q64 `not`/`neg`/`inc` rules, generic path for everything else
  have hGeneric : ∀ (hG :
      (match rmRegOfSize? sz dst with
       | none => none
       | some d =>
           if !regNotRsp d then none
           else match m.lookup (.gpr d) with
           | none => none
           | some vD =>
               let w := opSizeW sz
               let (tOps, nT, va) := truncGprSizeOps sz vD
               match op with
               | .not =>
                   let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1) 0
                   let nTot := nT + 1 + nW
                   some (tOps ++ [.pure (.un .not w) [va]] ++ wOps, nTot, (m.shift nTot).set (.gpr d) vRes64)
               | .neg =>
                   match aluCoreOps .sub w 0 (va + 1) none with
                   | none => none
                   | some (cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf) =>
                       let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1 + nC) vRes
                       let nTot := nT + 1 + nC + nW
                       let mNext := symAluFlags m d nTot vRes64 (vCf + nW) (vPf + nW) (vZf + nW) (vSf + nW) (vOf + nW)
                       some (tOps ++ [constSizeOp sz 0#64] ++ cOps ++ wOps, nTot, mNext)
               | .inc | .dec =>
                   let aOp : X86.AluOp := if op == .inc then .add else .sub
                   match aluCoreOps aOp w (va + 1) 0 none with
                   | none => none
                   | some (cOps, nC, vRes, _, vPf, vZf, vSf, vOf) =>
                       let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1 + nC) vRes
                       let nTot := nT + 1 + nC + nW
                       let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                         [(.gpr d, vRes64), (.flag .pf, vPf + nW), (.flag .zf, vZf + nW),
                          (.flag .sf, vSf + nW), (.flag .of, vOf + nW)]
                       some (tOps ++ [constSizeOp sz 1#64] ++ cOps ++ wOps, nTot, mNext)) = some (expOps, nPush, mNext)),
      X86L1StepSim ctx (X86.codeAt pc bs) pc
        (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
    intro hG
    cases hRm : rmRegOfSize? sz dst with
    | none => simp [hRm] at hG
    | some d =>
        rw [hRm] at hG; dsimp only at hG
        split at hG
        · cases hG
        · cases hLkD : m.lookup (.gpr d) with
          | none => simp [hLkD] at hG
          | some vD =>
              rw [hLkD] at hG; dsimp only at hG
              generalize hTr : truncGprSizeOps sz vD = trP
              rcases trP with ⟨tOps, nT, va⟩
              rw [hTr] at hG; dsimp only at hG
              cases op with
              | not =>
                  generalize hWr : writeGprSizeOps sz (vD + nT + 1) 0 = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                  rw [hWr] at hG; simp only [Option.some.injEq, Prod.mk.injEq] at hG; rcases hG with ⟨rfl, _, rfl⟩
                  refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_
                  have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d) (rest := [.pure (.un .not (opSizeW sz)) [va]] ++ wOps) (k := k) (cert_lookup_gpr hag hLkD)
                  rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsT, hXsTLen, hWpT, hGetA⟩
                  let aW := (rb.readReg64 d).truncate (opSizeW sz).bits; let resW := ~~~aW
                  have hOld : envGet (.int (opSizeW sz) resW :: (xsT ++ env)) (vD + nT + 1) = .int .w64 (rb.readReg64 d) := by
                    rw [show .int (opSizeW sz) resW :: (xsT ++ env) = (.int (opSizeW sz) resW :: xsT) ++ env by rfl,
                        show vD + nT + 1 = vD + (.int (opSizeW sz) resW :: xsT).length by simp [hXsTLen, Nat.add_assoc], envGet_append_right]
                    exact hag (.gpr d) vD hLkD
                  have hW := cert_wpOps_writeGprSizeOps ctx sz (vD + nT + 1) 0 (rb.readReg64 d) resW (rest := []) (k := k) hOld rfl
                  rw [hWr] at hW; dsimp only at hW; rcases hW with ⟨xsW, hXsWLen, hWpW, hGet64⟩
                  let res64 := certRes64 (rb.readReg64 d) sz resW
                  have hNotEq : (~~~aW.zeroExtend 64) &&& X86.opSizeMask sz = resW.zeroExtend 64 := by
                    apply BitVec.eq_of_getLsbD_eq; intro i hi
                    simp only [resW, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.zeroExtend, BitVec.getLsbD_setWidth, cert_opSizeMask_getLsbD sz i hi, hi, decide_true, Bool.true_and]
                    by_cases hlt : i < (opSizeW sz).bits
                    · simp [hlt]
                    · simp [hlt, cert_getLsbD_ge _ _ (Nat.le_of_not_lt hlt)]
                  refine ⟨rb.writeReg64 d res64, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => ?_, fun rbF hAg => ?_⟩
                  · have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1; have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 resW
                    rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWrm
                    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalUnary, hRa, hNotEq, hWrm, X86.EvalResult.pure, hRipS, aW])
                    subst hRb; simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, res64, hRun]
                  · rw [X86Regs.agreeExcept_zero_iff.mp hAg]
                    refine ⟨(xsW ++ (.int (opSizeW sz) resW :: xsT)) ++ env, ?_, ?_⟩
                    · rw [List.append_assoc, hWpT]
                      simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, hGetA, evalCorePureOp, evalUnOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
                      rw [show wOps = wOps ++ [] by simp, hWpW, cert_wpOps_nil]; simpa [List.append_assoc, resW] using X86.Entails.rfl
                    · refine cert_envAgrees_killAll_setMany (xs := xsW ++ (.int (opSizeW sz) resW :: xsT)) (updates := [(.gpr d, vRes64)]) (ks := []) (n := nT + 1 + nW) hag (by simp [hXsWLen, hXsTLen]; omega)
                        (fun l v hm => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; simpa [List.append_assoc, x86LocEnv, res64] using hGet64)
                        (fun l hNotU _ => by cases l with | gpr r => simp [x86LocEnv, cert_readReg64_writeReg64_ne (r := r) (d := d) (fun h => by subst h; simp at hNotU)] | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl)
              | neg =>
                  cases hC : aluCoreOps .sub (opSizeW sz) 0 (va + 1) none with
                  | none => simp [hC] at hG
                  | some tC =>
                      rcases tC with ⟨cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hG; dsimp only at hG
                      generalize hWr : writeGprSizeOps sz (vD + nT + 1 + nC) vRes = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                      rw [hWr] at hG; simp only [Option.some.injEq, Prod.mk.injEq] at hG; rcases hG with ⟨rfl, _, rfl⟩
                      refine cert_l1_pure_undef ctx hext hpos hle15 hdec fun rb env k hag => ?_
                      have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d) (rest := [constSizeOp sz 0#64] ++ cOps ++ wOps) (k := k) (cert_lookup_gpr hag hLkD)
                      rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsT, hXsTLen, hWpT, hGetA0⟩
                      let aW := (rb.readReg64 d).truncate (opSizeW sz).bits; let zW := BitVec.ofNat (opSizeW sz).bits 0
                      have hZTr : (0#64 : BitVec 64).truncate (opSizeW sz).bits = zW := by cases sz <;> rfl
                      obtain ⟨xsC, hXsCLen, hWpC, hResC, hCfC, hPfC, hZfC, hSfC, hOfC⟩ :=
                        cert_wpOps_aluCoreOps ctx (op := .sub) (sz := sz) (a := zW) (b := aW) (cin := false) (env := .int (opSizeW sz) zW :: (xsT ++ env)) (rest := wOps) (k := k) hC rfl (by rw [cert_envGet_cons_succ]; exact hGetA0) (by intro _ h; cases h)
                      have hOld : envGet (xsC ++ (.int (opSizeW sz) zW :: (xsT ++ env))) (vD + nT + 1 + nC) = .int .w64 (rb.readReg64 d) := by
                        rw [show xsC ++ (.int (opSizeW sz) zW :: (xsT ++ env)) = (xsC ++ (.int (opSizeW sz) zW :: xsT)) ++ env by simp [List.append_assoc],
                            show vD + nT + 1 + nC = vD + (xsC ++ (.int (opSizeW sz) zW :: xsT)).length by simp [hXsCLen, hXsTLen]; ac_rfl, envGet_append_right]
                        exact hag (.gpr d) vD hLkD
                      have hW := cert_wpOps_writeGprSizeOps ctx sz (vD + nT + 1 + nC) vRes (rb.readReg64 d) (zW - aW) (rest := []) (k := k) hOld hResC
                      rw [hWr] at hW; dsimp only at hW; rcases hW with ⟨xsW, hXsWLen, hWpW, hGet64⟩
                      rcases cert_computeSub_all sz zW aW false rb.rflags.df with ⟨hmR, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf⟩
                      rcases cert_evalSbb_false (opSizeW sz) zW aW with ⟨ea, ec, eo⟩
                      have hZ0 : zW.zeroExtend 64 = 0#64 := by cases sz <;> rfl
                      simp only [ea, ec, eo, hZ0] at hmR hmCf hmPf hmZf hmSf hmOf hmDf
                      let res64 := certRes64 (rb.readReg64 d) sz (zW - aW); let flags := (X86.computeSub sz 0#64 (aW.zeroExtend 64) false rb.rflags.df).2
                      refine ⟨(rb.writeReg64 d res64).setRFlags flags, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => ?_, fun rbF hAg => ⟨(xsW ++ xsC ++ (.int (opSizeW sz) zW :: xsT)) ++ env, ?_, ?_⟩⟩
                      · have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1; have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 (zW - aW)
                        rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWrm
                        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalUnary, hRa, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl])
                        rw [show (rb.readReg64 d).truncate (opSizeW sz).bits = aW from rfl, hmR, hWrm]; simp only [X86.EvalResult.pure, hRipS]
                        subst hRb; simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, res64, flags, hRun]
                      · rw [show tOps ++ [constSizeOp sz 0#64] ++ cOps ++ wOps = tOps ++ ([constSizeOp sz 0#64] ++ cOps ++ wOps) by simp [List.append_assoc],
                            hWpT, show [constSizeOp sz 0#64] ++ cOps ++ wOps = constSizeOp sz 0#64 :: (cOps ++ wOps) by simp [],
                            cert_wpOps_constSizeOp, hZTr, hWpC, show wOps = wOps ++ [] by simp, hWpW, cert_wpOps_nil]
                        simpa [List.append_assoc] using X86.Entails.rfl
                      · have hSh : ∀ v, envGet ((xsW ++ xsC ++ (.int (opSizeW sz) zW :: xsT)) ++ env) (v + nW) = envGet (xsC ++ (.int (opSizeW sz) zW :: (xsT ++ env))) v := fun v => by
                          rw [show (xsW ++ xsC ++ (.int (opSizeW sz) zW :: xsT)) ++ env = xsW ++ (xsC ++ (.int (opSizeW sz) zW :: (xsT ++ env))) by simp [List.append_assoc], ← hXsWLen, envGet_append_shift]
                        unfold symAluFlags
                        exact cert_envAgrees_killAf_reg_flags hag (by simp [hXsWLen, hXsCLen, hXsTLen]; omega) hAg ⟨rfl, rfl, rfl, rfl, rfl⟩
                          (by simpa [List.append_assoc] using hGet64) (by rw [hSh]; exact hCfC) (by rw [hSh]; exact hPfC)
                          (by rw [hSh]; exact hZfC) (by rw [hSh]; exact hSfC) (by rw [hSh]; exact hOfC) hmCf hmPf hmZf hmSf hmOf hmDf
              | inc | dec =>
                  have hIncDec : ∀ (isInc : Bool),
                      let aOp : X86.AluOp := if isInc then .add else .sub
                      (match aluCoreOps aOp (opSizeW sz) (va + 1) 0 none with
                       | none => none
                       | some (cOps, nC, vRes, _, vPf, vZf, vSf, vOf) =>
                           let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1 + nC) vRes
                           let nTot := nT + 1 + nC + nW
                           some (tOps ++ [constSizeOp sz 1#64] ++ cOps ++ wOps, nTot,
                             ((m.shift nTot).kill (.flag .af)).setMany [(.gpr d, vRes64), (.flag .pf, vPf + nW), (.flag .zf, vZf + nW), (.flag .sf, vSf + nW), (.flag .of, vOf + nW)])) = some (expOps, nPush, mNext) →
                      X86.decode bs = some (.unary (if isInc then .inc else .dec) sz dst, bs.length) →
                      X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
                    intro isInc aOp hG' hdec'
                    cases hC : aluCoreOps aOp (opSizeW sz) (va + 1) 0 none with
                    | none => simp [hC] at hG'
                    | some tC =>
                        rcases tC with ⟨cOps, nC, vRes, _, vPf, vZf, vSf, vOf⟩; rw [hC] at hG'; dsimp only at hG'
                        generalize hWr : writeGprSizeOps sz (vD + nT + 1 + nC) vRes = wrP; rcases wrP with ⟨wOps, nW, vRes64⟩
                        rw [hWr] at hG'; simp only [Option.some.injEq, Prod.mk.injEq] at hG'; rcases hG' with ⟨rfl, _, rfl⟩
                        refine cert_l1_pure_undef ctx hext hpos hle15 hdec' fun rb env k hag => ?_
                        have hT := cert_wpOps_truncGprSizeOps ctx sz vD (rb.readReg64 d) (rest := [constSizeOp sz 1#64] ++ cOps ++ wOps) (k := k) (cert_lookup_gpr hag hLkD)
                        rw [hTr] at hT; dsimp only at hT; rcases hT with ⟨xsT, hXsTLen, hWpT, hGetA0⟩
                        let aW := (rb.readReg64 d).truncate (opSizeW sz).bits; let oneW := BitVec.ofNat (opSizeW sz).bits 1
                        have hOneTr : (1#64 : BitVec 64).truncate (opSizeW sz).bits = oneW := by cases sz <;> rfl
                        have hOneZ : oneW.zeroExtend 64 = 1#64 := by cases sz <;> rfl
                        obtain ⟨xsC, hXsCLen, hWpC, hResC, _, hPfC, hZfC, hSfC, hOfC⟩ :=
                          cert_wpOps_aluCoreOps ctx (op := aOp) (sz := sz) (a := aW) (b := oneW) (cin := false) (env := .int (opSizeW sz) oneW :: (xsT ++ env)) (rest := wOps) (k := k) hC (by rw [cert_envGet_cons_succ]; exact hGetA0) rfl (by intro _ h; cases h)
                        let resW := if isInc then aW + oneW else aW - oneW
                        have hOld : envGet (xsC ++ (.int (opSizeW sz) oneW :: (xsT ++ env))) (vD + nT + 1 + nC) = .int .w64 (rb.readReg64 d) := by
                          rw [show xsC ++ (.int (opSizeW sz) oneW :: (xsT ++ env)) = (xsC ++ (.int (opSizeW sz) oneW :: xsT)) ++ env by simp [List.append_assoc],
                              show vD + nT + 1 + nC = vD + (xsC ++ (.int (opSizeW sz) oneW :: xsT)).length by simp [hXsCLen, hXsTLen]; ac_rfl, envGet_append_right]
                          exact hag (.gpr d) vD hLkD
                        have hW := cert_wpOps_writeGprSizeOps ctx sz (vD + nT + 1 + nC) vRes (rb.readReg64 d) resW (rest := []) (k := k) hOld (by cases isInc <;> simpa [aOp, resW] using hResC)
                        rw [hWr] at hW; dsimp only at hW; rcases hW with ⟨xsW, hXsWLen, hWpW, hGet64⟩
                        let pair := if isInc then X86.computeAdd sz (aW.zeroExtend 64) 1#64 false rb.rflags.df else X86.computeSub sz (aW.zeroExtend 64) 1#64 false rb.rflags.df
                        have hPair : pair.1 = resW.zeroExtend 64 ∧ pair.2.pf = (bvPopcnt (resW.truncate 8) % 2 == 0) ∧ pair.2.zf = (resW == BitVec.ofNat (opSizeW sz).bits 0) ∧
                            pair.2.sf = evalCmpPred .slt (opSizeW sz) resW (BitVec.ofNat (opSizeW sz).bits 0) ∧ pair.2.of = evalOvfPred (if isInc then .addS else .subS) (opSizeW sz) aW oneW ∧ pair.2.df = rb.rflags.df := by
                          cases isInc
                          · rcases cert_computeSub_all sz aW oneW false rb.rflags.df with ⟨h1, _, h3, h4, h5, h6, h7⟩; rcases cert_evalSbb_false (opSizeW sz) aW oneW with ⟨ea, _, eo⟩; simp only [hOneZ, ea, eo] at h1 h3 h4 h5 h6 h7; exact ⟨h1, h3, h4, h5, h6, h7⟩
                          · rcases cert_computeAdd_all sz aW oneW false rb.rflags.df with ⟨h1, _, h3, h4, h5, h6, h7⟩; rcases cert_evalAdc_false (opSizeW sz) aW oneW with ⟨ea, _, eo⟩; simp only [hOneZ, ea, eo] at h1 h3 h4 h5 h6 h7; exact ⟨h1, h3, h4, h5, h6, h7⟩
                        let res64 := certRes64 (rb.readReg64 d) sz resW; let pf0 := pair.2; let flags : X86.RFlags := { pf0 with cf := rb.rflags.cf }
                        refine ⟨(rb.writeReg64 d res64).setRFlags flags, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb => ?_, fun rbF hAg => ?_⟩
                        · have hRa := (cert_rmRegOfSize_spec s (n := bs.length) hRm).1; have hWrm := (cert_rmRegOfSize_spec s (n := bs.length) hRm).2 resW
                          rw [show s.readReg64 d = rb.readReg64 d by rw [← hRb]; rfl] at hRa hWrm
                          cases isInc <;> (
                            have hP1 := hPair.1; have hWrm' := hWrm
                            simp only [pair, resW, Bool.false_eq_true, ↓reduceIte] at hP1 hWrm'
                            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalUnary, hRa, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, show s.rflags.cf = rb.rflags.cf by rw [← hRb]; rfl, Bool.false_eq_true, ↓reduceIte])
                            rw [show (rb.readReg64 d).truncate (opSizeW sz).bits = aW from rfl, hP1, hWrm']
                            simp only [X86.EvalResult.pure, hRipS]; subst hRb
                            simp [X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeReg64, X86.CpuState.setRFlags, X86Regs.writeReg64, X86Regs.setRFlags, res64, resW, flags, pf0, pair, hRun])
                        · rw [X86Regs.agreeExcept_zero_iff.mp hAg]
                          have hSh : ∀ v, envGet ((xsW ++ xsC ++ (.int (opSizeW sz) oneW :: xsT)) ++ env) (v + nW) = envGet (xsC ++ (.int (opSizeW sz) oneW :: (xsT ++ env))) v := fun v => by
                            rw [show (xsW ++ xsC ++ (.int (opSizeW sz) oneW :: xsT)) ++ env = xsW ++ (xsC ++ (.int (opSizeW sz) oneW :: (xsT ++ env))) by simp [List.append_assoc], ← hXsWLen, envGet_append_shift]
                          refine ⟨(xsW ++ xsC ++ (.int (opSizeW sz) oneW :: xsT)) ++ env, by
                            rw [show tOps ++ [constSizeOp sz 1#64] ++ cOps ++ wOps = tOps ++ ([constSizeOp sz 1#64] ++ cOps ++ wOps) by simp [List.append_assoc],
                                hWpT, show [constSizeOp sz 1#64] ++ cOps ++ wOps = constSizeOp sz 1#64 :: (cOps ++ wOps) by simp [],
                                cert_wpOps_constSizeOp, hOneTr, hWpC, show wOps = wOps ++ [] by simp, hWpW, cert_wpOps_nil]
                            simpa [List.append_assoc] using X86.Entails.rfl,
                            cert_envAgrees_killAll_setMany (ks := [.flag .af]) (n := nT + 1 + nC + nW) hag (by simp [hXsWLen, hXsCLen, hXsTLen]; omega)
                              (fun l v hm => by
                                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
                                rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                · simpa [List.append_assoc, x86LocEnv, res64] using hGet64
                                · rw [hSh, hPfC]; cases isInc <;> simp [x86LocEnv, flags, pf0, hPair.2.1, aOp, resW]
                                · rw [hSh, hZfC]; cases isInc <;> simp [x86LocEnv, flags, pf0, hPair.2.2.1, aOp, resW]
                                · rw [hSh, hSfC]; cases isInc <;> simp [x86LocEnv, flags, pf0, hPair.2.2.2.1, aOp, resW]
                                · rw [hSh, hOfC]; cases isInc <;> simp [x86LocEnv, flags, pf0, hPair.2.2.2.2.1, aOp])
                              (fun l hNotU hNotK => by cases l with
                                | gpr r => simp [x86LocEnv, cert_readReg64_writeReg64_ne (r := r) (d := d) (fun h => by subst h; simp at hNotU)]
                                | xmm _ | ymmHi _ => rfl
                                | flag f => cases f with | cf => simp [x86LocEnv, flags] | df => simp [x86LocEnv, flags, pf0, hPair.2.2.2.2.2] | af => simp at hNotK | _ => simp at hNotU)⟩
                  first | exact hIncDec true hG hdec | exact hIncDec false hG hdec
  unfold stepUnaryInsn? at hStep
  cases op <;> cases sz <;> cases dst
  all_goals
    dsimp only at hStep
    first
    | exact absurd rfl (hNotMem _)
    | exact hGeneric hStep
    | (cases hStep)
    | (split_step
       split_step; rename_i vD hD; unpack_step
       first
       | (rw [SymLocs.toMap_set, SymLocs.toMap_shift]
          exact l1_rule_not_reg64 ctx hext hpos hle15 hdec hD)
       | (rw [symAluFlags_toMap]
          exact l1_rule_neg_reg64 ctx hext hpos hle15 hdec hD)
       | (rw [SymLocs.toMap_setMany, SymLocs.toMap_kill, SymLocs.toMap_shift]
          exact (l1_rule_inc_reg64 ctx hext hpos hle15 hdec hD).2))

/-- Soundness of `stepUnaryInsn?` (`not`/`neg`/`inc`/`dec`, reg & mem). -/
public theorem stepUnaryInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : X86.UnaryOp} {sz : OpSize} {dst : X86.RmOperand}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary op sz dst, bs.length))
    (hStep : stepUnaryInsn? m rspAllocaOff? op sz dst = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  cases dst with
  | mem addr => exact stepUnaryMemIncDec_sound ctx hext hpos hle15 hdec (fun _ => rfl) hStep
  | reg _ | reg8 _ =>
      exact cert_stepSim_to_guard
        (stepUnaryInsn?_sound_reg ctx hext hpos hle15 hdec (fun _ h => by cases h) hStep)


end ProofLib.X86.Lowering
