/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs

import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepCommon
import VerifiedLibraries.RustStdX86.Proofs.LangStartBase

/-!
# Stages 1 & 2 (`0x00..0x1f1`): Thread ID Setup & `poll` Loop for `lang_start_internal`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-- Stage 1 tail (`[0x6c .. 0x86)`): spill arguments into stack frame and store `MAIN_0`. -/
private theorem ls_stage1_tail {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {rbp mainData mainVtable argc argv tidFin mainTid0 : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hRdx : rb.readReg64 .rdx = tidFin)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRbx : rb.readReg64 .rbx = mainVtable)
    (hR12 : rb.readReg64 .r12 = argc)
    (hR13 : rb.readReg64 .r13 = 0#64)
    (hR14 : rb.readReg64 .r14 = mainData)
    (hR15 : rb.readReg64 .r15 = argv)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr langStartInternalAtom.id
    X86.Reaches runCfg (base + 0x6c#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full mainTid0 ∗
       X86.ptsToUninit (rbp - 0x48#64) 8 ∗
       X86.ptsToUninit (rbp - 0x40#64) 8 ∗
       X86.ptsToUninit (rbp - 0x38#64) 8 ∗
       X86.ptsToUninit (rbp - 0x30#64) 4)
      (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗
        ∃ₛ rb2 : X86Regs,
          ⌜rb2.readReg64 .rsp = rb.readReg64 .rsp ∧
           rb2.readReg64 .rbp = rbp ∧
           rb2.readReg64 .r13 = argv ∧
           rb2.rflags.df = false⌝ ∗
          X86.regsOwn rb2 ∗
          X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
          X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
          X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
          X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
          X86.ptsToU32 (rbp - 0x30#64) .full 0#32) := by
  intro base
  -- 0x6c (4B): mov DWORD [rbp - 0x30], r13d
  have h6c := step_mov_mem32_reg32_uninit (cfg := runCfg) (pc := base + 0x6c#64)
    (disp := (-0x30 : BitVec 64)) (bs := [0x44#8, 0x89#8, 0x6d#8, 0xd0#8])
    (base := .rbp) (src := .r13) (rb := rb) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp, hR13, (show rbp + (-0x30 : BitVec 64) = rbp - 0x30#64 from bv64_add_neg_eq_sub rbp 0x30#64),
    show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl] at h6c
  refine ls_bind (step_with_code (ls_noReloc hreal 0x6c 4 _ (by decide) (by decide +kernel)) h6c)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x6c#64 4 0x70#64]
  -- 0x70 (4B): mov QWORD [rbp - 0x38], r12
  have h70 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x70#64)
    (disp := (-0x38 : BitVec 64)) (bs := [0x4c#8, 0x89#8, 0x65#8, 0xc8#8])
    (base := .rbp) (src := .r12) (rb := rb) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp, hR12, (show rbp + (-0x38 : BitVec 64) = rbp - 0x38#64 from bv64_add_neg_eq_sub rbp 0x38#64)] at h70
  refine ls_bind (step_with_code (ls_noReloc hreal 0x70 4 _ (by decide) (by decide +kernel)) h70)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x70#64 4 0x74#64]
  -- 0x74 (3B): mov r13, r15
  have h74 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x74#64)
    (bs := [0x4d#8, 0x89#8, 0xfd#8]) (dst := .r13) (src := .r15) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x74 3 _ (by decide) (by decide +kernel)) h74)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x74#64 3 0x77#64]
  let rb77 := rb.writeReg64 .r13 (rb.readReg64 .r15)
  -- 0x77 (4B): mov QWORD [rbp - 0x40], r14
  have h77 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x77#64)
    (disp := (-0x40 : BitVec 64)) (bs := [0x4c#8, 0x89#8, 0x75#8, 0xc0#8])
    (base := .rbp) (src := .r14) (rb := rb77) (hNoExt _) (by decide) (by decide) (by decide)
  have hRbp77 : rb77.readReg64 .rbp = rbp := by simp [rb77, readReg64_writeReg64_of_ne, hRbp]
  have hR14_77 : rb77.readReg64 .r14 = mainData := by simp [rb77, readReg64_writeReg64_of_ne, hR14]
  rw [hRbp77, hR14_77, (show rbp + (-0x40 : BitVec 64) = rbp - 0x40#64 from bv64_add_neg_eq_sub rbp 0x40#64)] at h77
  refine ls_bind (step_with_code (ls_noReloc hreal 0x77 4 _ (by decide) (by decide +kernel)) h77)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x77#64 4 0x7b#64]
  -- 0x7b (4B): mov QWORD [rbp - 0x48], rbx
  have h7b := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x7b#64)
    (disp := (-0x48 : BitVec 64)) (bs := [0x48#8, 0x89#8, 0x5d#8, 0xb8#8])
    (base := .rbp) (src := .rbx) (rb := rb77) (hNoExt _) (by decide) (by decide) (by decide)
  have hRbx77 : rb77.readReg64 .rbx = mainVtable := by simp [rb77, readReg64_writeReg64_of_ne, hRbx]
  rw [hRbp77, hRbx77, (show rbp + (-0x48 : BitVec 64) = rbp - 0x48#64 from bv64_add_neg_eq_sub rbp 0x48#64)] at h7b
  refine ls_bind (step_with_code (ls_noReloc hreal 0x7b 4 _ (by decide) (by decide +kernel)) h7b)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x7b#64 4 0x7f#64]
  -- 0x7f (7B): mov QWORD [MAIN_0], rdx (reloc at +0x82)
  obtain ⟨b0, b1, b2, b3, hAddr82, hCode7f⟩ := ls_pc32_step_prep hreal
    { offset := 0x82, kind := .pc32, target := .atom lsMainTidAtomId 0, addend := -4 }
    0x7f 7 [0x48#8, 0x89#8, 0x15#8] [] (pl.atomAddr lsMainTidAtomId)
  have h7f := step_mov_rip_mem64_reg64_ls (cfg := runCfg) (pc := base + 0x7f#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x48#8, 0x89#8, 0x15#8, b0, b1, b2, b3]) (src := .rdx) (rb := rb77) (oldVal := mainTid0)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_rdx b0 b1 b2 b3)
  have hlen7 : ([0x48#8, 0x89#8, 0x15#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 := rfl
  have hRdx77 : rb77.readReg64 .rdx = tidFin := by simp [rb77, readReg64_writeReg64_of_ne, hRdx]
  rw [hlen7, hAddr82, hRdx77] at h7f
  refine ls_bind (step_with_code (by simpa using hCode7f) h7f) (by sep_perm) ?_
  rw [bv64_add_ofNat_const base 0x7f#64 7 0x86#64]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x86#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb77)
  refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
  refine ⟨by simp [rb77, readReg64_writeReg64_of_ne], hRbp77,
    by simp [rb77, readReg64_writeReg64_self, hR15], hDf⟩

/-- Stage 1 (`[0x33 .. 0x86)`): read/allocate main thread ID, spill arguments to frame, store `MAIN_0`. -/
theorem ls_stage1_tid {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb1 : X86Regs} {rbp mainData mainVtable argc argv : BitVec 64}
    {tlsIdSlotAddr tid0 counter0 mainTid0 : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hCounterNe : tid0 = 0#64 → counter0 ≠ 0xffffffffffffffff#64)
    (hRax : rb1.readReg64 .rax = tlsIdSlotAddr)
    (hRbp : rb1.readReg64 .rbp = rbp)
    (hRbx : rb1.readReg64 .rbx = mainVtable)
    (hR12 : rb1.readReg64 .r12 = argc)
    (hR13 : rb1.readReg64 .r13 = 0#64)
    (hR14 : rb1.readReg64 .r14 = mainData)
    (hR15 : rb1.readReg64 .r15 = argv)
    (hDf : rb1.rflags.df = false) :
    let base := pl.atomAddr langStartInternalAtom.id
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
    X86.Reaches runCfg (base + 0x33#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
       X86.ptsToU64 tlsIdSlotAddr .full tid0 ∗
       X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counter0 ∗
       X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full mainTid0 ∗
       X86.ptsToUninit (rbp - 0x48#64) 8 ∗
       X86.ptsToUninit (rbp - 0x40#64) 8 ∗
       X86.ptsToUninit (rbp - 0x38#64) 8 ∗
       X86.ptsToUninit (rbp - 0x30#64) 4)
      (fun pc' => ⌜pc' = base + 0x86#64⌝ ∗
        ∃ₛ rb2 : X86Regs,
          ⌜rb2.readReg64 .rsp = rb1.readReg64 .rsp ∧
           rb2.readReg64 .rbp = rbp ∧
           rb2.readReg64 .r13 = argv ∧
           rb2.rflags.df = false⌝ ∗
          X86.regsOwn rb2 ∗
          X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
          X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counterFin ∗
          X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
          X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
          X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
          X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
          X86.ptsToU32 (rbp - 0x30#64) .full 0#32) := by
  intro base tidFin counterFin
  -- 0x33 (3B): mov rdx, QWORD [rax]
  have h33 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x33#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb1) (q := .full) (v := tid0)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRax, BitVec.add_zero] at h33
  refine ls_bind (step_with_code (ls_noReloc hreal 0x33 3 _ (by decide) (by decide +kernel)) h33)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x33#64 3 0x36#64]
  let rb36 := rb1.writeReg64 .rdx tid0
  -- 0x36 (3B): test rdx, rdx
  have h36 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x36#64)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (r1 := .rdx) (r2 := .rdx) (rb := rb36)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (ls_noReloc hreal 0x36 3 _ (by decide) (by decide +kernel)) h36
    (by sep_perm) fun rb39 hAg39 => ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x36#64 3 0x39#64]
  have hZf39 : rb39.rflags.zf = (tid0 == 0#64) := by
    have hz := rflags_zf_of_agree_af hAg39
    rw [← hz]
    simp [X86Regs.setRFlags, rb36, readReg64_writeReg64_self, computeLogicFlags, opSizeMask,
      BitVec.and_self, bv64_and_mask64_ls]
  have hDf39 : rb39.rflags.df = false := by
    have hd := rflags_df_of_agree_af hAg39
    rw [← hd]
    change rb36.rflags.df = false
    exact hDf
  have hReg39 : ∀ reg : Reg64, rb39.readReg64 reg = rb36.readReg64 reg := fun reg =>
    (readReg64_of_agree0 hAg39 reg).symm
  -- 0x39 (2B): jne 0x6c
  have h39 := step_jcc_rel (cfg := runCfg) (pc := base + 0x39#64) (cc := .ne) (disp := 0x31#64)
    (bs := [0x75#8, 0x31#8]) (rb := rb39) (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x39 2 _ (by decide) (by decide +kernel)) h39)
    (by sep_perm) ?_
  by_cases hTid : tid0 = 0#64
  · -- Slow path: tid0 = 0, allocate from COUNTER via lock cmpxchg
    have hNotTaken : evalCond .ne rb39.rflags = false := by simp [evalCond, hZf39, hTid]
    rw [hNotTaken, ite_eq_right (by decide)]; dsimp only [List.length]
    rw [bv64_add_ofNat_const base 0x39#64 2 0x3b#64]
    -- 0x3b (3B): mov rcx, rax
    have h3b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x3b#64)
      (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb39)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine ls_bind (step_with_code (ls_noReloc hreal 0x3b 3 _ (by decide) (by decide +kernel)) h3b)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x3b#64 3 0x3e#64]
    let rb3e := rb39.writeReg64 .rcx (rb39.readReg64 .rax)
    -- 0x3e (7B): mov rax, QWORD [COUNTER] (reloc at +0x41)
    obtain ⟨b0, b1, b2, b3, hAddr41, hCode3e⟩ := ls_pc32_step_prep hreal
      { offset := 0x41, kind := .pc32, target := .atom lsCounterAtomId 0, addend := -4 }
      0x3e 7 [0x48#8, 0x8b#8, 0x05#8] [] (pl.atomAddr lsCounterAtomId)
    have h3e := step_mov_reg64_rip_mem64_ls (cfg := runCfg) (pc := base + 0x3e#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb3e) (dq := .full) (v := counter0)
      (hNoExt _) (by simp) (by simp) (decode_mov_rax_rip64 b0 b1 b2 b3)
    have hlen7 : ([0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7, hAddr41] at h3e
    refine ls_bind (step_with_code (by simpa using hCode3e) h3e) (by sep_perm) ?_
    rw [bv64_add_ofNat_const base 0x3e#64 7 0x45#64]
    let rb45 := rb3e.writeReg64 .rax counter0
    -- 0x45 (11B): multi-byte nop
    have h45 := step_nop_ls (cfg := runCfg) (pc := base + 0x45#64)
      (bs := [0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
      (rb := rb45) (hNoExt _) (by decide) (by decide) (by decide)
    refine ls_bind (step_with_code (ls_noReloc hreal 0x45 11 _ (by decide) (by decide +kernel)) h45)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x45#64 11 0x50#64]
    -- 0x50 (4B): cmp rax, -1
    have h50 := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x50#64)
      (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb45)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine ls_bind (step_with_code (ls_noReloc hreal 0x50 4 _ (by decide) (by decide +kernel)) h50)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x50#64 4 0x54#64]
    let rf54 := (computeSub .Q64 (rb45.readReg64 .rax) 0xffffffffffffffff#64 false rb45.rflags.df).2
    let rb54 := rb45.setRFlags rf54
    -- 0x54 (6B): je 0x444 (not taken since counter0 ≠ -1)
    have h54 := step_jcc_rel (cfg := runCfg) (pc := base + 0x54#64) (cc := .e) (disp := 0x3ea#64)
      (bs := [0x0f#8, 0x84#8, 0xea#8, 0x03#8, 0x00#8, 0x00#8]) (rb := rb54)
      (hNoExt _) (by decide) (by decide) (by decide)
    have hNotExh : evalCond .e rb54.rflags = false := by
      have hne := hCounterNe hTid
      simp only [evalCond, X86Regs.setRFlags, rb54, rf54, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, rb45, readReg64_writeReg64_self, bv64_and_mask64_ls]
      rw [Bool.eq_false_iff]; intro hsub
      have h0 : counter0 - 0xffffffffffffffff#64 = 0#64 := by simpa [bv64_and_mask64_ls] using hsub
      have heq : counter0 = 0xffffffffffffffff#64 := by bv_omega
      exact hne heq
    refine ls_bind (step_with_code (ls_noReloc hreal 0x54 6 _ (by decide) (by decide +kernel)) h54)
      (by sep_perm) ?_
    rw [hNotExh, ite_eq_right (by decide)]; dsimp only [List.length]
    rw [bv64_add_ofNat_const base 0x54#64 6 0x5a#64]
    -- 0x5a (4B): lea rdx, [rax + 1]
    have h5a := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x5a#64) (disp := 1#64)
      (bs := [0x48#8, 0x8d#8, 0x50#8, 0x01#8]) (dst := .rdx) (base := .rax) (rb := rb54)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine ls_bind (step_with_code (ls_noReloc hreal 0x5a 4 _ (by decide) (by decide +kernel)) h5a)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x5a#64 4 0x5e#64]
    let rb5e := rb54.writeReg64 .rdx (rb54.readReg64 .rax + 1#64)
    -- 0x5e (9B): lock cmpxchg [COUNTER], rdx (reloc at +0x63)
    obtain ⟨c0, c1, c2, c3, hAddr63, hCode5e⟩ := ls_pc32_step_prep hreal
      { offset := 0x63, kind := .pc32, target := .atom lsCounterAtomId 0, addend := -4 }
      0x5e 9 [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x15#8] [] (pl.atomAddr lsCounterAtomId)
    have hRax5e : rb5e.readReg64 .rax = counter0 := by
      simp [rb5e, rb54, rb45, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hRdx5e : rb5e.readReg64 .rdx = counter0 + 1#64 := by
      simp [rb5e, rb54, rb45, readReg64_setRFlags, readReg64_writeReg64_self]
    have h5e := step_lock_cmpxchg_rip64_eq (cfg := runCfg) (pc := base + 0x5e#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x15#8, c0, c1, c2, c3])
      (src := .rdx) (rb := rb5e) (oldVal := counter0)
      (hNoExt _) (by simp) (by simp) (decode_lock_cmpxchg_rip_rdx c0 c1 c2 c3) hRax5e
    have hlen9 : ([0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x15#8, c0, c1, c2, c3] : List (BitVec 8)).length = 9 := rfl
    rw [hlen9, hAddr63, hRdx5e] at h5e
    refine ls_bind (step_with_code (by simpa using hCode5e) h5e) (by sep_perm) ?_
    rw [bv64_add_ofNat_const base 0x5e#64 9 0x67#64]
    let rf67 := (computeSub .Q64 counter0 counter0 false rb5e.rflags.df).2
    let rb67 := rb5e.setRFlags rf67
    -- 0x67 (2B): jne 0x50 (not taken since zf = true)
    have h67 := step_jcc_rel (cfg := runCfg) (pc := base + 0x67#64) (cc := .ne) (disp := (-0x19 : BitVec 64))
      (bs := [0x75#8, 0xe7#8]) (rb := rb67) (hNoExt _) (by decide) (by decide) (by decide)
    have hZf67 : evalCond .ne rb67.rflags = false := by
      simp only [evalCond, X86Regs.setRFlags, rb67, rf67, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, bv64_and_mask64_ls, BitVec.sub_self]; rfl
    refine ls_bind (step_with_code (ls_noReloc hreal 0x67 2 _ (by decide) (by decide +kernel)) h67)
      (by sep_perm) ?_
    rw [hZf67, ite_eq_right (by decide)]; dsimp only [List.length]
    rw [bv64_add_ofNat_const base 0x67#64 2 0x69#64]
    -- 0x69 (3B): mov QWORD [rcx], rdx
    have hRcx67 : rb67.readReg64 .rcx = tlsIdSlotAddr := by
      simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, hReg39, rb36, hRax]
    have hRdx67 : rb67.readReg64 .rdx = counter0 + 1#64 := hRdx5e
    have h69 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := base + 0x69#64) (disp := 0#64)
      (bs := [0x48#8, 0x89#8, 0x11#8]) (base := .rcx) (src := .rdx) (rb := rb67) (vOld := tid0)
      (hNoExt _) (by decide) (by decide) (by decide)
    rw [hRcx67, BitVec.add_zero, hRdx67] at h69
    refine ls_bind (step_with_code (ls_noReloc hreal 0x69 3 _ (by decide) (by decide +kernel)) h69)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x69#64 3 0x6c#64]
    -- Finish via ls_stage1_tail
    have hTail := ls_stage1_tail (runCfg := runCfg) (pl := pl) (slice := slice) (rb := rb67)
      (rbp := rbp) (mainData := mainData) (mainVtable := mainVtable) (argc := argc) (argv := argv)
      (tidFin := counter0 + 1#64) (mainTid0 := mainTid0) hNoExt hreal hRdx67
      (by simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36, hRbp])
      (by simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36, hRbx])
      (by simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36, hR12])
      (by simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36, hR13])
      (by simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36, hR14])
      (by simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36, hR15])
      (by change rb5e.rflags.df = false; change rb54.rflags.df = false; change rb45.rflags.df = false; exact hDf39)
    have hRspEq : rb67.readReg64 .rsp = rb1.readReg64 .rsp := by
      simp [rb67, rb5e, rb54, rb45, rb3e, readReg64_setRFlags, readReg64_writeReg64_of_ne, hReg39, rb36]
    rw [hRspEq] at hTail
    have hFrame := X86.Reaches.frame
      (X86.ptsToU64 tlsIdSlotAddr .full (counter0 + 1#64) ∗
       X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full (counter0 + 1#64)) hTail
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hFrame
    simp only [tidFin, counterFin, hTid, ↓reduceIte]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun rb2 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb2)
    sep_perm
  · -- Fast path: tid0 ≠ 0, jump directly to 0x6c
    have hTaken : evalCond .ne rb39.rflags = true := by simp [evalCond, hZf39, hTid]
    rw [hTaken, ite_eq_left rfl]; dsimp only [List.length]
    rw [show base + 0x39#64 + BitVec.ofNat 64 2 + 0x31#64 = base + 0x6c#64 by rw [bv64_add_ofNat_const base 0x39#64 2 (0x39#64 + BitVec.ofNat 64 2) rfl, bv64_add_add_const base _ 0x31#64 0x6c#64]]
    have hTail := ls_stage1_tail (runCfg := runCfg) (pl := pl) (slice := slice) (rb := rb39)
      (rbp := rbp) (mainData := mainData) (mainVtable := mainVtable) (argc := argc) (argv := argv)
      (tidFin := tid0) (mainTid0 := mainTid0) hNoExt hreal
      (by simp [hReg39, rb36, readReg64_writeReg64_self])
      (by simp [hReg39, rb36, readReg64_writeReg64_of_ne, hRbp])
      (by simp [hReg39, rb36, readReg64_writeReg64_of_ne, hRbx])
      (by simp [hReg39, rb36, readReg64_writeReg64_of_ne, hR12])
      (by simp [hReg39, rb36, readReg64_writeReg64_of_ne, hR13])
      (by simp [hReg39, rb36, readReg64_writeReg64_of_ne, hR14])
      (by simp [hReg39, rb36, readReg64_writeReg64_of_ne, hR15]) hDf39
    have hRspEq : rb39.readReg64 .rsp = rb1.readReg64 .rsp := by
      simp [hReg39, rb36, readReg64_writeReg64_of_ne]
    rw [hRspEq] at hTail
    have hFrame := X86.Reaches.frame
      (X86.ptsToU64 tlsIdSlotAddr .full tid0 ∗
       X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counter0) hTail
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hFrame
    simp only [tidFin, counterFin, hTid, ↓reduceIte]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun rb2 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb2)
    sep_perm

/-- One iteration of the 3-step `POLLNVAL` loop at `[0x240 .. 0x257)` for `rax = off ∈ {0, 8, 16}`. -/
private theorem ls_poll_loop_iter {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {rbp off : BitVec 64} {b : BitVec 8}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRax : rb.readReg64 .rax = off)
    (hOffNe : off ≠ 0x18#64)
    (hB : (b &&& 0x20#8) = 0#8)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr langStartInternalAtom.id
    X86.Reaches runCfg (base + 0x240#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.ptsTo (rbp + off - 0xda#64) .full [b])
      (fun pc' => ⌜pc' = base + 0x240#64⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rax = off + 8#64 ∧
           rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
           rb'.readReg64 .rbp = rbp ∧
           rb'.readReg64 .r12 = rb.readReg64 .r12 ∧
           rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
           rb'.readReg64 .r15 = rb.readReg64 .r15 ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗ X86.ptsTo (rbp + off - 0xda#64) .full [b]) := by
  intro base
  -- 0x240 (4B): cmp rax, 0x18
  have h240 := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x240#64)
    (imm := 0x18#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x18#8]) (r := .rax) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x240 4 _ (by decide) (by decide +kernel)) h240)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x240#64 4 0x244#64]
  let rf244 := (computeSub .Q64 (rb.readReg64 .rax) 0x18#64 false rb.rflags.df).2
  let rb244 := rb.setRFlags rf244
  -- 0x244 (2B): je 0x1f1 (not taken)
  have h244 := step_jcc_rel (cfg := runCfg) (pc := base + 0x244#64) (cc := .e) (disp := (-0x55 : BitVec 64))
    (bs := [0x74#8, 0xab#8]) (rb := rb244) (hNoExt _) (by decide) (by decide) (by decide)
  have hNotDone : evalCond .e rb244.rflags = false := by
    simp only [evalCond, X86Regs.setRFlags, rb244, rf244, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, hRax, bv64_and_mask64_ls]
    rw [Bool.eq_false_iff]; intro hsub
    have h0 : off - 0x18#64 = 0#64 := by simpa [bv64_and_mask64_ls] using hsub
    have heq : off = 0x18#64 := by bv_omega
    exact hOffNe heq
  refine ls_bind (step_with_code (ls_noReloc hreal 0x244 2 _ (by decide) (by decide +kernel)) h244)
    (by sep_perm) ?_
  rw [hNotDone, ite_eq_right (by decide)]; dsimp only [List.length]
  rw [bv64_add_ofNat_const base 0x244#64 2 0x246#64]
  -- 0x246 (4B): lea rbx, [rax + 8]
  have h246 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x246#64) (disp := 8#64)
    (bs := [0x48#8, 0x8d#8, 0x58#8, 0x08#8]) (dst := .rbx) (base := .rax) (rb := rb244)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x246 4 _ (by decide) (by decide +kernel)) h246)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x246#64 4 0x24a#64]
  let rb24a := rb244.writeReg64 .rbx (rb244.readReg64 .rax + 8#64)
  -- 0x24a (8B): test BYTE [rbp + rax*1 - 0xda], 0x20
  have h24a := step_test_mem8_sib_imm (cfg := runCfg) (pc := base + 0x24a#64)
    (disp := (-0xda : BitVec 64)) (imm := 0x20#64)
    (bs := [0xf6#8, 0x84#8, 0x05#8, 0x26#8, 0xff#8, 0xff#8, 0xff#8, 0x20#8])
    (base := .rbp) (idx := .rax) (rb := rb24a) (dq := .full) (b := b)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hRbp24a : rb24a.readReg64 .rbp = rbp := by
    simp [rb24a, rb244, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbp]
  have hRax24a : rb24a.readReg64 .rax = off := by
    simp [rb24a, rb244, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRax]
  rw [hRbp24a, hRax24a, show rbp + off + (-0xda : BitVec 64) = rbp + off - 0xda#64 by bv_omega] at h24a
  have h24a' := X86.Reaches.mono_post (fun _ =>
    X86.sepConj_mono_right _ (X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
      (X86.sepExists_elim fun rb' => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.sepExists_intro (fun r : X86Regs => ⌜X86Regs.agreeExcept 0#16 { af := true } _ r⌝ ∗
          (X86.regsOwn r ∗ X86.ptsTo (rbp + off - 0xda#64) .full [b])) rb')))) h24a
  refine step_bind_exists_pure (ls_noReloc hreal 0x24a 8 _ (by decide) (by decide +kernel)) h24a'
    (by sep_perm) fun rb252 hAg252 => ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x24a#64 8 0x252#64]
  have hReg252 : ∀ reg : Reg64, rb252.readReg64 reg = rb24a.readReg64 reg := fun reg =>
    (readReg64_of_agree0 hAg252 reg).symm
  have hDf252 : rb252.rflags.df = false := by
    have hd := rflags_df_of_agree_af hAg252
    rw [← hd]
    simp [X86Regs.setRFlags, computeLogicFlags, rb24a, X86Regs.writeReg64, rb244, rf244, computeSub, hDf]
  have hZf252 : rb252.rflags.zf = true := by
    have hz := rflags_zf_of_agree_af hAg252
    rw [← hz]
    have hzero : ((b.zeroExtend 64 &&& (0x20#64 &&& 0xff#64)) &&& 0xff#64) = 0#64 := by
      rw [show (0x20#64 &&& 0xff#64 : BitVec 64) = 0x20#64 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_zero, BitVec.getLsbD_and]
      by_cases h8 : i < 8
      · have hb' := congrArg (fun x : BitVec 8 => x.getLsbD i) hB
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb'
        have h20 : (0x20#64 : BitVec 64).getLsbD i = (0x20#8 : BitVec 8).getLsbD i := by
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
        have hzext : (b.zeroExtend 64).getLsbD i = b.getLsbD i := by
          change (BitVec.setWidth 64 b).getLsbD i = _; simp [hi]
        rw [hzext, h20, hb', Bool.false_and]
      · have hff : (0xff#64 : BitVec 64).getLsbD i = false := by
          change Nat.testBit 255 i = false
          have hlt : 255 < 2 ^ i :=
            Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
        rw [hff, Bool.and_false]
    change (computeLogicFlags .B8 ((b.zeroExtend 64 &&& (0x20#64 &&& 0xff#64)) &&& 0xff#64) rb24a.rflags.df).1.zf = true
    rw [hzero]; rfl
  -- 0x252 (3B): mov rax, rbx
  have h252 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x252#64)
    (bs := [0x48#8, 0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx) (rb := rb252)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x252 3 _ (by decide) (by decide +kernel)) h252)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x252#64 3 0x255#64]
  let rb255 := rb252.writeReg64 .rax (rb252.readReg64 .rbx)
  -- 0x255 (2B): je 0x240 (taken since zf = true)
  have h255 := step_jcc_rel (cfg := runCfg) (pc := base + 0x255#64) (cc := .e) (disp := (-0x17 : BitVec 64))
    (bs := [0x74#8, 0xe9#8]) (rb := rb255) (hNoExt _) (by decide) (by decide) (by decide)
  have hTaken : evalCond .e rb255.rflags = true := by
    simp [evalCond, rb255, X86Regs.writeReg64, hZf252]
  refine ls_bind (step_with_code (ls_noReloc hreal 0x255 2 _ (by decide) (by decide +kernel)) h255)
    (by sep_perm) ?_
  rw [hTaken, ite_eq_left rfl]; dsimp only [List.length]
  rw [show base + 0x255#64 + BitVec.ofNat 64 2 + (-0x17 : BitVec 64) = base + 0x240#64 by rw [bv64_add_ofNat_const base 0x255#64 2 (0x255#64 + BitVec.ofNat 64 2) rfl, bv64_add_add_const base _ (-0x17 : BitVec 64) 0x240#64]]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x240#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb255)
  refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
  refine ⟨by simp [rb255, readReg64_writeReg64_self, hReg252, rb24a, rb244, readReg64_setRFlags, hRax],
    by simp [rb255, readReg64_writeReg64_of_ne, hReg252, rb24a, rb244, readReg64_setRFlags],
    by simp [rb255, readReg64_writeReg64_of_ne, hReg252, hRbp24a],
    by simp [rb255, readReg64_writeReg64_of_ne, hReg252, rb24a, rb244, readReg64_setRFlags],
    by simp [rb255, readReg64_writeReg64_of_ne, hReg252, rb24a, rb244, readReg64_setRFlags],
    by simp [rb255, readReg64_writeReg64_of_ne, hReg252, rb24a, rb244, readReg64_setRFlags], hDf252⟩

/-- Stage 2 (`[0x86 .. 0x1f1)` via `0x228..0x255`): sanitize stdio fds `0..2` via `poll`. -/
theorem ls_stage2_poll {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tls : Option (BitVec 64)}
    {rb2 : X86Regs} {rsp rbp argc argv : BitVec 64} {cap' calleeStackNeed : Nat}
    {P0 P1 : X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hRoPoll : ctx ⊢ RODataAtomLoaded langStartPollConstAtom pl)
    (hGotPoll : ctx ⊢ GotSlotFrozen pl (.sym "poll" false))
    (hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hDefPoll : pl.isUndefWeakTarget (.sym "poll" false) = false)
    (hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hPoll : ∀ (fdsAddr : BitVec 64), ∃ pollRet32 b0 b1 b2,
      FnSpecAt runCfg (pl.symAddr "poll") ctx
        (lsPollFnSpec fdsAddr pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls))
    (hRsp : rb2.readReg64 .rsp = rsp)
    (hRbp : rb2.readReg64 .rbp = rbp)
    (hR13 : rb2.readReg64 .r13 = argv)
    (hDf : rb2.rflags.df = false)
    (hAlign : X86.rspAligned16 rsp)
    (hRspGe : 8 ≤ rsp.toNat)
    (hCap : calleeStackNeed + 8 ≤ cap') :
    let base := pl.atomAddr langStartInternalAtom.id
    X86.Reaches runCfg (base + 0x86#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb2 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
       X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗ P0)
      (fun pc' => ⌜pc' = base + 0x1f1#64⌝ ∗
        ∃ₛ rb3 : X86Regs,
          ⌜rb3.readReg64 .rsp = rsp ∧
           rb3.readReg64 .rbp = rbp ∧
           rb3.readReg64 .r12 = argc ∧
           rb3.readReg64 .r13 = 0#64 ∧
           rb3.readReg64 .r15 = argv ∧
           rb3.rflags.df = false⌝ ∗
          X86.regsOwn rb3 ∗ X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
          X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗ P1) := by
  intro base
  -- Extract ROData poll constant (16-byte aligned + ptsToU128)
  have hRo128 : ctx ⊢ ⌜(pl.atomAddr langStartPollConstAtom.id).toNat % 16 = 0⌝ ∗
      X86.ptsToU128 (pl.atomAddr langStartPollConstAtom.id) .discarded lsPollConst128 :=
    X86.Entails.trans hRoPoll (ls_rodata_poll_const pl)
  refine X86.Reaches.mono_pre (P' := ⌜(pl.atomAddr langStartPollConstAtom.id).toNat % 16 = 0⌝ ∗
      (X86.codeAt base slice ∗ ctx ∗
       X86.ptsToU128 (pl.atomAddr langStartPollConstAtom.id) .discarded lsPollConst128 ∗
       tlsRes tls ∗ x86V4Arch.ditInv default ∗ X86.regsOwn rb2 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 8 ∗ X86.ptsToUninit (rbp - 0xd8#64) 16 ∗
       X86.ptsToUninit (rbp - 0xc8#64) 128 ∗
       X86.ptsToU64 (rbp - 0x38#64) .full argc ∗ X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗ P0))
    (by
      have hDup : ctx ⊢ ctx ∗ (⌜(pl.atomAddr langStartPollConstAtom.id).toNat % 16 = 0⌝ ∗
          X86.ptsToU128 (pl.atomAddr langStartPollConstAtom.id) .discarded lsPollConst128) :=
        X86.Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (X86.sepConj_mono_right _ hRo128)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDup)) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToUninit (rbp - 0xe0#64) 152 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (ls_uninit152_split_poll rbp)) ?_
      sep_perm) ?_
  refine X86.reaches_pure_elim fun hPollAlign => ?_
  -- 0x86 (11B): mov QWORD [rbp - 0xe0], 0
  have h86 := step_mov_mem64_imm_uninit (cfg := runCfg) (pc := base + 0x86#64)
    (disp := (-0xe0 : BitVec 64)) (imm := 0#64)
    (bs := [0x48#8, 0xc7#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbp) (rb := rb2) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp, (show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 from bv64_add_neg_eq_sub rbp 0xe0#64)] at h86
  refine ls_bind (step_with_code (ls_noReloc hreal 0x86 11 _ (by decide) (by decide +kernel)) h86)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x86#64 11 0x91#64]
  -- 0x91 (7B): movaps xmm0, [std_cst16_offf0] (reloc at +0x94)
  obtain ⟨p0, p1, p2, p3, hAddr94, hCode91⟩ := ls_pc32_step_prep hreal
    { offset := 0x94, kind := .pc32, target := .atom langStartPollConstAtom.id 0, addend := -4 }
    0x91 7 [0x0f#8, 0x28#8, 0x05#8] [] (pl.atomAddr langStartPollConstAtom.id)
  have hlen7p : ([0x0f#8, 0x28#8, 0x05#8, p0, p1, p2, p3] : List (BitVec 8)).length = 7 := rfl
  have h91 := step_movaps_xmm_rip128 (cfg := runCfg) (pc := base + 0x91#64)
    (disp := (X86.Obj.word32OfBytesLE [p0, p1, p2, p3] 0).signExtend 64)
    (bs := [0x0f#8, 0x28#8, 0x05#8, p0, p1, p2, p3]) (dst := .xmm0) (rb := rb2)
    (dq := .discarded) (v := lsPollConst128) (hNoExt _) (by simp) (by simp)
    (decode_movaps_xmm0_rip p0 p1 p2 p3) (by rw [hlen7p, hAddr94]; exact hPollAlign)
  rw [hlen7p, hAddr94] at h91
  refine ls_bind (step_with_code (by simpa using hCode91) h91) (by sep_perm) ?_
  rw [bv64_add_ofNat_const base 0x91#64 7 0x98#64]
  let rb98 := rb2.writeXmm .xmm0 lsPollConst128
  -- 0x98 (7B): movups [rbp - 0xd8], xmm0
  have h98 := step_movups_mem128_uninit (cfg := runCfg) (pc := base + 0x98#64)
    (disp := (-0xd8 : BitVec 64)) (bs := [0x0f#8, 0x11#8, 0x85#8, 0x28#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb98) (hNoExt _) (by decide) (by decide) (by decide)
  have hRbp98 : rb98.readReg64 .rbp = rbp := by simp [rb98, readReg64_writeXmm, hRbp]
  have hXmm98 : rb98.readXmm .xmm0 = lsPollConst128 := readXmm_writeXmm_self rb2 .xmm0 lsPollConst128
  rw [hRbp98, hXmm98, (show rbp + (-0xd8 : BitVec 64) = rbp - 0xd8#64 from bv64_add_neg_eq_sub rbp 0xd8#64)] at h98
  refine ls_bind (step_with_code (ls_noReloc hreal 0x98 7 _ (by decide) (by decide +kernel)) h98)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x98#64 7 0x9f#64]
  -- 0x9f (7B): lea r14, [rbp - 0xe0]
  have h9f := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x9f#64) (disp := (-0xe0 : BitVec 64))
    (bs := [0x4c#8, 0x8d#8, 0xb5#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .r14) (base := .rbp) (rb := rb98) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp98, (show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 from bv64_add_neg_eq_sub rbp 0xe0#64)] at h9f
  refine ls_bind (step_with_code (ls_noReloc hreal 0x9f 7 _ (by decide) (by decide +kernel)) h9f)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x9f#64 7 0xa6#64]
  let rba6 := rb98.writeReg64 .r14 (rbp - 0xe0#64)
  -- 0xa6 (7B): mov r15, [GOT(poll)] (reloc at +0xa9)
  have ha6 := step_got_mov_ls (cfg := runCfg) (pl := pl) (slice := slice)
    (r := { offset := 0xa9, kind := .gotpcrel, target := .sym "poll" false, addend := -4 })
    (rex := 0x4c#8) (modrm := 0x3d#8) (dst := .r15) (rb := rba6)
    hNoExt hreal (by decide) rfl (notTlsPaired_of_bool (by decide)) (gotClear_of_bool (by decide)) rfl hDefPoll
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
  dsimp only [LinkPlacement.targetBase] at ha6
  have hPreA6 : (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rba6) ⊢
      (X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "poll" false) ∗ X86.regsOwn rba6) ∗
      (X86.codeAt base slice ∗ ctx) := by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ (ctx ∗ ctx) ∗ X86.regsOwn rba6)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (X86.sepConj_mono_left _ hGotPoll))) ?_
    sep_perm
  have ha6' := X86.Reaches.mono_pre hPreA6 (X86.Reaches.frame (X86.codeAt base slice ∗ ctx) ha6)
  refine ls_bind (X86.Reaches.mono_post (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ha6')
    (by sep_perm) ?_
  rw [bv64_add_add_const base (BitVec.ofNat 64 (0xa9 - 3)) 7#64 0xad#64]
  let rbad := rba6.writeReg64 .r15 (pl.symAddr "poll")
  -- 0xad (7B): mov r12, [GOT(__errno_location)] (reloc at +0xb0)
  have had := step_got_mov_ls (cfg := runCfg) (pl := pl) (slice := slice)
    (r := { offset := 0xb0, kind := .gotpcrel, target := .sym "__errno_location" false, addend := -4 })
    (rex := 0x4c#8) (modrm := 0x25#8) (dst := .r12) (rb := rbad)
    hNoExt hreal (by decide) rfl (notTlsPaired_of_bool (by decide)) (gotClear_of_bool (by decide)) rfl hDefErrno
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
  dsimp only [LinkPlacement.targetBase] at had
  have hPreAd : (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rbad) ⊢
      (X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__errno_location" false) ∗ X86.regsOwn rbad) ∗
      (X86.codeAt base slice ∗ ctx) := by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ (ctx ∗ ctx) ∗ X86.regsOwn rbad)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
      (X86.sepConj_mono_left _ hGotErrno))) ?_
    sep_perm
  have had' := X86.Reaches.mono_pre hPreAd (X86.Reaches.frame (X86.codeAt base slice ∗ ctx) had)
  refine ls_bind (X86.Reaches.mono_post (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) had')
    (by sep_perm) ?_
  rw [bv64_add_add_const base (BitVec.ofNat 64 (0xb0 - 3)) 7#64 0xb4#64]
  let rbb4 := rbad.writeReg64 .r12 (pl.symAddr "__errno_location")
  -- 0xb4 (12B): nop
  have hb4 := step_nop_ls (cfg := runCfg) (pc := base + 0xb4#64)
    (bs := [0x66#8, 0x66#8, 0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (rb := rbb4) (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0xb4 12 _ (by decide) (by decide +kernel)) hb4)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0xb4#64 12 0xc0#64]
  -- 0xc0 (5B): mov esi, 3
  have hc0 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0xc0#64) (imm := 3#64)
    (bs := [0xbe#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rsi) (rb := rbb4)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0xc0 5 _ (by decide) (by decide +kernel)) hc0)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0xc0#64 5 0xc5#64]
  let rbc5 := rbb4.writeReg64 .rsi 3#64
  -- 0xc5 (3B): mov rdi, r14
  have hc5 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc5#64)
    (bs := [0x4c#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .r14) (rb := rbc5)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0xc5 3 _ (by decide) (by decide +kernel)) hc5)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0xc5#64 3 0xc8#64]
  let rbc8 := rbc5.writeReg64 .rdi (rbc5.readReg64 .r14)
  -- 0xc8 (2B): xor edx, edx
  have hc8 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xc8#64)
    (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rbc8) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (ls_noReloc hreal 0xc8 2 _ (by decide) (by decide +kernel)) hc8
    (by sep_perm) fun rbca hAgCa => ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0xc8#64 2 0xca#64]
  have hRegCa : ∀ reg : Reg64, rbca.readReg64 reg = (rbc8.writeReg64 .rdx 0#64).readReg64 reg := fun reg =>
    (readReg64_of_agree0 hAgCa reg).symm
  have hDfCa : rbca.rflags.df = false := by
    have hd := rflags_df_of_agree_af hAgCa
    rw [← hd]; change (rbc8.writeReg64 .rdx 0#64).rflags.df = false; exact hDf
  -- 0xca (3B): call r15 (= poll(rbp - 0xe0, 3, 0))
  obtain ⟨pollRet32, b0, b1, b2, hPollSpec⟩ := hPoll (rbp - 0xe0#64)
  have hR15Ca : rbca.readReg64 .r15 = pl.symAddr "poll" := by
    simp [hRegCa, rbc8, rbc5, rbb4, rbad, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRspCa : rbca.readReg64 .rsp = rsp := by
    simp [hRegCa, rbc8, rbc5, rbb4, rbad, rba6, rb98, readReg64_writeReg64_of_ne, readReg64_writeXmm, hRsp]
  have hCallPoll := cert_call_ind_reg (runCfg := runCfg) (pc := base + 0xca#64)
    (r := .r15) (bs := [0x41#8, 0xff#8, 0xd7#8]) (ctx := ctx)
    (fnSpec := lsPollFnSpec (rbp - 0xe0#64) pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls)
    (rb := rbca) (cap := cap') (hNoExt _) (by decide) (by decide) (by decide)
    rsp_not_mem_sysv6_argLocs
    (by rw [hRspCa]; exact hAlign) (by rw [hRspCa]; exact hRspGe) hDfCa hCap
    (by rw [hR15Ca]; exact hPollSpec)
  have hRdiCa : rbca.readReg64 .rdi = rbp - 0xe0#64 := by
    simp [hRegCa, rbc8, rbc5, rbb4, rbad, rba6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRsiCa : rbca.readReg64 .rsi = 3#64 := by
    simp [hRegCa, rbc8, rbc5, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRdxCa : rbca.readReg64 .rdx = 0#64 := by
    simp [hRegCa, readReg64_writeReg64_self]
  have hPrePoll :
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rbca ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToU64 (rbp - 0xe0#64) .full 0#64 ∗
       X86.ptsToU128 (rbp - 0xd8#64) .full lsPollConst128 ∗ P0) ⊢
      (X86.codeAt (base + 0xca#64) [0x41#8, 0xff#8, 0xd7#8] ∗ ctx ∗
       tlsRes (lsPollFnSpec (rbp - 0xe0#64) pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls).tls ∗
       x86V4Arch.ditInv (lsPollFnSpec (rbp - 0xe0#64) pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls).lm ∗
       X86.regsOwn rbca ∗ X86.stackBytes (rbca.readReg64 .rsp) cap' ∗
       (lsPollFnSpec (rbp - 0xe0#64) pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls).spec.pre
         (readCallConvArgs sysv6Cc rbca)) ∗
      (X86.codeAt base slice ∗ ctx) := by
    rw [Helpers.readCallConvArgs_sysv6, hRspCa]
    dsimp only [lsPollFnSpec]
    have hEq8 : (rbp - 0xe0#64) + 8#64 = rbp - 0xd8#64 :=
      bv64_sub_add_const rbp 0xe0#64 8#64 0xd8#64
    rw [hEq8]
    have hBytesEq : X86.ptsToU128 (rbp - 0xd8#64) .full lsPollConst128 =
        X86.ptsTo (rbp - 0xd8#64) .full langStartPollConstAtom.bytes := by
      unfold X86.ptsToU128; rw [lsPollConst_bytes_eq]
    rw [hBytesEq]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ (ctx ∗ ctx) ∗
           (tlsRes tls ∗ x86V4Arch.ditInv default ∗ X86.regsOwn rbca ∗ X86.stackBytes rsp cap' ∗
            X86.ptsToU64 (rbp - 0xe0#64) .full 0#64 ∗
            X86.ptsTo (rbp - 0xd8#64) .full langStartPollConstAtom.bytes ∗ P0))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (by sep_perm :
      X86.codeAt base slice ⊢ X86.codeAt base slice ∗ X86.codeAt base slice)
      (X86.sepConj_mono_left _ (ls_noReloc hreal 0xca 3 [0x41#8, 0xff#8, 0xd7#8] (by decide) (by decide +kernel))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left (And.intro hRdiCa (And.intro hRsiCa hRdxCa)) X86.Entails.rfl))) (by sep_perm)
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗
      X86.ptsToUninit (rbp - 0xc8#64) 128 ∗
      X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
      X86.ptsToU32 (rbp - 0x30#64) .full 0#32)
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rbca ∗ X86.stackBytes rsp cap' ∗
              X86.ptsToU64 (rbp - 0xe0#64) .full 0#64 ∗
              X86.ptsToU128 (rbp - 0xd8#64) .full lsPollConst128 ∗ P0) ∗
             (X86.ptsToUninit (rbp - 0xc8#64) 128 ∗
              X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
              X86.ptsToU32 (rbp - 0x30#64) .full 0#32))) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hPrePoll) (by sep_perm))
    hCallPoll fun rbcd => ?_
  dsimp only [List.length, lsPollFnSpec]
  rw [bv64_add_ofNat_const base 0xca#64 3 0xcd#64,
    hRspCa, Helpers.readCallConvRets_sysv6]
  dsimp only [lsPollFnSpec]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rbcd.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rbca.writeReg64 .rsp (rsp - 8#64)) rbcd⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRspCd, hPresCd⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜(rbcd.readReg64 .rax).truncate 32 = pollRet32 ∧ pollRet32 ≠ 0xffffffff#32 ∧
          (b0 &&& 0x20#8) = 0#8 ∧ (b1 &&& 0x20#8) = 0#8 ∧ (b2 &&& 0x20#8) = 0#8⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRet32, hRetNe, hb0, hb1, hb2⟩ => ?_
  have hDfCd : rbcd.rflags.df = false := sysv_df_eq hPresCd hDfCa
  have hRbpCd : rbcd.readReg64 .rbp = rbp := by
    have := sysv_reg_eq hPresCd .rbp
    simpa [hRegCa, rbc8, rbc5, rbb4, rbad, rba6, rb98, readReg64_writeReg64_of_ne, readReg64_writeXmm, hRbp] using this
  have hR13Cd : rbcd.readReg64 .r13 = argv := by
    have := sysv_reg_eq hPresCd .r13
    simpa [hRegCa, rbc8, rbc5, rbb4, rbad, rba6, rb98, readReg64_writeReg64_of_ne, readReg64_writeXmm, hR13] using this
  -- 0xcd (3B): cmp eax, -1
  have hcd := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0xcd#64)
    (imm := 0xffffffffffffffff#64) (bs := [0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rbcd)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0xcd 3 _ (by decide) (by decide +kernel)) hcd)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0xcd#64 3 0xd0#64]
  let rfd0 := (computeSub .D32 ((rbcd.readReg64 .rax).truncate 32 |>.zeroExtend 64)
    (0xffffffffffffffff#64 &&& 0xffffffff#64) false rbcd.rflags.df).2
  let rbd0 := rbcd.setRFlags rfd0
  -- 0xd0 (6B): jne 0x228 (taken since pollRet32 ≠ -1)
  have hd0 := step_jcc_rel (cfg := runCfg) (pc := base + 0xd0#64) (cc := .ne) (disp := 0x152#64)
    (bs := [0x0f#8, 0x85#8, 0x52#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rbd0)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hPollOk : evalCond .ne rbd0.rflags = true := by
    simp only [evalCond, rbd0, rfd0, X86Regs.setRFlags, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, hRet32, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro hsub
    have h2 : (0xffffffffffffffff#64 &&& 0xffffffff#64 &&& 0xffffffff#64 : BitVec 64) = 0xffffffff#64 := rfl
    rw [bv64_zext32_and_mask32, h2, BitVec.sub_zero] at hsub
    exact hRetNe (bv64_sub_fff_mask32_eq_zero pollRet32 hsub)
  refine ls_bind (step_with_code (ls_noReloc hreal 0xd0 6 _ (by decide) (by decide +kernel)) hd0)
    (by sep_perm) ?_
  rw [hPollOk, ite_eq_left rfl]; dsimp only [List.length]
  rw [show base + 0xd0#64 + BitVec.ofNat 64 6 + 0x152#64 = base + 0x228#64 by rw [bv64_add_ofNat_const base 0xd0#64 6 (0xd0#64 + BitVec.ofNat 64 6) rfl, bv64_add_add_const base _ 0x152#64 0x228#64]]
  -- 0x228..0x240: reload r15=argv, r12=argc, r13=0, rax=0
  have h228 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x228#64)
    (imm := 0xffffffff#64) (bs := [0x41#8, 0xbe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .r14) (rb := rbd0) (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x228 6 _ (by decide) (by decide +kernel)) h228)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x228#64 6 0x22e#64]
  let rb22e := rbd0.writeReg64 .r14 0xffffffff#64
  have h22e := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x22e#64)
    (bs := [0x31#8, 0xdb#8]) (r := .rbx) (rb := rb22e) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (ls_noReloc hreal 0x22e 2 _ (by decide) (by decide +kernel)) h22e
    (by sep_perm) fun rb230 hAg230 => ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x22e#64 2 0x230#64]
  have hReg230 : ∀ reg : Reg64, rb230.readReg64 reg = (rb22e.writeReg64 .rbx 0#64).readReg64 reg := fun reg =>
    (readReg64_of_agree0 hAg230 reg).symm
  have hDf230 : rb230.rflags.df = false := by
    have hd := rflags_df_of_agree_af hAg230
    rw [← hd]; change (rb22e.writeReg64 .rbx 0#64).rflags.df = false; exact hDfCd
  have h230 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x230#64)
    (bs := [0x4d#8, 0x89#8, 0xef#8]) (dst := .r15) (src := .r13) (rb := rb230)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x230 3 _ (by decide) (by decide +kernel)) h230)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x230#64 3 0x233#64]
  let rb233 := rb230.writeReg64 .r15 (rb230.readReg64 .r13)
  have hRbp233 : rb233.readReg64 .rbp = rbp := by
    simp [rb233, readReg64_writeReg64_of_ne, hReg230, rb22e, rbd0, readReg64_setRFlags, hRbpCd]
  have h233 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x233#64)
    (disp := (-0x38 : BitVec 64)) (bs := [0x4c#8, 0x8b#8, 0x65#8, 0xc8#8])
    (dst := .r12) (base := .rbp) (rb := rb233) (q := .full) (v := argc)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp233, (show rbp + (-0x38 : BitVec 64) = rbp - 0x38#64 from bv64_add_neg_eq_sub rbp 0x38#64)] at h233
  refine ls_bind (step_with_code (ls_noReloc hreal 0x233 4 _ (by decide) (by decide +kernel)) h233)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x233#64 4 0x237#64]
  let rb237 := rb233.writeReg64 .r12 argc
  have hRbp237 : rb237.readReg64 .rbp = rbp := by simp [rb237, readReg64_writeReg64_of_ne, hRbp233]
  have h237 := step_mov_reg32_mem32 (cfg := runCfg) (pc := base + 0x237#64)
    (disp := (-0x30 : BitVec 64)) (bs := [0x44#8, 0x8b#8, 0x6d#8, 0xd0#8])
    (dst := .r13) (base := .rbp) (rb := rb237) (dq := .full) (v := 0#32)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp237, (show rbp + (-0x30 : BitVec 64) = rbp - 0x30#64 from bv64_add_neg_eq_sub rbp 0x30#64)] at h237
  refine ls_bind (step_with_code (ls_noReloc hreal 0x237 4 _ (by decide) (by decide +kernel)) h237)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x237#64 4 0x23b#64]
  let rb23b := rb237.writeReg64 .r13 ((0#32 : BitVec 32).zeroExtend 64)
  have h23b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x23b#64)
    (bs := [0x48#8, 0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx) (rb := rb23b)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x23b 3 _ (by decide) (by decide +kernel)) h23b)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x23b#64 3 0x23e#64]
  let rb23e := rb23b.writeReg64 .rax (rb23b.readReg64 .rbx)
  have h23e := step_nop_ls (cfg := runCfg) (pc := base + 0x23e#64)
    (bs := [0x66#8, 0x90#8]) (rb := rb23e) (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x23e 2 _ (by decide) (by decide +kernel)) h23e)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x23e#64 2 0x240#64]
  -- Split the 3 pollfd slots to expose revents bytes b0, b1, b2
  rw [bv64_sub_add_const rbp 0xe0#64 8#64 0xd8#64,
    bv64_sub_add_const rbp 0xe0#64 16#64 0xd0#64]
  have hSplit0 := ls_poll_byte6_split (rbp - 0xe0#64) 0#8 b0
  have hSplit1 := ls_poll_byte6_split (rbp - 0xd8#64) 1#8 b1
  have hSplit2 := ls_poll_byte6_split (rbp - 0xd0#64) 2#8 b2
  rw [(bv64_sub_add_const rbp 0xe0#64 6#64 0xda#64).trans
    (bv64_add_sub_neg_const rbp 0#64 0xda#64 0xda#64).symm] at hSplit0
  rw [(bv64_sub_add_const rbp 0xd8#64 6#64 0xd2#64).trans
    (bv64_add_sub_neg_const rbp 8#64 0xda#64 0xd2#64).symm] at hSplit1
  rw [(bv64_sub_add_const rbp 0xd0#64 6#64 0xca#64).trans
    (bv64_add_sub_neg_const rbp 16#64 0xda#64 0xca#64).symm] at hSplit2
  -- Iteration 0 (off = 0)
  have hIter0 := ls_poll_loop_iter (runCfg := runCfg) (pl := pl) (slice := slice)
    (rb := rb23e) (rbp := rbp) (off := 0#64) (b := b0) hNoExt hreal
    (by simp [rb23e, rb23b, readReg64_writeReg64_of_ne, hRbp237])
    (by simp [rb23e, rb23b, rb237, rb233, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hReg230])
    (by decide) hb0 hDf230
  refine step_call_bind_frame_ls (by rw [hSplit0]; sep_perm) hIter0 fun rbL1 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRaxL1, hRspL1, hRbpL1, hR12L1, hR13L1, hR15L1, hDfL1⟩ => ?_
  -- Iteration 1 (off = 8)
  have hIter1 := ls_poll_loop_iter (runCfg := runCfg) (pl := pl) (slice := slice)
    (rb := rbL1) (rbp := rbp) (off := 8#64) (b := b1) hNoExt hreal hRbpL1
    (by simpa using hRaxL1) (by decide) hb1 hDfL1
  refine step_call_bind_frame_ls (by rw [hSplit1]; sep_perm) hIter1 fun rbL2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRaxL2, hRspL2, hRbpL2, hR12L2, hR13L2, hR15L2, hDfL2⟩ => ?_
  -- Iteration 2 (off = 16)
  have hIter2 := ls_poll_loop_iter (runCfg := runCfg) (pl := pl) (slice := slice)
    (rb := rbL2) (rbp := rbp) (off := 16#64) (b := b2) hNoExt hreal hRbpL2
    (by simpa [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] using hRaxL2) (by decide) hb2 hDfL2
  refine step_call_bind_frame_ls (by rw [hSplit2]; sep_perm) hIter2 fun rbL3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRaxL3, hRspL3, hRbpL3, hR12L3, hR13L3, hR15L3, hDfL3⟩ => ?_
  -- Exit loop at 0x240: cmp rax, 0x18 -> je 0x1f1 (taken)
  have h240End := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x240#64)
    (imm := 0x18#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x18#8]) (r := .rax) (rb := rbL3)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x240 4 _ (by decide) (by decide +kernel)) h240End)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [bv64_add_ofNat_const base 0x240#64 4 0x244#64]
  let rfEnd := (computeSub .Q64 (rbL3.readReg64 .rax) 0x18#64 false rbL3.rflags.df).2
  let rbEnd := rbL3.setRFlags rfEnd
  have h244End := step_jcc_rel (cfg := runCfg) (pc := base + 0x244#64) (cc := .e) (disp := (-0x55 : BitVec 64))
    (bs := [0x74#8, 0xab#8]) (rb := rbEnd) (hNoExt _) (by decide) (by decide) (by decide)
  have hDone : evalCond .e rbEnd.rflags = true := by
    have h24 : rbL3.readReg64 .rax = 0x18#64 := by
      simpa [show (16#64 : BitVec 64) + 8#64 = 0x18#64 from rfl] using hRaxL3
    simp only [evalCond, rbEnd, rfEnd, X86Regs.setRFlags, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, h24, bv64_and_mask64_ls, BitVec.sub_self]; rfl
  refine ls_bind (step_with_code (ls_noReloc hreal 0x244 2 _ (by decide) (by decide +kernel)) h244End)
    (by sep_perm) ?_
  rw [hDone, ite_eq_left rfl]; dsimp only [List.length]
  rw [show base + 0x244#64 + BitVec.ofNat 64 2 + (-0x55 : BitVec 64) = base + 0x1f1#64 by rw [bv64_add_ofNat_const base 0x244#64 2 (0x244#64 + BitVec.ofNat 64 2) rfl, bv64_add_add_const base _ (-0x55 : BitVec 64) 0x1f1#64]]
  -- Rejoin the 3 pollfd slots and convert back to ptsToUninit (rbp - 0xe0) 152
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (rbp - 0xe0#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsTo (rbp + 0#64 - 0xda#64) .full [b0] ∗
            X86.ptsTo ((rbp - 0xe0#64) + 7#64) .full [0#8]) ∗
           (X86.ptsTo (rbp - 0xd8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsTo (rbp + 8#64 - 0xda#64) .full [b1] ∗
            X86.ptsTo ((rbp - 0xd8#64) + 7#64) .full [0#8]) ∗
           (X86.ptsTo (rbp - 0xd0#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsTo (rbp + 16#64 - 0xda#64) .full [b2] ∗
            X86.ptsTo ((rbp - 0xd0#64) + 7#64) .full [0#8]) ∗
           X86.ptsToUninit (rbp - 0xc8#64) 128 ∗ _)) ?_
    rw [← hSplit0, ← hSplit1, ← hSplit2]
    sep_perm :
      _ ⊢ ((X86.ptsTo (rbp - 0xe0#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, b0, 0#8] ∗
            X86.ptsTo (rbp - 0xd8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, b1, 0#8] ∗
            X86.ptsTo (rbp - 0xd0#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, b2, 0#8] ∗
            X86.ptsToUninit (rbp - 0xc8#64) 128) ∗ _)) ?_
  refine ls_bupd_step (ls_poll_to_uninit152 rbp b0 b1 b2) ?_
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x1f1#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbEnd)
  refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
  refine ⟨by rw [show rbEnd.readReg64 .rsp = rbL3.readReg64 .rsp from rfl, hRspL3, hRspL2, hRspL1]
             simp [rb23e, rb23b, rb237, rb233, readReg64_writeReg64_of_ne, hReg230, rb22e, rbd0, readReg64_setRFlags, hRspCd],
    hRbpL3,
    by rw [show rbEnd.readReg64 .r12 = rbL3.readReg64 .r12 from rfl, hR12L3, hR12L2, hR12L1]
       simp [rb23e, rb23b, rb237, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    by rw [show rbEnd.readReg64 .r13 = rbL3.readReg64 .r13 from rfl, hR13L3, hR13L2, hR13L1]
       simp [rb23e, rb23b, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    by rw [show rbEnd.readReg64 .r15 = rbL3.readReg64 .r15 from rfl, hR15L3, hR15L2, hR15L1]
       simp [rb23e, rb23b, rb237, rb233, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
         hReg230, rb22e, rbd0, readReg64_setRFlags, hR13Cd],
    by change rfEnd.df = false; exact hDfL3⟩


end VerifiedLibraries.RustStdX86
