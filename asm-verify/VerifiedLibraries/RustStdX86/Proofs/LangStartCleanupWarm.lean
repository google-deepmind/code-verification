/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.DropHandlerDefs
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase

import ProofLib.X86.Lowering.Placement
import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit

import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupSwap
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.V4.L1StateRel
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5

/-!
# Warm-Path `std::rt::cleanup` Closure Machine Proofs (`LangStartCleanupWarm`)

Splits the warm-path `rt::cleanup` closure proof into 3 framed, minimal-footprint segments:
1. `rc_warm_swap_10b_core` (`0x10b..0x148`): `movups` dummy swap + RefCell/ReentrantLock unlock.
2. `rc_warm_lock_27` (`0x27..0xbd`): TLS `ID` read + `lock cmpxchg` ReentrantLock acquire.
3. `rc_warm_setup_bd` (`0xbd..0x106`): owner/count store + dummy init + `lea rdi, [STDOUT+0x18]`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

private theorem computeLogicFlags_zf_q64 (v : BitVec 64) (df : Bool) :
    (computeLogicFlags .Q64 v df).1.zf = (v == 0#64) := by
  simp only [computeLogicFlags, opSizeMask, bv64_and_mask64_lsd]

private theorem computeSub_zf_q64_zero (v : BitVec 64) (df : Bool) :
    (computeSub .Q64 v 0#64 false df).2.zf = (v == 0#64) := by
  simp only [computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, bv64_and_mask64_lsd, BitVec.sub_zero]


/-- Minimal-frame segment `0xa8..0xbd`: acquires `STDOUT` futex lock via `lock cmpxchg`. -/
private theorem rc_warm_lock_a8 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (rb59 : X86Regs)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hDf59 : rb59.rflags.df = false) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    X86.Reaches runCfg (base + 0xa8#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb59 ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32)
      (fun pc' => ⌜pc' = base + 0xbd#64⌝ ∗ ∃ₛ rbb7 : X86Regs,
        ⌜rbb7.readReg64 .rsp = rb59.readReg64 .rsp ∧
         rbb7.readReg64 .rbp = rb59.readReg64 .rbp ∧
         rbb7.readReg64 .rdx = rb59.readReg64 .rdx ∧
         (rbb7.readReg64 .rcx).truncate 32 = 1#32 ∧
         rbb7.rflags.df = false ∧
         (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rbb7.readReg64 r = rb59.readReg64 r)⌝ ∗
        X86.codeAt base slice ∗ X86.regsOwn rbb7 ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32) := by
  intro base
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0xa8 (5B): mov ecx, 1
  have ha8 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0xa8#64) (imm := 1#64)
    (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb59)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at ha8
  refine step_bind_lsd (step_with_code (hcode 0xa8 5 _ (by decide) (by decide +kernel) (by decide +kernel)) ha8) (by sep_perm) ?_
  rw [show base + 0xa8#64 + BitVec.ofNat 64 5 = base + 0xad#64 by rw [BitVec.add_assoc]; rfl]
  let rbad := rb59.writeReg64 .rcx 1#64
  -- 0xad (2B): xor eax, eax
  have had := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xad#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rbad) (hNoExt _) (by simp) (by simp) rfl
  refine step_bind_exists_lsd (hcode 0xad 2 _ (by decide) (by decide +kernel) (by decide +kernel)) had (by sep_perm) fun rbaf hAgaf => ?_
  dsimp only [List.length]; rw [show base + 0xad#64 + BitVec.ofNat 64 2 = base + 0xaf#64 by rw [BitVec.add_assoc]; rfl]
  have hRegaf : ∀ r, rbaf.readReg64 r = (rbad.writeReg64 .rax 0#64).readReg64 r :=
    fun r => (readReg64_of_agree0_lsd hAgaf r).symm
  have hDfaf : rbaf.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAgaf]; exact hDf59
  -- 0xaf (8B): lock cmpxchg [STDOUT + 8], ecx (`0 -> 1`)
  obtain ⟨c0, c1, c2, c3, hAddraf, hCodeaf⟩ := rc_pc32_step_prep hreal
    { offset := 0xb3, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 4 }
    0xaf 8 [0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8] [] (stdoutGlobalAddr pl + 8#64)
  have haf := step_lock_cmpxchg_rip32_eq_w5 (cfg := runCfg) (pc := base + 0xaf#64)
    (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
    (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8, c0, c1, c2, c3]) (src := .rcx) (rb := rbaf) (oldVal := 0#32)
    (hNoExt _) (by simp) (by simp) (decode_lock_cmpxchg_rip32_ecx_lsd c0 c1 c2 c3)
    (by simp [hRegaf, readReg64_writeReg64_self])
  have hlen8c : ([0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8, c0, c1, c2, c3] : List (BitVec 8)).length = 8 := rfl
  have hRcxaf : (rbaf.readReg64 .rcx).truncate 32 = 1#32 := by
    simp [hRegaf, rbad, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  rw [hlen8c, hAddraf, hRcxaf] at haf
  refine step_bind_lsd (step_with_code (by simpa using hCodeaf) haf) (by sep_perm) ?_
  rw [show base + 0xaf#64 + BitVec.ofNat 64 8 = base + 0xb7#64 by rw [BitVec.add_assoc]; rfl]
  let rfb7 := (computeSub .D32 ((0#32 : BitVec 32).zeroExtend 64) ((0#32 : BitVec 32).zeroExtend 64) false rbaf.rflags.df).2
  let rbb7 := rbaf.setRFlags rfb7
  have hZfb7 : rbb7.rflags.zf = true := by
    change rfb7.zf = true; simp [rfb7, computeSub, opSizeMask]
  have hDfb7 : rbb7.rflags.df = false := by
    change rfb7.df = false; rw [show rfb7.df = rbaf.rflags.df by simp [rfb7, computeSub]]; exact hDfaf
  -- 0xb7 (6B): jne 0x148 (NOT taken)
  have hb7 := step_jcc_rel (cfg := runCfg) (pc := base + 0xb7#64) (cc := .ne) (disp := 0x8b#64)
    (bs := [0x0f#8, 0x85#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbb7)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rbb7.rflags = false by simp [evalCond, hZfb7], ite_eq_right (by decide)] at hb7
  dsimp only [List.length] at hb7
  refine step_bind_lsd (step_with_code (hcode 0xb7 6 _ (by decide) (by decide +kernel) (by decide +kernel)) hb7) (by sep_perm) ?_
  rw [show base + 0xb7#64 + BitVec.ofNat 64 6 = base + 0xbd#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0xbd#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbb7)
  refine X86.pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, hDfb7, ?_⟩ (by sep_perm)
  · simp [rbb7, hRegaf, rbad, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  · simp [rbb7, hRegaf, rbad, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  · simp [rbb7, hRegaf, rbad, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  · simpa [rbb7, readReg64_setRFlags] using hRcxaf
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [rbb7, hRegaf, rbad, readReg64_setRFlags, readReg64_writeReg64_of_ne]

/-- Minimal-frame segment `0x47..0xa8`: loads `tidFin`, checks non-zero and `≠ [STDOUT]`, jumps to `0xa8`. -/
private theorem rc_warm_lock_47 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (tlsIdSlotAddr tidFin : BitVec 64) (rb47 : X86Regs)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hTidNe : tidFin ≠ 0#64)
    (hRax47 : rb47.readReg64 .rax = tlsIdSlotAddr)
    (hDf47 : rb47.rflags.df = false) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    X86.Reaches runCfg (base + 0x47#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb47 ∗
       X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
       X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64)
      (fun pc' => ⌜pc' = base + 0xa8#64⌝ ∗ ∃ₛ rb59 : X86Regs,
        ⌜rb59.readReg64 .rsp = rb47.readReg64 .rsp ∧
         rb59.readReg64 .rbp = rb47.readReg64 .rbp ∧
         rb59.readReg64 .rdx = tidFin ∧
         rb59.rflags.df = false ∧
         (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb59.readReg64 r = rb47.readReg64 r)⌝ ∗
        X86.codeAt base slice ∗ X86.regsOwn rb59 ∗
        X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
        X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64) := by
  intro base
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0x47 (3B): mov rdx, [rax]
  have h47 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x47#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb47)
    (q := .full) (v := tidFin) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h47
  rw [show rb47.readReg64 .rax + 0#64 = tlsIdSlotAddr by simp [hRax47]] at h47
  refine step_bind_lsd (step_with_code (hcode 0x47 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h47) (by sep_perm) ?_
  rw [show base + 0x47#64 + BitVec.ofNat 64 3 = base + 0x4a#64 by rw [BitVec.add_assoc]; rfl]
  let rb4a := rb47.writeReg64 .rdx tidFin
  -- 0x4a (3B): test rdx, rdx
  have h4a := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x4a#64)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (r1 := .rdx) (r2 := .rdx) (rb := rb4a)
    (hNoExt _) (by simp) (by simp) rfl
  refine step_bind_exists_lsd (hcode 0x4a 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h4a (by sep_perm) fun rb4d hAg4d => ?_
  dsimp only [List.length]; rw [show base + 0x4a#64 + BitVec.ofNat 64 3 = base + 0x4d#64 by rw [BitVec.add_assoc]; rfl]
  have hReg4d : ∀ r, rb4d.readReg64 r = rb4a.readReg64 r := fun r => (readReg64_of_agree0_lsd hAg4d r).symm
  have hDf4d : rb4d.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg4d]; exact hDf47
  have hZf4d : rb4d.rflags.zf = false := by
    rw [← rflags_zf_of_agree_af_lsd hAg4d]
    change (computeLogicFlags .Q64 (rb4a.readReg64 .rdx &&& rb4a.readReg64 .rdx) rb4a.rflags.df).1.zf = false
    rw [computeLogicFlags_zf_q64, BitVec.and_self, show rb4a.readReg64 .rdx = tidFin from readReg64_writeReg64_self _ _ _]
    exact beq_false_of_ne hTidNe
  -- 0x4d (2B): je 0x6e (NOT taken)
  have h4d := step_jcc_rel (cfg := runCfg) (pc := base + 0x4d#64) (cc := .e) (disp := 0x1f#64)
    (bs := [0x74#8, 0x1f#8]) (rb := rb4d) (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .e rb4d.rflags = false by simp [evalCond, hZf4d], ite_eq_right (by decide)] at h4d
  dsimp only [List.length] at h4d
  refine step_bind_lsd (step_with_code (hcode 0x4d 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h4d) (by sep_perm) ?_
  rw [show base + 0x4d#64 + BitVec.ofNat 64 2 = base + 0x4f#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x4f (7B): mov rax, [STDOUT]
  obtain ⟨a0, a1, a2, a3, hAddr4f, hCode4f⟩ := rc_pc32_step_prep hreal
    { offset := 0x52, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -4 }
    0x4f 7 [0x48#8, 0x8b#8, 0x05#8] [] (stdoutGlobalAddr pl)
  have h4f := step_mov_reg64_rip_mem64_w5 (cfg := runCfg) (pc := base + 0x4f#64)
    (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
    (bs := [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3]) (dst := .rax) (rb := rb4d)
    (dq := .full) (v := 0#64) (hNoExt _) (by simp) (by simp) (decode_mov_rax_rip64_lsd a0 a1 a2 a3)
  have hlen7a : ([0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7a, hAddr4f] at h4f
  refine step_bind_lsd (step_with_code (by simpa using hCode4f) h4f) (by sep_perm) ?_
  rw [show base + 0x4f#64 + BitVec.ofNat 64 7 = base + 0x56#64 by rw [BitVec.add_assoc]; rfl]
  let rb56 := rb4d.writeReg64 .rax 0#64
  -- 0x56 (3B): cmp rdx, rax (`tidFin ≠ 0#64`)
  have h56s := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x56#64)
    (bs := [0x48#8, 0x39#8, 0xc2#8]) (r1 := .rdx) (r2 := .rax) (rb := rb56)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h56s
  refine step_bind_lsd (step_with_code (hcode 0x56 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h56s) (by sep_perm) ?_
  rw [show base + 0x56#64 + BitVec.ofNat 64 3 = base + 0x59#64 by rw [BitVec.add_assoc]; rfl]
  let rf59 := (computeSub .Q64 (rb56.readReg64 .rdx) (rb56.readReg64 .rax) false rb56.rflags.df).2
  let rb59 := rb56.setRFlags rf59
  have hRdx56 : rb56.readReg64 .rdx = tidFin := by
    simp [rb56, hReg4d, rb4a, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRax56 : rb56.readReg64 .rax = 0#64 := readReg64_writeReg64_self _ _ _
  have hZf59 : rb59.rflags.zf = false := by
    change rf59.zf = false
    dsimp only [rf59]
    rw [hRdx56, hRax56, computeSub_zf_q64_zero]
    exact beq_false_of_ne hTidNe
  have hDf59 : rb59.rflags.df = false := by
    change rf59.df = false; rw [show rf59.df = rb56.rflags.df by simp [rf59, computeSub]]; exact hDf4d
  -- 0x59 (2B): jne 0xa8 (TAKEN!)
  have h59 := step_jcc_rel (cfg := runCfg) (pc := base + 0x59#64) (cc := .ne) (disp := 0x4d#64)
    (bs := [0x75#8, 0x4d#8]) (rb := rb59) (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rb59.rflags = true by simp [evalCond, hZf59], ite_eq_left rfl] at h59
  dsimp only [List.length] at h59
  refine step_bind_lsd (step_with_code (hcode 0x59 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h59) (by sep_perm) ?_
  rw [show base + 0x59#64 + BitVec.ofNat 64 2 + 0x4d#64 = base + 0xa8#64 by simp only [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0xa8#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb59)
  refine X86.pure_sepConj_intro_left ⟨?_, ?_, ?_, hDf59, ?_⟩ (by sep_perm)
  · simp [rb59, rb56, hReg4d, rb4a, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  · simp [rb59, rb56, hReg4d, rb4a, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  · simp [rb59, readReg64_setRFlags, hRdx56]
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [rb59, rb56, hReg4d, rb4a, readReg64_setRFlags, readReg64_writeReg64_of_ne]

/-- Minimal-frame segment `0x27..0xbd`: reads TLS thread ID and acquires `STDOUT` reentrant lock. -/
private theorem rc_warm_lock_27 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp : BitVec 64) (qSelf : Dfrac) (tidFin rbp : BitVec 64) (rb27 : X86Regs)
    (hCode : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hTidNe : tidFin ≠ 0#64)
    (hRbp27 : rb27.readReg64 .rbp = rbp)
    (hZf27 : rb27.rflags.zf = true) (hDf27 : rb27.rflags.df = false) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    X86.Reaches runCfg (base + 0x27#64)
      (X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ X86.regsOwn rb27 ∗
       X86.ptsTo (rbp - 9#64) .full [0#8] ∗
       X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
       X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32)
      (fun pc' => ⌜pc' = base + 0xbd#64⌝ ∗ ∃ₛ rbb7 : X86Regs,
        ⌜rbb7.readReg64 .rsp = rb27.readReg64 .rsp ∧
         rbb7.readReg64 .rbp = rbp ∧
         (rbb7.readReg64 .rcx).truncate 32 = 1#32 ∧
         rbb7.rflags.df = false ∧
         (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rbb7.readReg64 r = rb27.readReg64 r)⌝ ∗
        X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ X86.regsOwn rbb7 ∗
        X86.ptsTo (rbp - 9#64) .full [0#8] ∗
        X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
        X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32) := by
  intro base tlsIdSlotAddr
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0x27 (6B): jne 0x16d (NOT taken)
  have h27 := step_jcc_rel (cfg := runCfg) (pc := base + 0x27#64) (cc := .ne) (disp := 0x140#64)
    (bs := [0x0f#8, 0x85#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb27)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rb27.rflags = false by simp [evalCond, hZf27], ite_eq_right (by decide)] at h27
  dsimp only [List.length] at h27
  refine step_bind_lsd (step_with_code (hcode 0x27 6 _ (by decide) (by decide +kernel) (by decide +kernel)) h27) (by sep_perm) ?_
  rw [show base + 0x27#64 + BitVec.ofNat 64 6 = base + 0x2d#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x2d (4B): cmp byte ptr [rbp - 9], 0
  have h2d := step_cmp_mem8_imm (cfg := runCfg) (pc := base + 0x2d#64) (disp := -9#64) (imm := 0#64)
    (bs := [0x80#8, 0x7d#8, 0xf7#8, 0x00#8]) (base := .rbp) (rb := rb27) (q := .full) (v := 0#8)
    (hNoExt _) (by simp) (by simp) rfl
  rw [hRbp27, show rbp + (-9#64) = rbp - 9#64 by rw [BitVec.sub_eq_add_neg]] at h2d
  dsimp only [List.length] at h2d
  refine step_bind_lsd (step_with_code (hcode 0x2d 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h2d) (by sep_perm) ?_
  rw [show base + 0x2d#64 + BitVec.ofNat 64 4 = base + 0x31#64 by rw [BitVec.add_assoc]; rfl]
  let rf31 := (computeSub .B8 ((0#8 : BitVec 8).zeroExtend 64) (0#64 &&& 0xff#64) false rb27.rflags.df).2
  let rb31 := rb27.setRFlags rf31
  have hZf31 : rb31.rflags.zf = true := by
    change rf31.zf = true; simp [rf31, computeSub, opSizeMask]
  have hDf31 : rb31.rflags.df = false := by
    change rf31.df = false; rw [show rf31.df = rb27.rflags.df by simp [rf31, computeSub]]; exact hDf27
  -- 0x31 (6B): jne 0x148 (NOT taken)
  have h31 := step_jcc_rel (cfg := runCfg) (pc := base + 0x31#64) (cc := .ne) (disp := 0x111#64)
    (bs := [0x0f#8, 0x85#8, 0x11#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb31)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rb31.rflags = false by simp [evalCond, hZf31], ite_eq_right (by decide)] at h31
  dsimp only [List.length] at h31
  refine step_bind_lsd (step_with_code (hcode 0x31 6 _ (by decide) (by decide +kernel) (by decide +kernel)) h31) (by sep_perm) ?_
  rw [show base + 0x31#64 + BitVec.ofNat 64 6 = base + 0x37#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x37..0x47 (16B): TLSGD-to-LE for thread::current::id::ID
  have hTlsStep := step_tlsgd_le16_w5 (cfg := runCfg) (pl := pl) (ctx := ctx)
    (atom := rtCleanupClosureAtom)
    (r := { offset := 0x3b, kind := .tlsgd, target := .sym threadCurrentIdSym false, addend := -4 })
    (tp := tp) (dqFs := .discarded) (qSelf := qSelf) (rb := rb31)
    hCode (by decide) rfl rfl hNoExt
  dsimp only at hTlsStep
  rw [show base + BitVec.ofNat 64 (0x3b - 4) = base + 0x37#64 by rfl,
    show base + 0x37#64 + 16#64 = base + 0x47#64 by rw [BitVec.add_assoc]; rfl,
    show pl.codeTargetBase (.sym threadCurrentIdSym false) = pl.symAddr threadCurrentIdSym by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hDefId]] at hTlsStep
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
      dsimp only [tlsIdSlotAddr]
      sep_perm :
      _ ⊢ ((ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ X86.ptsToU64 tp qSelf tp ∗ X86.regsOwn rb31) ∗ _)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hTlsStep) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0x47#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPc' => ?_; subst hPc'
  let rb47 := rb31.writeReg64 .rax tlsIdSlotAddr
  have hRax47 : rb47.readReg64 .rax = tlsIdSlotAddr := readReg64_writeReg64_self _ _ _
  have hDf47 : rb47.rflags.df = false := hDf31
  have hReg47 : ∀ r : Reg64, r ≠ .rax → rb47.readReg64 r = rb31.readReg64 r :=
    fun r hne => readReg64_writeReg64_of_ne rb31 hne.symm tlsIdSlotAddr
  have hSeg47 := rc_warm_lock_47 (runCfg := runCfg) (pl := pl) (slice := slice)
    tlsIdSlotAddr tidFin rb47 hNoExt hreal hTidNe hRax47 hDf47
  let F47 : X86.SepProp :=
    ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ X86.ptsTo (rbp - 9#64) .full [0#8] ∗
    X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by dsimp only [F47]; sep_perm)
    (X86.Reaches.frame F47 hSeg47)) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0xa8#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPc47 => ?_; subst hPc47
  refine X86.Reaches.mono_pre (X86.pure_sepConj_elim_left fun _ =>
    X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rb59 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb59.readReg64 .rsp = rb47.readReg64 .rsp ∧
          rb59.readReg64 .rbp = rb47.readReg64 .rbp ∧
          rb59.readReg64 .rdx = tidFin ∧
          rb59.rflags.df = false ∧
          (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb59.readReg64 r = rb47.readReg64 r)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp59, hRbp59, _, hDf59, hCal59⟩ => ?_
  have hA8 := rc_warm_lock_a8 (runCfg := runCfg) (pl := pl) (slice := slice) rb59 hNoExt hreal hDf59
  let FRest : X86.SepProp :=
    ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ X86.ptsTo (rbp - 9#64) .full [0#8] ∗
    X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
    X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by dsimp only [F47, FRest]; sep_perm)
    (X86.Reaches.frame FRest hA8)) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0xbd#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPc => ?_; subst hPc
  refine X86.Reaches.mono_pre (X86.pure_sepConj_elim_left fun _ =>
    X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rbb7 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rbb7.readReg64 .rsp = rb59.readReg64 .rsp ∧
          rbb7.readReg64 .rbp = rb59.readReg64 .rbp ∧
          rbb7.readReg64 .rdx = rb59.readReg64 .rdx ∧
          (rbb7.readReg64 .rcx).truncate 32 = 1#32 ∧
          rbb7.rflags.df = false ∧
          (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rbb7.readReg64 r = rb59.readReg64 r)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp7, hRbp7, _, hRcx7, hDf7, hCal7⟩ => ?_
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0xbd#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbb7)
  refine X86.pure_sepConj_intro_left ⟨?_, ?_, hRcx7, hDf7, ?_⟩ (by dsimp only [FRest]; sep_perm)
  · rw [hRsp7, hRsp59, hReg47 .rsp (by decide)]; rfl
  · rw [hRbp7, hRbp59, hReg47 .rbp (by decide)]; exact hRbp27
  · intro r hr
    rw [hCal7 r hr, hCal59 r hr]
    rcases hr with rfl | rfl | rfl | rfl <;>
      (simp [hReg47 .r12 (by decide), hReg47 .r13 (by decide), hReg47 .r14 (by decide), hReg47 .r15 (by decide), rb31]; rfl)

/-- Minimal-frame segment `0xbd..0x106`: stores owner/count, initializes dummy stack slots,
    borrows `RefCell`, and loads `rdi = STDOUT + 0x18`. -/
private theorem rc_warm_setup_bd {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (rbp : BitVec 64) (rbb7 : X86Regs)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hRbp : rbb7.readReg64 .rbp = rbp)
    (hRcx : (rbb7.readReg64 .rcx).truncate 32 = 1#32)
    (hDf : rbb7.rflags.df = false) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    X86.Reaches runCfg (base + 0xbd#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbb7 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 0#32 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0#64 ∗
       X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
       X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1)
      (fun pc' => ⌜pc' = base + 0x106#64⌝ ∗ ∃ₛ rb106 : X86Regs,
        ⌜rb106.readReg64 .rsp = rbb7.readReg64 .rsp ∧
         rb106.readReg64 .rbp = rbp ∧
         rb106.readReg64 .rdi = stdoutGlobalAddr pl + 0x18#64 ∧
         rb106.rflags.df = false ∧
         (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb106.readReg64 r = rbb7.readReg64 r)⌝ ∗
        X86.codeAt base slice ∗ X86.regsOwn rb106 ∗
        X86.ptsToU64 (stdoutGlobalAddr pl) .full (rbb7.readReg64 .rdx) ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 1#32 ∗
        X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0xffffffffffffffff#64 ∗
        X86.ptsToU64 (rbp - 0x30#64) .full 0#64 ∗ X86.ptsToU64 (rbp - 0x28#64) .full 1#64 ∗
        X86.ptsToU64 (rbp - 0x20#64) .full 0#64 ∗ X86.ptsTo (rbp - 0x18#64) .full [0#8]) := by
  intro base
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0xbd (7B): mov [STDOUT], rdx
  obtain ⟨d0, d1, d2, d3, hAddrbd, hCodebd⟩ := rc_pc32_step_prep hreal
    { offset := 0xc0, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -4 }
    0xbd 7 [0x48#8, 0x89#8, 0x15#8] [] (stdoutGlobalAddr pl)
  have hbd := step_mov_rip_mem64_reg64_lsd (cfg := runCfg) (pc := base + 0xbd#64)
    (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
    (oldVal := 0#64) (bs := [0x48#8, 0x89#8, 0x15#8, d0, d1, d2, d3]) (src := .rdx) (rb := rbb7)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_rdx_lsd d0 d1 d2 d3)
  have hlen7d : ([0x48#8, 0x89#8, 0x15#8, d0, d1, d2, d3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7d, hAddrbd] at hbd
  refine step_bind_lsd (step_with_code (by simpa using hCodebd) hbd) (by sep_perm) ?_
  rw [show base + 0xbd#64 + BitVec.ofNat 64 7 = base + 0xc4#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xc4 (6B): mov [STDOUT + 0xc], ecx (`1#32`)
  obtain ⟨e0, e1, e2, e3, hAddrc4, hCodec4⟩ := rc_pc32_step_prep hreal
    { offset := 0xc6, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 8 }
    0xc4 6 [0x89#8, 0x0d#8] [] (stdoutGlobalAddr pl + 0xc#64)
  have hc4 := step_mov_rip_mem32_reg32_lsd (cfg := runCfg) (pc := base + 0xc4#64)
    (disp := (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64)
    (oldVal := 0#32) (bs := [0x89#8, 0x0d#8, e0, e1, e2, e3]) (src := .rcx) (rb := rbb7)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip32_ecx_lsd e0 e1 e2 e3)
  have hlen6e : ([0x89#8, 0x0d#8, e0, e1, e2, e3] : List (BitVec 8)).length = 6 := rfl
  rw [hlen6e, hAddrc4, hRcx] at hc4
  refine step_bind_lsd (step_with_code (by simpa using hCodec4) hc4) (by sep_perm) ?_
  rw [show base + 0xc4#64 + BitVec.ofNat 64 6 = base + 0xca#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xca (8B): mov qword ptr [rbp - 0x30], 0
  have hca := step_mov_mem64_imm_uninit_w5 (cfg := runCfg) (pc := base + 0xca#64) (disp := -0x30#64)
    (imm := 0#64) (bs := [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbp) (rb := rbb7) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at hca
  rw [hRbp, show rbp + (-0x30#64) = rbp - 0x30#64 by rw [BitVec.sub_eq_add_neg]] at hca
  refine step_bind_lsd (step_with_code (hcode 0xca 8 _ (by decide) (by decide +kernel) (by decide +kernel)) hca) (by sep_perm) ?_
  rw [show base + 0xca#64 + BitVec.ofNat 64 8 = base + 0xd2#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xd2 (8B): mov qword ptr [rbp - 0x28], 1
  have hd2 := step_mov_mem64_imm_uninit_w5 (cfg := runCfg) (pc := base + 0xd2#64) (disp := -0x28#64)
    (imm := 1#64) (bs := [0x48#8, 0xc7#8, 0x45#8, 0xd8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbp) (rb := rbb7) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at hd2
  rw [hRbp, show rbp + (-0x28#64) = rbp - 0x28#64 by rw [BitVec.sub_eq_add_neg]] at hd2
  refine step_bind_lsd (step_with_code (hcode 0xd2 8 _ (by decide) (by decide +kernel) (by decide +kernel)) hd2) (by sep_perm) ?_
  rw [show base + 0xd2#64 + BitVec.ofNat 64 8 = base + 0xda#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xda (8B): mov qword ptr [rbp - 0x20], 0
  have hda := step_mov_mem64_imm_uninit_w5 (cfg := runCfg) (pc := base + 0xda#64) (disp := -0x20#64)
    (imm := 0#64) (bs := [0x48#8, 0xc7#8, 0x45#8, 0xe0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbp) (rb := rbb7) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at hda
  rw [hRbp, show rbp + (-0x20#64) = rbp - 0x20#64 by rw [BitVec.sub_eq_add_neg]] at hda
  refine step_bind_lsd (step_with_code (hcode 0xda 8 _ (by decide) (by decide +kernel) (by decide +kernel)) hda) (by sep_perm) ?_
  rw [show base + 0xda#64 + BitVec.ofNat 64 8 = base + 0xe2#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xe2 (4B): mov byte ptr [rbp - 0x18], 0
  have he2 := step_mov_mem8_imm_uninit_lsd (cfg := runCfg) (pc := base + 0xe2#64) (disp := -0x18#64)
    (imm := 0#64) (bs := [0xc6#8, 0x45#8, 0xe8#8, 0x00#8]) (base := .rbp) (rb := rbb7)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at he2
  rw [hRbp, show rbp + (-0x18#64) = rbp - 0x18#64 by rw [BitVec.sub_eq_add_neg]] at he2
  refine step_bind_lsd (step_with_code (hcode 0xe2 4 _ (by decide) (by decide +kernel) (by decide +kernel)) he2) (by sep_perm) ?_
  rw [show base + 0xe2#64 + BitVec.ofNat 64 4 = base + 0xe6#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xe6 (8B): cmp qword ptr [STDOUT + 0x10], 0
  obtain ⟨f0, f1, f2, f3, hAddre6, hCodee6⟩ := rc_pc32_step_prep hreal
    { offset := 0xe9, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 0xb }
    0xe6 8 [0x48#8, 0x83#8, 0x3d#8] [0x00#8] (stdoutGlobalAddr pl + 0x10#64)
    (by decide) (Or.inl rfl) (rc_notTlsPaired _ (by decide)) (by decide) (by decide) (by decide +kernel) (by decide) (Or.inr (by decide))
  have he6 := step_cmp_rip_mem64_imm_eq_lsd (cfg := runCfg) (pc := base + 0xe6#64)
    (disp := (X86.Obj.word32OfBytesLE [f0, f1, f2, f3] 0).signExtend 64)
    (imm := 0#64) (bs := [0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8]) (rb := rbb7) (dq := .full)
    (hNoExt _) (by simp) (by simp) (decode_cmp_rip64_imm0_lsd f0 f1 f2 f3)
  have hlen8f : ([0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8] : List (BitVec 8)).length = 8 := rfl
  rw [hlen8f, hAddre6] at he6
  refine step_bind_lsd (step_with_code (by simpa using hCodee6) he6) (by sep_perm) ?_
  rw [show base + 0xe6#64 + BitVec.ofNat 64 8 = base + 0xee#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rbb7.rflags.df⌝ ∗
      X86.regsOwn (rbb7.setRFlags rf) ∗ X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0#64) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rfee => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rfee.zf = true ∧ rfee.df = rbb7.rflags.df⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hZfee, hDfeeEq⟩ => ?_
  let rbee := rbb7.setRFlags rfee
  have hDfee : rbee.rflags.df = false := by change rfee.df = false; rw [hDfeeEq]; exact hDf
  -- 0xee (6B): jne 0x182 (NOT taken)
  have hee := step_jcc_rel (cfg := runCfg) (pc := base + 0xee#64) (cc := .ne) (disp := 0x8e#64)
    (bs := [0x0f#8, 0x85#8, 0x8e#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbee)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rbee.rflags = false by simp [evalCond, rbee, X86Regs.setRFlags, hZfee],
    ite_eq_right (by decide)] at hee
  dsimp only [List.length] at hee
  refine step_bind_lsd (step_with_code (hcode 0xee 6 _ (by decide) (by decide +kernel) (by decide +kernel)) hee) (by sep_perm) ?_
  rw [show base + 0xee#64 + BitVec.ofNat 64 6 = base + 0xf4#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xf4 (11B): mov qword ptr [STDOUT + 0x10], -1
  obtain ⟨g0, g1, g2, g3, hAddrf4, hCodef4⟩ := rc_pc32_step_prep hreal
    { offset := 0xf7, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 8 }
    0xf4 11 [0x48#8, 0xc7#8, 0x05#8] [0xff#8, 0xff#8, 0xff#8, 0xff#8] (stdoutGlobalAddr pl + 0x10#64)
    (by decide) (Or.inl rfl) (rc_notTlsPaired _ (by decide)) (by decide) (by decide) (by decide +kernel) (by decide) (Or.inr (by decide))
  have hf4 := step_mov_rip_mem64_imm_w5 (cfg := runCfg) (pc := base + 0xf4#64)
    (disp := (X86.Obj.word32OfBytesLE [g0, g1, g2, g3] 0).signExtend 64)
    (imm := 0xffffffffffffffff#64) (oldVal := 0#64)
    (bs := [0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rbee)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_immNeg1_lsd g0 g1 g2 g3)
  have hlen11g : ([0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] : List (BitVec 8)).length = 11 := rfl
  rw [hlen11g, hAddrf4] at hf4
  refine step_bind_lsd (step_with_code (by simpa using hCodef4) hf4) (by sep_perm) ?_
  rw [show base + 0xf4#64 + BitVec.ofNat 64 11 = base + 0xff#64 by rw [BitVec.add_assoc]; rfl]
  -- 0xff (7B): lea rdi, [STDOUT + 0x18]
  obtain ⟨j0, j1, j2, j3, hAddrff, hCodeff⟩ := rc_pc32_step_prep hreal
    { offset := 0x102, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 0x14 }
    0xff 7 [0x48#8, 0x8d#8, 0x3d#8] [] (stdoutGlobalAddr pl + 0x18#64)
  have hff := step_lea_rip (cfg := runCfg) (pc := base + 0xff#64)
    (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x3d#8, j0, j1, j2, j3]) (dst := .rdi) (rb := rbee)
    (hNoExt _) (by simp) (by simp) (decode_lea_rdi_rip_lsd j0 j1 j2 j3)
  have hlen7j : ([0x48#8, 0x8d#8, 0x3d#8, j0, j1, j2, j3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7j, hAddrff] at hff
  refine step_bind_lsd (step_with_code (by simpa using hCodeff) hff) (by sep_perm) ?_
  rw [show base + 0xff#64 + BitVec.ofNat 64 7 = base + 0x106#64 by rw [BitVec.add_assoc]; rfl]
  let rb106 := rbee.writeReg64 .rdi (stdoutGlobalAddr pl + 0x18#64)
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x106#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb106)
  refine X86.pure_sepConj_intro_left ⟨?_, ?_, readReg64_writeReg64_self _ _ _, hDfee, ?_⟩ (by sep_perm)
  · simp [rb106, rbee, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  · simp [rb106, rbee, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp]
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [rb106, rbee, readReg64_setRFlags, readReg64_writeReg64_of_ne]

/-- Helper: warm-path lock acquisition + `drop_glue<LineWriter<StdoutRaw>>` (`0x27..0x10b`) for `rtCleanupClosure`. -/
public theorem rc_warm_27 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp : BitVec 64) (qSelf qMainAlt : Dfrac)
    (argPtr flagPtr tidFin mainAltVal cap bufPtr : BitVec 64)
    (pad7 : List (BitVec 8))
    (PFlushPre PFlushPost PDropPost : X86.SepProp) (dropStackNeed : Nat)
    (rb0 rb27 : X86Regs) (retAddr : BitVec 64) (capStk : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hTidNe : tidFin ≠ 0#64) (hPad7Len : pad7.length = 7)
    (h56 : 56 ≤ capStk) (hCapLe64 : capStk ≤ 2 ^ 64)
    (hRspGe56 : 56 ≤ (rb0.readReg64 .rsp).toNat)
    (hDropGlueCap : 8192 + 8 ≤ capStk - 56)
    (hDropCap : dropStackNeed + 64 ≤ capStk)
    (hRspAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 56#64))
    (hRspGe8 : 8 ≤ (rb0.readReg64 .rsp - 56#64).toNat)
    (hRsp27 : rb27.readReg64 .rsp = rb0.readReg64 .rsp - 56#64)
    (hRbp27 : rb27.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hZf27 : rb27.rflags.zf = true) (hDf27 : rb27.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hCallee27 : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb27.readReg64 r = rb0.readReg64 r)
    (hWarmDropGlue :
      FnSpecAt runCfg (pl.atomAddr dropGlueLineWriterStdoutAtom.id) ctx
        (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) cap bufPtr 0#8
          (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPre)
          (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPost)
          8192 (some tp)))
    (hDrop : FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerFnSpec mainAltVal PFlushPost PDropPost dropStackNeed (some tp))) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    let rsp := rsp0 - 56#64
    let cap' := capStk - 56
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    X86.Reaches runCfg (base + 0x27#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
       X86.regsOwn rb27 ∗ X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
       X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
       X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
       X86.ptsTo (rbp - 9#64) .full [0#8] ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
       X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
       X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
       stdoutLockInitFields (stdoutGlobalAddr pl) cap bufPtr ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗ PFlushPre)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 capStk ∗
        X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
        X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
        X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
        rtCleanupStdoutPost pl ∗ PDropPost) := by
  intro base rsp0 rbp rsp cap' tlsIdSlotAddr
  dsimp only [stdoutLockInitFields, tlsRes]
  -- Segment 1 (`0x27..0xbd`)
  have hSeg1 := rc_warm_lock_27 (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    tp qSelf tidFin rbp rb27 hCode hNoExt hreal hDefId hTidNe hRbp27 hZf27 hDf27
  let F1 : X86.SepProp :=
    x86V4Arch.ditInv .erased ∗ X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
    X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
    X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
    X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
    X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 0#32 ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0#64 ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full cap ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full bufPtr ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗ PFlushPre
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by dsimp only [F1]; sep_perm)
    (X86.Reaches.frame F1 hSeg1)) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0xbd#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPc1 => ?_; subst hPc1
  refine X86.Reaches.mono_pre (X86.pure_sepConj_elim_left fun _ =>
    X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rbb7 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rbb7.readReg64 .rsp = rb27.readReg64 .rsp ∧ rbb7.readReg64 .rbp = rbp ∧
          (rbb7.readReg64 .rcx).truncate 32 = 1#32 ∧ rbb7.rflags.df = false ∧
          (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rbb7.readReg64 r = rb27.readReg64 r)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRspB7, hRbpB7, hRcxB7, hDfB7, hCalleeB7⟩ => ?_
  -- Segment 2 (`0xbd..0x106`)
  have hSeg2 := rc_warm_setup_bd (runCfg := runCfg) (pl := pl) (slice := slice)
    rbp rbb7 hNoExt hreal hRbpB7 hRcxB7 hDfB7
  let F2 : X86.SepProp :=
    ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased ∗
    X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
    X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
    X86.ptsTo (rbp - 9#64) .full [0#8] ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
    X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
    X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32 ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full cap ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full bufPtr ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗ PFlushPre
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by dsimp only [F1, F2]; sep_perm)
    (X86.Reaches.frame F2 hSeg2)) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0x106#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPc2 => ?_; subst hPc2
  refine X86.Reaches.mono_pre (X86.pure_sepConj_elim_left fun _ =>
    X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rb106 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb106.readReg64 .rsp = rbb7.readReg64 .rsp ∧ rb106.readReg64 .rbp = rbp ∧
          rb106.readReg64 .rdi = stdoutGlobalAddr pl + 0x18#64 ∧ rb106.rflags.df = false ∧
          (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb106.readReg64 r = rbb7.readReg64 r)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp106', hRbp106, hRdi106, hDf106, hCallee106⟩ => ?_
  have hRsp106 : rb106.readReg64 .rsp = rsp := (hRsp106'.trans hRspB7).trans hRsp27
  -- 0x106 (5B): call drop_glue<LineWriter<StdoutRaw>>
  have hCallDG := step_plt_call_rc (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    0x106 dropGlueLineWriterStdoutAtom.id
    (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) cap bufPtr 0#8
      (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPre)
      (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPost)
      8192 (some tp))
    rb106 cap' hNoExt hreal (by decide) (rc_notTlsPaired _ (by decide)) (by decide +kernel) (by decide) (by decide +kernel)
    rsp_not_in_sysv6Cc_argLocs
    (by rw [hRsp106]; exact hRspAlign) (by rw [hRsp106]; exact hRspGe8)
    hDf106 hDropGlueCap (by dsimp only [cap']; omega)
    hWarmDropGlue
  let PFrameDG : X86.SepProp :=
    X86.retSlot rsp0 retAddr ∗
    X86.ptsToU64 (rbp - 0x30#64) .full 0#64 ∗ X86.ptsToU64 (rbp - 0x28#64) .full 1#64 ∗
    X86.ptsToU64 (rbp - 0x20#64) .full 0#64 ∗ X86.ptsTo (rbp - 0x18#64) .full [0#8] ∗
    X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
    X86.ptsTo (rbp - 9#64) .full [0#8] ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
    X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
    X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
    X86.ptsToU64 (stdoutGlobalAddr pl) .full (rbb7.readReg64 .rdx) ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32 ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 1#32 ∗
    X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0xffffffffffffffff#64 ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32
  refine step_call_bind_frame_w5 (PFrame := PFrameDG)
    (by
      dsimp only [dropGlueLineWriterStdoutFnSpec, F2, tlsRes]
      rw [Helpers.readCallConvArgs_sysv6, hRsp106]
      dsimp only
      rw [show stdoutGlobalAddr pl + 0x18#64 + 0x18#64 = stdoutGlobalAddr pl + 0x30#64 by rw [BitVec.add_assoc]; rfl,
        show stdoutGlobalAddr pl + 0x18#64 + 8#64 = stdoutGlobalAddr pl + 0x20#64 by rw [BitVec.add_assoc]; rfl]
      refine X86.Entails.trans (by dsimp only [PFrameDG]; sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rb106 ∗ X86.stackBytes rsp cap' ∗
              (X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
               X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full cap ∗
               X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full bufPtr ∗
               X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPre)) ∗ PFrameDG)) ?_
      refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hRdi106 (by sep_perm)))))))))
    hCallDG fun rb10b => ?_
  dsimp only [dropGlueLineWriterStdoutFnSpec, PFrameDG]
  rw [hRsp106, show base + BitVec.ofNat 64 (0x106 + 5) = base + 0x10b#64 by rfl,
    show stdoutGlobalAddr pl + 0x18#64 + 0x18#64 = stdoutGlobalAddr pl + 0x30#64 by rw [BitVec.add_assoc]; rfl,
    show stdoutGlobalAddr pl + 0x18#64 + 8#64 = stdoutGlobalAddr pl + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb10b.readReg64 .rsp = rsp ∧
          SysvPreserved sysv6Cc (rb106.writeReg64 .rsp (rsp - 8#64)) rb10b⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp10b, hPres10b⟩ => ?_
  have hSysv10b : ∀ r : Reg64, X86Loc.gpr r ∈ sysv6Cc.preservedLocs →
      rb10b.readReg64 r = (rb106.writeReg64 .rsp (rsp - 8#64)).readReg64 r := fun r hr => by
    have h := hPres10b.2.2 (.gpr r) hr; simp only [x86LocEnv] at h; injection h
  have hRbp10b : rb10b.readReg64 .rbp = rbp := by
    have h := hSysv10b .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [readReg64_writeReg64_of_ne, hRbp106] using h
  have hDf10b : rb10b.rflags.df = false := by rw [hPres10b.2.1]; exact hDf106
  have hCallee10b : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb10b.readReg64 r = rb0.readReg64 r := by
    intro r hr
    have hrPres : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      rcases hr with rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h1 := hSysv10b r hrPres
    have h2 : rb10b.readReg64 r = rb106.readReg64 r := by
      rcases hr with rfl | rfl | rfl | rfl <;> simpa [readReg64_writeReg64_of_ne] using h1
    exact ((h2.trans (hCallee106 r hr)).trans (hCalleeB7 r hr)).trans (hCallee27 r hr)
  refine X86.Reaches.mono_pre (by sep_perm)
    (rc_warm_swap_10b tp qSelf qMainAlt argPtr flagPtr tidFin mainAltVal cap bufPtr
      (rbb7.readReg64 .rdx) pad7 PFlushPost PDropPost dropStackNeed rb0 rb10b retAddr capStk
      hNoExt hreal hPad7Len h56 hCapLe64 hRspGe56 hDropCap hRspAlign hRspGe8
      hRsp10b hRbp10b hDf10b hDf0 hCallee10b hDrop)

end VerifiedLibraries.RustStdX86
