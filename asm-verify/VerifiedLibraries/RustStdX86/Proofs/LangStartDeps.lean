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
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail
public import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.MakeHandler
public import VerifiedLibraries.RustStdX86.Proofs.DropHandler
public import VerifiedLibraries.RustStdX86.Proofs.LangStart
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase

import ProofLib.Core.ABI.RodataRelocCore
import VerifiedLibraries.RustStdX86.Proofs.OnceCall

import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.V4.L1StateRel
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupWarm

/-!
# Turnkey `std::rt::lang_start_internal` Dependencies & End-to-End Composition

Closes Gap 4 of `RustStdX86`:
- `rtCleanupClosure_fnSpecAt` (cold + warm `STDOUT` cleanup closure)
- `rtCleanupOnceCall_fnSpecAt` (composing `Once::call` + `rtCleanupClosure_fnSpecAt`)
- `lang_start_internal_end_to_end_with_args_fnSpecAt` (turnkey whole-entry proof exposing `ARGC`/`ARGV` to `main`)
- `lang_start_internal_end_to_end_fnSpecAt` (turnkey whole-entry proof of `std::rt::lang_start_internal`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

private theorem computeLogicFlags_zf_d32 (v : BitVec 32) (df : Bool) :
    (computeLogicFlags .D32 (v.zeroExtend 64) df).1.zf = (v == 0#32) := by
  simp only [computeLogicFlags, opSizeMask]
  have hMask : v.zeroExtend 64 &&& 0xffffffff#64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · have hBit : (0xffffffff#64 : BitVec 64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hi, by
          have hEq : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
          rw [hEq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h32⟩
      simp [hBit]
    · have hF : v.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hF]
  rw [hMask]
  by_cases hv : v = 0#32
  · subst hv; rfl
  · rw [beq_false_of_ne hv]; apply beq_false_of_ne; intro h0
    apply hv; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h0
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64))] using this

/-- Minimal-frame prologue `0x00..0x1f` of `rtCleanupClosureAtom`:
    saves `rbp`/`rbx`, allocates `0x28` bytes, clears `[flagPtr]` (`1 -> 0`), and zeroes `[rbp - 9]`. -/
private theorem rc_prologue_00 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (argPtr flagPtr : BitVec 64) (rb0 : X86Regs)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hRdi0 : rb0.readReg64 .rdi = argPtr)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    let rsp := rsp0 - 56#64
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗
       X86.ptsToUninit (rbp - 9#64) 1 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8 ∗
       X86.ptsToU64 argPtr .full flagPtr ∗
       X86.ptsTo flagPtr .full [1#8])
      (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗ ∃ₛ rb15 : X86Regs,
        ⌜rb15.readReg64 .rsp = rsp ∧
         rb15.readReg64 .rbp = rbp ∧
         rb15.rflags.df = false ∧
         (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb15.readReg64 r = rb0.readReg64 r)⌝ ∗
        X86.codeAt base slice ∗ X86.regsOwn rb15 ∗
        X86.ptsTo (rbp - 9#64) .full [0#8] ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 argPtr .full flagPtr ∗
        X86.ptsTo flagPtr .full [0#8]) := by
  intro base rsp0 rbp rsp
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0x00 (1B): push rbp
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb0)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h00
  have hc00 := hcode 0 1 [0x55#8] (by decide) (by decide +kernel) (by decide +kernel)
  rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _] at hc00
  refine step_bind_lsd (step_with_code hc00 h00) (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp rbp
  -- 0x01 (3B): mov rbp, rsp
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb01)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show rb01.readReg64 .rsp = rbp from readReg64_writeReg64_self _ _ _] at h01
  refine step_bind_lsd (step_with_code (hcode 1 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h01) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by rw [BitVec.add_assoc]; rfl]
  let rb04 := rb01.writeReg64 .rbp rbp
  -- 0x04 (1B): push rbx
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x53#8]) (src := .rbx) (rb := rb04)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h04
  rw [show rb04.readReg64 .rsp = rbp by simp [rb04, rb01, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    show rbp - 8#64 = rsp0 - 16#64 by dsimp only [rbp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show rb04.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb04, rb01, readReg64_writeReg64_of_ne]] at h04
  refine step_bind_lsd (step_with_code (hcode 4 1 _ (by decide) (by decide +kernel) (by decide +kernel)) h04) (by sep_perm) ?_
  rw [show base + 4#64 + BitVec.ofNat 64 1 = base + 5#64 by rw [BitVec.add_assoc]; rfl]
  let rb05 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  -- 0x05 (4B): sub rsp, 0x28
  have h05 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 5#64) (imm := 0x28#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x28#8]) (r := .rsp) (rb := rb05)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show rb05.readReg64 .rsp = rsp0 - 16#64 from readReg64_writeReg64_self _ _ _,
    show rsp0 - 16#64 - 0x28#64 = rsp by dsimp only [rsp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h05
  dsimp only [List.length] at h05
  refine step_bind_lsd (step_with_code (hcode 5 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h05) (by sep_perm) ?_
  rw [show base + 5#64 + BitVec.ofNat 64 4 = base + 9#64 by rw [BitVec.add_assoc]; rfl]
  let rf09 := (computeSub .Q64 (rsp0 - 16#64) 0x28#64 false rb05.rflags.df).2
  let rb09 := (rb05.writeReg64 .rsp rsp).setRFlags rf09
  have hDf09 : rb09.rflags.df = false := by
    change rf09.df = false; simp [rf09, computeSub, rb05, rb04, rb01, X86Regs.writeReg64, hDf0]
  -- 0x09 (3B): mov rax, [rdi]
  have h09 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 9#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb09)
    (q := .full) (v := flagPtr) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h09
  rw [show rb09.readReg64 .rdi + 0#64 = argPtr by
    simp [rb09, rb05, rb04, rb01, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi0]] at h09
  refine step_bind_lsd (step_with_code (hcode 9 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h09) (by sep_perm) ?_
  rw [show base + 9#64 + BitVec.ofNat 64 3 = base + 0xc#64 by rw [BitVec.add_assoc]; rfl]
  let rb0c := rb09.writeReg64 .rax flagPtr
  -- 0x0c (3B): movzx ecx, byte ptr [rax]
  have h0c := step_movzx_reg32_mem8 (cfg := runCfg) (pc := base + 0xc#64) (disp := 0#64)
    (bs := [0x0f#8, 0xb6#8, 0x08#8]) (dst := .rcx) (base := .rax) (rb := rb0c)
    (q := .full) (b := 1#8) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h0c
  rw [show rb0c.readReg64 .rax + 0#64 = flagPtr by
    simp [rb0c, readReg64_writeReg64_self]] at h0c
  refine step_bind_lsd (step_with_code (hcode 0xc 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h0c) (by sep_perm) ?_
  rw [show base + 0xc#64 + BitVec.ofNat 64 3 = base + 0xf#64 by rw [BitVec.add_assoc]; rfl]
  let rb0f := rb0c.writeReg64 .rcx ((1#8 : BitVec 8).zeroExtend 64)
  -- 0x0f (3B): mov byte ptr [rax], 0
  have h0f := step_mov_mem8_imm_ptsTo_lsd (cfg := runCfg) (pc := base + 0xf#64) (disp := 0#64)
    (imm := 0#64) (bs := [0xc6#8, 0x00#8, 0x00#8]) (base := .rax) (rb := rb0f) (oldB := 1#8)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h0f
  rw [show rb0f.readReg64 .rax + 0#64 = flagPtr by
    simp [rb0f, rb0c, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]] at h0f
  refine step_bind_lsd (step_with_code (hcode 0xf 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h0f) (by sep_perm) ?_
  rw [show base + 0xf#64 + BitVec.ofNat 64 3 = base + 0x12#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x12 (3B): cmp cl, 1
  have h12 := step_cmp_reg8_imm_lsd (cfg := runCfg) (pc := base + 0x12#64) (imm := 1#64)
    (bs := [0x80#8, 0xf9#8, 0x01#8]) (r := .cl) (rb := rb0f)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h12
  refine step_bind_lsd (step_with_code (hcode 0x12 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h12) (by sep_perm) ?_
  rw [show base + 0x12#64 + BitVec.ofNat 64 3 = base + 0x15#64 by rw [BitVec.add_assoc]; rfl]
  let rf15 := (computeSub .B8 ((rb0f.readReg8 .cl).zeroExtend 64) (1#64 &&& 0xff#64) false rb0f.rflags.df).2
  let rb15 := rb0f.setRFlags rf15
  have hCl0f : rb0f.readReg8 .cl = 1#8 := by
    change (rb0f.readReg64 .rcx).extractLsb' 0 8 = 1#8
    rw [show rb0f.readReg64 .rcx = (1#8 : BitVec 8).zeroExtend 64 from readReg64_writeReg64_self _ _ _]
    rfl
  have hZf15 : rb15.rflags.zf = true := by
    change rf15.zf = true; simp [rf15, hCl0f, computeSub, opSizeMask]
  have hDf15 : rb15.rflags.df = false := by
    change rf15.df = false; rw [show rf15.df = rb0f.rflags.df by simp [rf15, computeSub]]; exact hDf09
  -- 0x15 (6B): jne 0x160 (NOT taken)
  have h15 := step_jcc_rel (cfg := runCfg) (pc := base + 0x15#64) (cc := .ne) (disp := 0x145#64)
    (bs := [0x0f#8, 0x85#8, 0x45#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb15)
    (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rb15.rflags = false by simp [evalCond, hZf15], ite_eq_right (by decide)] at h15
  dsimp only [List.length] at h15
  refine step_bind_lsd (step_with_code (hcode 0x15 6 _ (by decide) (by decide +kernel) (by decide +kernel)) h15) (by sep_perm) ?_
  rw [show base + 0x15#64 + BitVec.ofNat 64 6 = base + 0x1b#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x1b (4B): mov byte ptr [rbp - 9], 0
  have h1b := step_mov_mem8_imm_uninit_lsd (cfg := runCfg) (pc := base + 0x1b#64) (disp := -9#64)
    (imm := 0#64) (bs := [0xc6#8, 0x45#8, 0xf7#8, 0x00#8]) (base := .rbp) (rb := rb15)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h1b
  have hRbp15 : rb15.readReg64 .rbp = rbp := by
    simp [rb15, rb0f, rb0c, rb09, rb05, rb04, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  rw [hRbp15, show rbp + (-9#64) = rbp - 9#64 by rw [BitVec.sub_eq_add_neg]] at h1b
  refine step_bind_lsd (step_with_code (hcode 0x1b 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h1b) (by sep_perm) ?_
  rw [show base + 0x1b#64 + BitVec.ofNat 64 4 = base + 0x1f#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x1f#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb15)
  refine X86.pure_sepConj_intro_left ⟨?_, hRbp15, hDf15, ?_⟩ (by sep_perm)
  · simp [rb15, rb0f, rb0c, rb09, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  · intro r hr; rcases hr with rfl | rfl | rfl | rfl <;>
      simp [rb15, rb0f, rb0c, rb09, rb05, rb04, rb01, readReg64_setRFlags, readReg64_writeReg64_of_ne]

/-- Placement-generic proof of the `std::rt::cleanup` `Once::call_once` closure handling both:
    - Cold `STDOUT` (`stdoutOnceVal = 3#32`): calls `onceLockInitCleanupAtom` (`432B` stack),
      leaves `STDOUT` initialized to dummy `{0, 1}`, then calls `drop_handler`.
    - Warm `STDOUT` (`stdoutOnceVal = 0#32`): acquires `STDOUT` reentrant lock via
      `TlsGd.step_tlsgd_le16_w5` (`tidFin ≠ 0`), runs `drop_glue<LineWriter<StdoutRaw>>` (`8192B`),
      swaps in dummy `{0, 1}` via `movups`, unlocks `STDOUT`, then calls `drop_handler`. -/
public theorem rtCleanupClosure_fnSpecAt {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp : BitVec 64) (qSelf qMainAlt : Dfrac)
    (argPtr flagPtr tidFin mainAltVal : BitVec 64)
    (stdoutOnceVal : BitVec 32) (cap bufPtr : BitVec 64) (pad7 : List (BitVec 8))
    (PFlushPre PFlushPost PDropPost : X86.SepProp) (dropStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hTidNe : stdoutOnceVal = 0#32 → tidFin ≠ 0#64)
    (hOnceCases : stdoutOnceVal = 0#32 ∨ stdoutOnceVal = 3#32)
    (hColdInit : stdoutOnceVal = 3#32 →
      PFlushPre = PFlushPost ∧
      ∀ (fPtr : BitVec 64), fPtr ≠ 0#64 →
        FnSpecAt runCfg (pl.atomAddr onceLockInitCleanupAtom.id) ctx
          (onceLockInitCleanupFnSpec pl fPtr 0#8 3#32
            (stdoutLockUninitFields (stdoutGlobalAddr pl))
            (X86.ptsTo fPtr .full [1#8] ∗
             stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
            432 (some tp)))
    (hWarmDropGlue : stdoutOnceVal = 0#32 →
      FnSpecAt runCfg (pl.atomAddr dropGlueLineWriterStdoutAtom.id) ctx
        (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) cap bufPtr 0#8
          (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPre)
          (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPost)
          8192 (some tp)))
    (hDrop : FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerFnSpec mainAltVal PFlushPost PDropPost dropStackNeed (some tp))) :
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    let stackNeed := max 8192 dropStackNeed + 64
    FnSpecAt runCfg (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (rtCleanupClosureFnSpec argPtr flagPtr
        (X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
         X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
         rtCleanupStdoutPre pl stdoutOnceVal cap bufPtr pad7 ∗ PFlushPre)
        (X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
         X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
         rtCleanupStdoutPost pl ∗ PDropPost)
        stackNeed (some tp)) := by
  intro tlsIdSlotAddr stackNeed
  intro rb0 retAddr capStk hAlignEntry hDf0 hCap
  dsimp only [rtCleanupClosureFnSpec, rtCleanupStdoutPre, rtCleanupStdoutPost] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  have hCtxDup : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl ∗ ctx :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode)
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxDup) ?_
    sep_perm : _ ⊢ (CodeAtomLoaded rtCleanupClosureAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) capStk ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb0.readReg64 .rdi = argPtr⌝ ∗ ⌜pad7.length = 7⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRdi0 => X86.reaches_pure_elim fun hPad7Len => ?_
  let base := pl.atomAddr rtCleanupClosureAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let rbp := rsp0 - 8#64
  let rsp := rsp0 - 56#64
  let cap' := capStk - 56
  have h56 : 56 ≤ capStk := by dsimp only [stackNeed] at hCap; omega
  have hRspGe56 : 56 ≤ rsp0.toNat := Nat.le_trans h56 hRspGeCap
  have hRbpAlign : X86.rspAligned16 rbp :=
    rspAlignedEntry_sub8_aligned16 (rsp := rsp0) hAlignEntry (by omega)
  have hRspAlign : X86.rspAligned16 rsp := by
    have h1 := rspAligned16_sub_aligned16 (k := 48) hRbpAlign (by decide) (by
      have hSub : rbp.toNat = rsp0.toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by show (8#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 8 ≤ rsp0.toNat by omega))]; rfl
      omega)
    simpa [show rbp - 48#64 = rsp by dsimp only [rbp, rsp]; bv_omega] using h1
  have hRspGe8 : 8 ≤ rsp.toNat := by
    have hSub : rsp.toNat = rsp0.toNat - 56 := by
      rw [BitVec.toNat_sub_of_le (by show (56#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using hRspGe56)]; rfl
    have hRspGeCap' : capStk ≤ rsp0.toNat := hRspGeCap
    have : 64 ≤ capStk := by dsimp only [stackNeed] at hCap; omega
    omega
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  have hStackSplit : X86.stackBytes rsp0 capStk ⊢
      (X86.ptsToUninit (rbp - 0x30#64) 8 ∗
       X86.ptsToUninit (rbp - 0x28#64) 8 ∗
       X86.ptsToUninit (rbp - 0x20#64) 8 ∗
       X86.ptsToUninit (rbp - 0x18#64) 1 ∗
       X86.ptsToUninit (rbp - 0x17#64) 7 ∗
       X86.ptsToUninit (rbp - 0x10#64) 7 ∗
       X86.ptsToUninit (rbp - 9#64) 1 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8) ∗ X86.stackBytes rsp cap' := by
    rw [← rc_frame_split_56 rsp0]
    refine X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := capStk) (frame := 56) h56) ?_
    rw [show BitVec.ofNat 64 56 = 56#64 from rfl]; sep_perm
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp0 capStk ∗ _))
    (X86.sepConj_mono_left _ hStackSplit)) ?_
  have hPro := rc_prologue_00 (runCfg := runCfg) (pl := pl) (slice := slice)
    argPtr flagPtr rb0 hNoExt hreal hRdi0 hDf0
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by sep_perm)
    (X86.Reaches.frame _ hPro)) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0x1f#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPcPro => ?_; subst hPcPro
  refine X86.Reaches.mono_pre (X86.pure_sepConj_elim_left fun _ =>
    X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rb15 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb15.readReg64 .rsp = rsp ∧
          rb15.readReg64 .rbp = rbp ∧
          rb15.rflags.df = false ∧
          (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb15.readReg64 r = rb0.readReg64 r)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp15, hRbp15, hDf15, hCallee15⟩ => ?_
  -- 0x1f (6B): mov eax, [STDOUT + 0x38]
  obtain ⟨o0, o1, o2, o3, hAddr1f, hCode1f⟩ := rc_pc32_step_prep hreal
    { offset := 0x21, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 0x34 }
    0x1f 6 [0x8b#8, 0x05#8] [] (stdoutGlobalAddr pl + 0x38#64)
  have h1f := step_mov_reg32_rip_mem32 (cfg := runCfg) (pc := base + 0x1f#64)
    (disp := (X86.Obj.word32OfBytesLE [o0, o1, o2, o3] 0).signExtend 64)
    (bs := [0x8b#8, 0x05#8, o0, o1, o2, o3]) (dst := .rax) (rb := rb15)
    (q := .full) (v := stdoutOnceVal)
    (hNoExt _) (by simp) (by simp) (decode_mov_eax_rip32_lsd o0 o1 o2 o3)
  have hlen6o : ([0x8b#8, 0x05#8, o0, o1, o2, o3] : List (BitVec 8)).length = 6 := rfl
  rw [hlen6o, hAddr1f] at h1f
  refine step_bind_lsd (step_with_code (by simpa using hCode1f) h1f) (by sep_perm) ?_
  rw [show base + 0x1f#64 + BitVec.ofNat 64 6 = base + 0x25#64 by rw [BitVec.add_assoc]; rfl]
  let rb25 := rb15.writeReg64 .rax (stdoutOnceVal.zeroExtend 64)
  -- 0x25 (2B): test eax, eax
  have h25 := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 0x25#64)
    (bs := [0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb25)
    (hNoExt _) (by simp) (by simp) rfl
  refine step_bind_exists_lsd (hcode 0x25 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h25 (by sep_perm) fun rb27 hAg27 => ?_
  dsimp only [List.length]; rw [show base + 0x25#64 + BitVec.ofNat 64 2 = base + 0x27#64 by rw [BitVec.add_assoc]; rfl]
  have hReg27 : ∀ r, rb27.readReg64 r = rb25.readReg64 r := fun r => (readReg64_of_agree0_lsd hAg27 r).symm
  have hDf27 : rb27.rflags.df = false := by
    rw [← rflags_df_of_agree_af_lsd hAg27]; exact hDf15
  have hRsp27 : rb27.readReg64 .rsp = rsp := by
    simp [hReg27, rb25, readReg64_writeReg64_of_ne, hRsp15]
  have hRbp27 : rb27.readReg64 .rbp = rbp := by
    simp [hReg27, rb25, readReg64_writeReg64_of_ne, hRbp15]
  have hCallee27 : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb27.readReg64 r = rb0.readReg64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl <;>
      simp [hReg27, rb25, readReg64_writeReg64_of_ne, hCallee15 .r12 (by simp),
        hCallee15 .r13 (by simp), hCallee15 .r14 (by simp), hCallee15 .r15 (by simp)]
  -- Split on warm (`stdoutOnceVal = 0#32`) vs cold (`stdoutOnceVal = 3#32`)
  rcases hOnceCases with hOnceZero | hOnceThree
  · -- ─── WARM PATH (`stdoutOnceVal = 0#32`) ───
    subst hOnceZero
    simp only [↓reduceIte]
    have hZf27 : rb27.rflags.zf = true := by
      rw [← rflags_zf_of_agree_af_lsd hAg27]
      change (computeLogicFlags .D32 (((rb25.readReg64 .rax).truncate 32 &&& (rb25.readReg64 .rax).truncate 32).zeroExtend 64) rb25.rflags.df).1.zf = true
      rw [computeLogicFlags_zf_d32, BitVec.and_self, show (rb25.readReg64 .rax).truncate 32 = 0#32 by simp [rb25, readReg64_writeReg64_self]]; rfl
    refine X86.Reaches.mono_pre (by
        dsimp only [base, rsp0, rbp, rsp, cap', tlsIdSlotAddr]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt (pl.atomAddr rtCleanupClosureAtom.id) slice ∗ ctx ∗ tlsRes (some tp) ∗
                x86V4Arch.ditInv .erased ∗ X86.regsOwn rb27 ∗
                X86.stackBytes (rb0.readReg64 .rsp - 56#64) (capStk - 56) ∗
                X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
                X86.ptsToUninit (rb0.readReg64 .rsp - 8#64 - 0x30#64) 8 ∗
                X86.ptsToUninit (rb0.readReg64 .rsp - 8#64 - 0x28#64) 8 ∗
                X86.ptsToUninit (rb0.readReg64 .rsp - 8#64 - 0x20#64) 8 ∗
                X86.ptsToUninit (rb0.readReg64 .rsp - 8#64 - 0x18#64) 1 ∗
                X86.ptsToUninit (rb0.readReg64 .rsp - 8#64 - 0x17#64) 7 ∗
                X86.ptsToUninit (rb0.readReg64 .rsp - 8#64 - 0x10#64) 7 ∗
                X86.ptsTo (rb0.readReg64 .rsp - 8#64 - 9#64) .full [0#8] ∗
                X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbx) ∗
                X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
                X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
                X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) .full tidFin ∗
                X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
                X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
                stdoutLockInitFields (stdoutGlobalAddr pl) cap bufPtr ∗
                X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗
                PFlushPre) ∗ (⌜rb0.readReg64 .rdi = argPtr⌝ ∗ ⌜pad7.length = 7⌝)))
          (X86.sepConj_elim_left _ _))
      (X86.Reaches.mono_post (fun pc' => by
        dsimp only [rtCleanupStdoutPost]
        refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' =>
          X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
        sep_perm)
        (rc_warm_27 tp qSelf qMainAlt argPtr flagPtr tidFin mainAltVal cap bufPtr pad7
          PFlushPre PFlushPost PDropPost dropStackNeed rb0 rb27 retAddr capStk
          hCode hNoExt hreal hDefId (hTidNe rfl) hPad7Len h56 hCapLe64 hRspGe56
          (by dsimp only [stackNeed] at hCap; omega)
          (by dsimp only [stackNeed] at hCap; omega)
          hRspAlign hRspGe8 hRsp27 hRbp27 hZf27 hDf27 hDf0 hCallee27
          (hWarmDropGlue rfl) hDrop))
  · -- ─── COLD PATH (`stdoutOnceVal = 3#32`) ───
    subst hOnceThree
    simp only [show (3#32 : BitVec 32) = 0#32 ↔ False by decide, ↓reduceIte]
    rcases hColdInit rfl with ⟨hFlushEq, hInitFn⟩
    subst hFlushEq
    have hZf27 : rb27.rflags.zf = false := by
      rw [← rflags_zf_of_agree_af_lsd hAg27]
      change (computeLogicFlags .D32 (((rb25.readReg64 .rax).truncate 32 &&& (rb25.readReg64 .rax).truncate 32).zeroExtend 64) rb25.rflags.df).1.zf = false
      rw [computeLogicFlags_zf_d32, BitVec.and_self, show (rb25.readReg64 .rax).truncate 32 = 3#32 by simp [rb25, readReg64_writeReg64_self]]; rfl
    -- 0x27 (6B): jne 0x16d (TAKEN!)
    have h27 := step_jcc_rel (cfg := runCfg) (pc := base + 0x27#64) (cc := .ne) (disp := 0x140#64)
      (bs := [0x0f#8, 0x85#8, 0x40#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb27)
      (hNoExt _) (by simp) (by simp) rfl
    rw [show evalCond .ne rb27.rflags = true by simp [evalCond, hZf27], ite_eq_left rfl] at h27
    dsimp only [List.length] at h27
    refine step_bind_lsd (step_with_code (hcode 0x27 6 _ (by decide) (by decide +kernel) (by decide +kernel)) h27) (by sep_perm) ?_
    rw [show base + 0x27#64 + BitVec.ofNat 64 6 + 0x140#64 = base + 0x16d#64 by simp only [BitVec.add_assoc]; rfl]
    -- 0x16d (4B): lea rdi, [rbp - 9]
    have h16d := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x16d#64) (disp := -9#64)
      (bs := [0x48#8, 0x8d#8, 0x7d#8, 0xf7#8]) (dst := .rdi) (base := .rbp) (rb := rb27)
      (hNoExt _) (by simp) (by simp) rfl
    rw [hRbp27, show rbp + (-9#64) = rbp - 9#64 by rw [BitVec.sub_eq_add_neg]] at h16d
    dsimp only [List.length] at h16d
    refine step_bind_lsd (step_with_code (hcode 0x16d 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h16d) (by sep_perm) ?_
    rw [show base + 0x16d#64 + BitVec.ofNat 64 4 = base + 0x171#64 by rw [BitVec.add_assoc]; rfl]
    let rb171 := rb27.writeReg64 .rdi (rbp - 9#64)
    have hRsp171 : rb171.readReg64 .rsp = rsp := by
      simp [rb171, readReg64_writeReg64_of_ne, hRsp27]
    have hFlagNe0 : rbp - 9#64 ≠ 0#64 := by
      intro heq
      have hSub : (rbp - 9#64).toNat = rsp0.toNat - 17 := by
        have hEq1 : rbp - 9#64 = rsp0 - 17#64 := by dsimp only [rbp]; bv_omega
        rw [hEq1, BitVec.toNat_sub_of_le (by show (17#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 17 ≤ rsp0.toNat by omega))]; rfl
      have hZ : (rbp - 9#64).toNat = 0 := by rw [heq]; rfl
      omega
    -- 0x171 (5B): call onceLockInitCleanupAtom
    have hCallInit := step_plt_call_rc (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
      0x171 onceLockInitCleanupAtom.id
      (onceLockInitCleanupFnSpec pl (rbp - 9#64) 0#8 3#32
        (stdoutLockUninitFields (stdoutGlobalAddr pl))
        (X86.ptsTo (rbp - 9#64) .full [1#8] ∗
         stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
        432 (some tp))
      rb171 cap' hNoExt hreal (by decide) (rc_notTlsPaired _ (by decide)) (by decide +kernel) (by decide) (by decide +kernel)
      rsp_not_in_sysv6Cc_argLocs
      (by rw [hRsp171]; exact hRspAlign) (by rw [hRsp171]; exact hRspGe8)
      hDf27 (by dsimp only [onceLockInitCleanupFnSpec, cap', stackNeed] at hCap ⊢; omega) (by dsimp only [cap']; omega)
      (hInitFn (rbp - 9#64) hFlagNe0)
    refine step_call_bind_frame_w5
      (PFrame := X86.retSlot rsp0 retAddr ∗
        X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
        X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
        X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
        X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
        X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
        X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗ PFlushPre)
      (by
        dsimp only [onceLockInitCleanupFnSpec]
        rw [Helpers.readCallConvArgs_sysv6, hRsp171]
        dsimp only
        have hRdi171 : rb171.readReg64 .rdi = rbp - 9#64 := readReg64_writeReg64_self _ _ _
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv default ∗
                X86.regsOwn rb171 ∗ X86.stackBytes rsp cap' ∗
                (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 3#32 ∗
                 X86.ptsTo (rbp - 9#64) .full [0#8] ∗
                 stdoutLockUninitFields (stdoutGlobalAddr pl))) ∗
               (X86.retSlot rsp0 retAddr ∗
                X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
                X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
                X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
                X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
                X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
                X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
                X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
                X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
                X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗ PFlushPre))) ?_
        refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left ⟨hRdi171, hFlagNe0⟩ X86.Entails.rfl))))))))
      hCallInit fun rb176 => ?_
    dsimp only [onceLockInitCleanupFnSpec]
    rw [hRsp171, show base + BitVec.ofNat 64 (0x171 + 5) = base + 0x176#64 by rfl]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb176.readReg64 .rsp = rsp ∧
            SysvPreserved sysv6Cc (rb171.writeReg64 .rsp (rsp - 8#64)) rb176⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp176, hPres176⟩ => ?_
    have hSysv176 : ∀ r : Reg64, X86Loc.gpr r ∈ sysv6Cc.preservedLocs →
        rb176.readReg64 r = (rb171.writeReg64 .rsp (rsp - 8#64)).readReg64 r := fun r hr => by
      have h := hPres176.2.2 (.gpr r) hr; simp only [x86LocEnv] at h; injection h
    have hRbp176 : rb176.readReg64 .rbp = rbp := by
      have h := hSysv176 .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); simpa [rb171, readReg64_writeReg64_of_ne, hRbp27] using h
    have hDf176 : rb176.rflags.df = false := by rw [hPres176.2.1]; exact hDf27
    -- 0x176 (4B): cmp byte ptr [rbp - 9], 0 (`1#8 ≠ 0#8`)
    have h176 := step_cmp_mem8_imm (cfg := runCfg) (pc := base + 0x176#64) (disp := -9#64) (imm := 0#64)
      (bs := [0x80#8, 0x7d#8, 0xf7#8, 0x00#8]) (base := .rbp) (rb := rb176) (q := .full) (v := 1#8)
      (hNoExt _) (by simp) (by simp) rfl
    rw [hRbp176, show rbp + (-9#64) = rbp - 9#64 by rw [BitVec.sub_eq_add_neg]] at h176
    dsimp only [List.length] at h176
    refine step_bind_lsd (step_with_code (hcode 0x176 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h176) (by sep_perm) ?_
    rw [show base + 0x176#64 + BitVec.ofNat 64 4 = base + 0x17a#64 by rw [BitVec.add_assoc]; rfl]
    let rf17a := (computeSub .B8 ((1#8 : BitVec 8).zeroExtend 64) (0#64 &&& 0xff#64) false rb176.rflags.df).2
    let rb17a := rb176.setRFlags rf17a
    have hZf17a : rb17a.rflags.zf = false := by
      change rf17a.zf = false; simp [rf17a, computeSub, opSizeMask]
    have hDf17a : rb17a.rflags.df = false := by
      change rf17a.df = false; rw [show rf17a.df = rb176.rflags.df by simp [rf17a, computeSub]]; exact hDf176
    -- 0x17a (6B): je 0x37 (NOT taken)
    have h17a := step_jcc_rel (cfg := runCfg) (pc := base + 0x17a#64) (cc := .e) (disp := -0x149#64)
      (bs := [0x0f#8, 0x84#8, 0xb7#8, 0xfe#8, 0xff#8, 0xff#8]) (rb := rb17a)
      (hNoExt _) (by simp) (by simp) rfl
    rw [show evalCond .e rb17a.rflags = false by simp [evalCond, hZf17a], ite_eq_right (by decide)] at h17a
    dsimp only [List.length] at h17a
    refine step_bind_lsd (step_with_code (hcode 0x17a 6 _ (by decide) (by decide +kernel) (by decide +kernel)) h17a) (by sep_perm) ?_
    rw [show base + 0x17a#64 + BitVec.ofNat 64 6 = base + 0x180#64 by rw [BitVec.add_assoc]; rfl]
    -- 0x180 (2B): jmp 0x148
    have h180 := step_jmp_rel (cfg := runCfg) (pc := base + 0x180#64) (disp := -0x3a#64)
      (bs := [0xeb#8, 0xc6#8]) (rb := rb17a) (hNoExt _) (by simp) (by simp) rfl
    dsimp only [List.length] at h180
    refine step_bind_lsd (step_with_code (hcode 0x180 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h180) (by sep_perm) ?_
    rw [show base + 0x180#64 + BitVec.ofNat 64 2 + (-0x3a#64) = base + 0x148#64 by simp only [BitVec.add_assoc]; rfl]
    have hUFlag : X86.ptsTo (rbp - 9#64) .full [1#8] ⊢ |==> X86.ptsToUninit (rbp - 9#64) 1 :=
      X86.ptsTo_to_uninit (addr := rbp - 9#64) (bs := [1#8])
    have hUPad : X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ⊢
        |==> X86.ptsToUninit (stdoutGlobalAddr pl + 0x31#64) 7 := by
      simpa [hPad7Len] using X86.ptsTo_to_uninit (addr := stdoutGlobalAddr pl + 0x31#64) (bs := pad7)
    have hCallee17a : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb17a.readReg64 r = rb0.readReg64 r := by
      intro r hr
      have hrPres : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
        rcases hr with rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
      have h1 := hSysv176 r hrPres
      have h2 : rb176.readReg64 r = rb27.readReg64 r := by
        rcases hr with rfl | rfl | rfl | rfl <;>
          simpa [rb171, readReg64_writeReg64_of_ne] using h1
      rw [show rb17a.readReg64 r = rb176.readReg64 r from readReg64_setRFlags _ _ _, h2]
      exact hCallee27 r hr
    have hEpi := rc_epilogue_148 (runCfg := runCfg) (tls := some tp) (pl := pl) (slice := slice)
      (ctx := ctx) (rb0 := rb0) (rb148 := rb17a) (retAddr := retAddr) (mainAltVal := mainAltVal)
      (qMainAlt := qMainAlt) (PDropPre := PFlushPre) (PDropPost := PDropPost)
      (PRest := X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
        X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
        X86.ptsToUninit (stdoutGlobalAddr pl + 0x31#64) 7 ∗
        stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
      (dropStackNeed := dropStackNeed) (cap := capStk)
      hNoExt hreal h56 hCapLe64 hRspGe56 (by dsimp only [stackNeed] at hCap; omega)
      hRspAlign hRspGe8
      (by simp [rb17a, readReg64_setRFlags, hRsp176, rsp, rsp0])
      hDf17a hDf0
      (hCallee17a .r12 (by simp)) (hCallee17a .r13 (by simp))
      (hCallee17a .r14 (by simp)) (hCallee17a .r15 (by simp))
      hDrop
    refine X86.Reaches.bupd_left ?_ (X86.Reaches.mono_post (fun pc' => ?_) hEpi)
    · dsimp only [cap']
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (rbp - 9#64) .full [1#8] ∗
              X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (bupd_sepConj_lsd hUFlag hUPad)) ?_
      exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))
    · refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' =>
        X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
      sep_perm

-- ═════════════════════════════════════════════════════════════════════════════
-- 4. Turnkey `rt::cleanup` `Once::call` & `lang_start_internal_end_to_end_fnSpecAt`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Composes `OnceCall.onceCall_cold_fnSpecAt` (`ignorePoisoning = false`) +
    `OnceCallTail.roData_vtable_slot20` + `rtCleanupClosure_fnSpecAt` to discharge
    `LangStart.lsOnceCallFnSpec` directly. -/
public theorem rtCleanupOnceCall_fnSpecAt {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp : BitVec 64) (qSelf qMainAlt : Dfrac)
    (argPtr flagPtr tidFin mainAltVal : BitVec 64)
    (stdoutOnceVal : BitVec 32) (cap bufPtr : BitVec 64) (pad7 : List (BitVec 8))
    (PFlushPre PFlushPost PDropPost : X86.SepProp) (dropStackNeed : Nat)
    (hOnceCallAddr : pl.symAddr lsOnceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hJtblOnceCall : ctx ⊢ RODataAtomLoaded onceCallJumpTableAtom pl)
    (hVtableRt : ctx ⊢ RODataAtomLoaded rtCleanupVtableAtom pl)
    (hCodeRt : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hTidNe : stdoutOnceVal = 0#32 → tidFin ≠ 0#64)
    (hOnceCases : stdoutOnceVal = 0#32 ∨ stdoutOnceVal = 3#32)
    (hColdInit : stdoutOnceVal = 3#32 →
      PFlushPre = PFlushPost ∧
      ∀ (fPtr : BitVec 64), fPtr ≠ 0#64 →
        FnSpecAt runCfg (pl.atomAddr onceLockInitCleanupAtom.id) ctx
          (onceLockInitCleanupFnSpec pl fPtr 0#8 3#32
            (stdoutLockUninitFields (stdoutGlobalAddr pl))
            (X86.ptsTo fPtr .full [1#8] ∗
             stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
            432 (some tp)))
    (hWarmDropGlue : stdoutOnceVal = 0#32 →
      FnSpecAt runCfg (pl.atomAddr dropGlueLineWriterStdoutAtom.id) ctx
        (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) cap bufPtr 0#8
          (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPre)
          (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ PFlushPost)
          8192 (some tp)))
    (hDrop : FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerFnSpec mainAltVal PFlushPost PDropPost dropStackNeed (some tp))) :
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    let stackNeed := max 8192 dropStackNeed + 176
    FnSpecAt runCfg (pl.symAddr lsOnceCallSym) ctx
      (lsOnceCallFnSpec pl argPtr flagPtr
        (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full 3#32 ∗
         X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
         X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
         rtCleanupStdoutPre pl stdoutOnceVal cap bufPtr pad7 ∗ PFlushPre)
        (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full 0#32 ∗
         X86.ptsToU64 tp qSelf tp ∗
         X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
         X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
         rtCleanupStdoutPost pl ∗ PDropPost)
        stackNeed (some tp)) := by
  intro tlsIdSlotAddr stackNeed
  rw [hOnceCallAddr]
  have hVt20 : ctx ⊢ X86.ptsToU64 (pl.atomAddr rtCleanupVtableAtom.id + 0x20#64) .discarded
      (pl.atomAddr rtCleanupClosureAtom.id) :=
    X86.Entails.trans hVtableRt (roData_vtable_slot20 rtCleanupVtableAtom pl rtCleanupClosureAtom.id)
  have hClo := rtCleanupClosure_fnSpecAt (runCfg := runCfg) (pl := pl) (ctx := ctx)
    tp qSelf qMainAlt argPtr flagPtr tidFin mainAltVal stdoutOnceVal cap bufPtr pad7
    PFlushPre PFlushPost PDropPost dropStackNeed
    hCodeRt hNoExt hDefId hTidNe hOnceCases hColdInit hWarmDropGlue hDrop
  have hOc := onceCall_cold_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
    (pl.atomAddr lsCleanupAtomId) argPtr (pl.atomAddr rtCleanupVtableAtom.id)
    (pl.atomAddr rtCleanupClosureAtom.id) false
    (X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [1#8] ∗
     X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
     X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
     rtCleanupStdoutPre pl stdoutOnceVal cap bufPtr pad7 ∗ PFlushPre)
    (X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
     X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
     X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
     rtCleanupStdoutPost pl ∗ PDropPost)
    (max 8192 dropStackNeed + 64) hCodeOnceCall hNoExt hVt20
    (fun h => absurd h (by decide))
    (fun _ => hJtblOnceCall)
    (by
      intro rb retAddr capStk hAlign hDf hCap
      have h1 := hClo rb retAddr capStk hAlign hDf hCap
      dsimp only [rtCleanupClosureFnSpec] at h1 ⊢
      rw [Helpers.readCallConvArgs_sysv6] at h1 ⊢
      dsimp only at h1 ⊢
      exact X86.Reaches.mono_pre (by sep_perm) h1)
  intro rb retAddr capStk hAlign hDf hCap
  have h1 := hOc rb retAddr capStk hAlign hDf (by dsimp only [lsOnceCallFnSpec, stackNeed] at hCap; dsimp only [onceCallColdFnSpec]; omega)
  dsimp only [lsOnceCallFnSpec, onceCallColdFnSpec] at h1 ⊢
  rw [Helpers.readCallConvArgs_sysv6] at h1 ⊢
  dsimp only at h1 ⊢
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) h1))
  · refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = pl.atomAddr lsCleanupAtomId ∧
            rb.readReg64 .rsi = 0#64 ∧
            rb.readReg64 .rdx = argPtr ∧
            rb.readReg64 .rcx = pl.atomAddr lsCleanupFnAnonAtomId ∧
            rb.readReg64 .r8 = pl.atomAddr lsCleanupLocAnonAtomId⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRdi, hRsi, hRdx, hRcx, _⟩ => ?_
    have hRsi32 : (rb.readReg64 .rsi).truncate 32 = 0#32 := by rw [hRsi]; rfl
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv default ∗
           X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) capStk ∗ _)) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.pure_sepConj_intro_left ⟨hRdi, hRsi32, hRdx, hRcx⟩ (by sep_perm)))))))
  · refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_))
      (X86.bupd_frame_l _ _)
    have hDropArg : (X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8]) ⊢
        |==> (X86.ptsToUninit argPtr 8 ∗ X86.ptsToUninit flagPtr 1) :=
      bupd_sepConj_lsd (ptsToU64_to_uninit_lsd argPtr flagPtr)
        (X86.ptsTo_to_uninit (addr := flagPtr) (bs := [0#8]))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8]) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hDropArg) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    exact X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ rb')

/-- Turnkey end-to-end `FnSpecAt` for `std::rt::lang_start_internal` exposing `lsStage5Args`
    (`ARGC`/`ARGV`) to `hMain` across Stage 5, discharging:
    - `TlsGdSliceSpec` via `TlsGd.langStart_tlsGdSliceSpec`,
    - `rt::cleanup` `Once::call` (`cleanup0 = 3#32 → cleanupFin = 0#32`) via `rtCleanupOnceCall_fnSpecAt`
      + `stdoutCleanupInit_end_to_end_fnSpecAt` + `DropHandler.dropHandler_fnSpecAt`,
    - `make_handler` via caller-provided `MakeHandler` contract (discharged from
      `MakeHandler.makeHandler_active_fnSpecAt` or `MakeHandler.makeHandler_install_fnSpecAt`). -/
public theorem lang_start_internal_end_to_end_with_args_fnSpecAt {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {qSelf qVtable qPanic qPoison qRoot : Dfrac}
    {mainData mainVtable mainFnPtr argc argv argc0 argv0 : BitVec 64} {exitCode32 : BitVec 32}
    {tid0 counter0 mainTid0 pageSize0 pageSize : BitVec 64}
    {needAlt0 : BitVec 8} {mainAlt0 oldSegv oldBus errnoAddr : BitVec 64}
    {stdoutOnceVal : BitVec 32} {stdoutCap : BitVec 64} {stdoutPad7 : List (BitVec 8)}
    {minSigStkSz ssSize dropErrnoAddr : BitVec 64} {poisonByte : BitVec 8}
    {P0 P1 P2 P3 P4 : X86.SepProp}
    {P4Post P5Pre P5 PFlushPost PDrop1 PDrop2 PDrop3 PDrop4 P8 Q : BitVec 64 → X86.SepProp}
    {P6 : BitVec 64 → BitVec 64 → X86.SepProp}
    {calleeStackNeed dropSubStackNeed : Nat}
    (hAddr : pl.symAddr langStartInternalSym = pl.atomAddr langStartInternalAtom.id)
    (hOnceCallAddr : pl.symAddr lsOnceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeLs : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl)
    (hRoPoll : ctx ⊢ RODataAtomLoaded langStartPollConstAtom pl)
    (hRoJtbl : ctx ⊢ RODataAtomLoaded langStartSigpipeJtblAtom pl)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hJtblOnceCall : ctx ⊢ RODataAtomLoaded onceCallJumpTableAtom pl)
    (hVtableRt : ctx ⊢ RODataAtomLoaded rtCleanupVtableAtom pl)
    (hCodeRt : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hCodeDrop : ctx ⊢ CodeAtomLoaded dropHandlerAtom pl)
    (hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitCleanupAtom pl)
    (hCodeInitClo : ctx ⊢ CodeAtomLoaded stdoutCleanupInitClosureAtom pl)
    (hVtableInit : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableAtom pl)
    (hGotPoll : ctx ⊢ GotSlotFrozen pl (.sym "poll" false))
    (hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hGotSignal : ctx ⊢ GotSlotFrozen pl (.sym "signal" false))
    (hGotSysconf : ctx ⊢ GotSlotFrozen pl (.sym "sysconf" false))
    (hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false))
    (hGotOnceCall : ctx ⊢ GotSlotFrozen pl (.sym lsOnceCallSym false))
    (hGotSyscall : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hGotUnwrap : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hGotPanic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (hDefPoll : pl.isUndefWeakTarget (.sym "poll" false) = false)
    (hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hDefSignal : pl.isUndefWeakTarget (.sym "signal" false) = false)
    (hDefSysconf : pl.isUndefWeakTarget (.sym "sysconf" false) = false)
    (hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false)
    (hDefOnceCall : pl.isUndefWeakTarget (.sym lsOnceCallSym false) = false)
    (hDefSyscall : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hDefUnwrap : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hDefPanic : pl.isUndefWeakTarget (.sym globalPanicCountSym false) = false)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCounterNe : tid0 = 0#64 → counter0 ≠ 0xffffffffffffffff#64)
    (hOnceCases : stdoutOnceVal = 0#32 ∨ stdoutOnceVal = 3#32)
    (hStackBound : max 8192 (dropSubStackNeed + 224) + 176 ≤ calleeStackNeed)
    (hPoll :
      ∀ (fdsAddr : BitVec 64), ∃ pollRet32 b0 b1 b2,
        FnSpecAt runCfg (pl.symAddr "poll") ctx
          (lsPollFnSpec fdsAddr pollRet32 b0 b1 b2 P0 P1 calleeStackNeed (some tp)))
    (hSignal : FnSpecAt runCfg (pl.symAddr "signal") ctx (lsSignalFnSpec P1 P2 calleeStackNeed (some tp)))
    (hSysconf : FnSpecAt runCfg (pl.symAddr "sysconf") ctx (lsSysconfFnSpec pageSize P2 P3 calleeStackNeed (some tp)))
    (hSigactionSegvQuery : ∀ (buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0xb#64 buf oldSegv P3 P4 calleeStackNeed (some tp)))
    (hMakeHandlerSegv :
      oldSegv = 0#64 → needAlt0 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4Post altstackPtr)
          calleeStackNeed (some tp)))
    (hNoMakeHandlerSegv : ¬ (oldSegv = 0#64 ∧ needAlt0 = 0#8) → P4 ⊢ P4Post mainAlt0)
    (hSigactionSegvInstall : oldSegv = 0#64 → ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0xb#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P4Post mainAlt1) (P4Post mainAlt1) calleeStackNeed (some tp)))
    (hSigactionBusQuery : ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0x7#64 buf oldBus (P4Post mainAlt1) (P5Pre mainAlt1) calleeStackNeed (some tp)))
    (hMakeHandlerBus :
      oldBus = 0#64 → oldSegv ≠ 0#64 → needAlt0 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5Pre mainAlt0)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 altstackPtr)
          calleeStackNeed (some tp)))
    (hNoMakeHandlerBus :
      ∀ (mainAlt1 : BitVec 64), ¬ (oldBus = 0#64 ∧ oldSegv ≠ 0#64 ∧ needAlt0 = 0#8) →
      P5Pre mainAlt1 ⊢ P5 mainAlt1)
    (hSigactionBusInstall : oldBus = 0#64 → ∀ (mainAltFin buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0x7#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P5 mainAltFin) (P5 mainAltFin) calleeStackNeed (some tp)))
    (hMain :
      let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
      let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
      ∀ (mainAltFin : BitVec 64),
        FnSpecAt runCfg mainFnPtr ctx
          (langStartMainFnSpec mainData exitCode32
            (lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) tlsIdSlotAddr tidFin pageSize mainAltFin ∗
             lsStage5Args pl argc argv ∗ P5 mainAltFin)
            (lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) tlsIdSlotAddr tidFin pageSize mainAltFin ∗
             lsStage5Args pl argc argv ∗
             (∃ₛ stdoutBufPtr : BitVec 64,
               rtCleanupStdoutPre pl stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7 ∗
               dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr))
            calleeStackNeed (some tp)))
    (hColdFlushEq : stdoutOnceVal = 3#32 →
      ∀ (mainAltFin stdoutBufPtr : BitVec 64), P6 mainAltFin stdoutBufPtr ⊢ PFlushPost mainAltFin)
    (hWarmDropGlue : stdoutOnceVal = 0#32 →
      ∀ (mainAltFin stdoutBufPtr : BitVec 64),
        FnSpecAt runCfg (pl.atomAddr dropGlueLineWriterStdoutAtom.id) ctx
          (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) stdoutCap stdoutBufPtr 0#8
            (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
             (dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr))
            (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
             (dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PFlushPost mainAltFin))
            8192 (some tp)))
    (hDropZeroEq : PFlushPost 0#64 ⊢ PDrop3 0#64)
    (hDropNonZero :
      ∀ (mainAltFin : BitVec 64), mainAltFin ≠ 0#64 →
      (ssSize = if (8193#64).ule minSigStkSz then minSigStkSz else 8192#64) ∧
      pl.isUndefWeakTarget (.sym "getauxval" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "getauxval" false)) ∧
      pl.isUndefWeakTarget (.sym "sigaltstack" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "sigaltstack" false)) ∧
      pl.isUndefWeakTarget (.sym "munmap" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "munmap" false)) ∧
      FnSpecAt runCfg (pl.symAddr "getauxval") ctx
        (mhGetauxvalFnSpec minSigStkSz (PFlushPost mainAltFin) (PDrop1 mainAltFin) dropSubStackNeed (some tp)) ∧
      (∀ (uss : BitVec 64),
        FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
          (dhSigaltstackDisableFnSpec uss ssSize (PDrop1 mainAltFin) (PDrop2 mainAltFin) dropSubStackNeed (some tp))) ∧
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        (dhMunmapFnSpec (mainAltFin - pageSize) (ssSize + pageSize) (PDrop2 mainAltFin) (PDrop3 mainAltFin) dropSubStackNeed (some tp)))
    (hDropErrno : ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
        (lsErrnoLocFnSpec dropErrnoAddr (PDrop3 mainAltFin) (PDrop4 mainAltFin) dropSubStackNeed (some tp)))
    (hErrnoLoc : ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
        (lsErrnoLocFnSpec errnoAddr
          (rtCleanupStdoutPost pl ∗ dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin)
          (P8 mainAltFin) calleeStackNeed (some tp)))
    (hPostEq : ∀ (mainAltFin : BitVec 64), P8 mainAltFin ⊢ Q mainAltFin) :
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
    let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
    let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
    FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
      (langStartInternalFnSpecTls mainData mainVtable argc argv 0#64 (exitCode32.signExtend 64)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 3#32 ∗ P0)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         (∃ₛ mainAltFin : BitVec 64,
           lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv 0#32 errnoAddr ∗
           Q mainAltFin))
        (calleeStackNeed + 240) (some tp)) := by
  intro tlsIdSlotAddr tidFin counterFin needAlt1 needAltFin
  have hTidFinNe : tidFin ≠ 0#64 := by
    dsimp only [tidFin]
    by_cases h0 : tid0 = 0#64
    · rw [ite_eq_left h0]
      have hne := hCounterNe h0
      intro heq; apply hne; bv_omega
    · rw [ite_eq_right h0]; exact h0
  have hDropSpec :
      ∀ (mainAltFin : BitVec 64),
        FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
          (dropHandlerFnSpec mainAltFin
            (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
             dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PFlushPost mainAltFin)
            (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
             dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin)
            (dropSubStackNeed + 224) (some tp)) := by
    intro mainAltFin
    by_cases hAlt0 : mainAltFin = 0#64
    · subst hAlt0
      have hD0 := dropHandler_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
        0#64 pageSize minSigStkSz ssSize dropErrnoAddr
        .full qPanic qPoison qRoot poisonByte
        (PDrop3 0#64) (PDrop1 0#64) (PDrop2 0#64) (PDrop3 0#64) (PDrop4 0#64) (PDrop4 0#64) dropSubStackNeed
        hCodeDrop hNoExt hDefErrno hGotErrno hDefPanic hGotPanic
        (fun _ => rfl) (fun hne => absurd rfl hne) (hDropErrno 0#64) rfl
      refine FnSpec.weaken (s := dropHandlerFnSpec 0#64
          (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
           dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop3 0#64)
          (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
           dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 0#64)
          (dropSubStackNeed + 224) (some tp))
        (stackNeed' := dropSubStackNeed + 224) (Nat.le_refl _)
        (fun args => by
          dsimp only [dropHandlerFnSpec]
          split
          · exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hDropZeroEq))
          · exact X86.Entails.rfl)
        (fun _ _ => X86.Entails.rfl) hD0
    · exact dropHandler_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
        mainAltFin pageSize minSigStkSz ssSize dropErrnoAddr
        .full qPanic qPoison qRoot poisonByte
        (PFlushPost mainAltFin) (PDrop1 mainAltFin) (PDrop2 mainAltFin)
        (PDrop3 mainAltFin) (PDrop4 mainAltFin) (PDrop4 mainAltFin) dropSubStackNeed
        hCodeDrop hNoExt hDefErrno hGotErrno hDefPanic hGotPanic
        (fun h0 => absurd h0 hAlt0) (hDropNonZero mainAltFin) (hDropErrno mainAltFin) rfl
  have hOnceCall :
      ∀ (mainAltFin argPtr flagPtr : BitVec 64),
        FnSpecAt runCfg (pl.symAddr lsOnceCallSym) ctx
          (lsOnceCallFnSpec pl argPtr flagPtr
            (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full 3#32 ∗
             lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) tlsIdSlotAddr tidFin pageSize mainAltFin ∗
             (∃ₛ stdoutBufPtr : BitVec 64,
               rtCleanupStdoutPre pl stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7 ∗
               dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr))
            (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full 0#32 ∗
             lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) tlsIdSlotAddr tidFin pageSize mainAltFin ∗
             (rtCleanupStdoutPost pl ∗
              dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin))
            calleeStackNeed (some tp)) := by
    intro mainAltFin argPtr flagPtr
    intro rb retAddr capStk hAlign hDf hCap
    dsimp only [lsOnceCallFnSpec, lsStage5Shared] at hCap ⊢
    rw [Helpers.readCallConvArgs_sysv6]
    dsimp only
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ stdoutBufPtr : BitVec 64,
            rtCleanupStdoutPre pl stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7 ∗
            dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr) ∗ _)) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.Reaches.exists_left fun stdoutBufPtr => ?_
    rcases hOnceCases with hWarm | hCold
    · have hOc := rtCleanupOnceCall_fnSpecAt (runCfg := runCfg) (pl := pl) (ctx := ctx)
        tp qSelf .full argPtr flagPtr tidFin mainAltFin stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr)
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PFlushPost mainAltFin)
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin)
        (dropSubStackNeed + 224)
        hOnceCallAddr hCodeOnceCall hJtblOnceCall hVtableRt hCodeRt hNoExt hDefId
        (fun _ => hTidFinNe) (Or.inl hWarm)
        (fun h3 => absurd (hWarm.symm.trans h3) (by decide))
        (fun h0 => by
          have hDG := hWarmDropGlue h0 mainAltFin stdoutBufPtr
          intro rbD retAddrD capStkD hAlignD hDfD hCapD
          have h1 := hDG rbD retAddrD capStkD hAlignD hDfD hCapD
          dsimp only [dropGlueLineWriterStdoutFnSpec] at h1 ⊢
          rw [Helpers.readCallConvArgs_sysv6] at h1 ⊢
          dsimp only at h1 ⊢
          refine X86.Reaches.mono_pre (by sep_perm)
            (X86.Reaches.mono_post (fun pc' => ?_)
              (X86.Reaches.frame (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize) h1))
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
          refine X86.sepConj_mono_right _ ?_
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
          refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
          sep_perm)
        (hDropSpec mainAltFin)
      have h1 := hOc rb retAddr capStk hAlign hDf (by dsimp only [lsOnceCallFnSpec] at hCap ⊢; omega)
      dsimp only [lsOnceCallFnSpec] at h1
      rw [Helpers.readCallConvArgs_sysv6] at h1
      dsimp only at h1
      refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) h1)
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' =>
        X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
      sep_perm
    · have hOc := rtCleanupOnceCall_fnSpecAt (runCfg := runCfg) (pl := pl) (ctx := ctx)
        tp qSelf .full argPtr flagPtr tidFin mainAltFin stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PFlushPost mainAltFin)
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PFlushPost mainAltFin)
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin)
        (dropSubStackNeed + 224)
        hOnceCallAddr hCodeOnceCall hJtblOnceCall hVtableRt hCodeRt hNoExt hDefId
        (fun _ => hTidFinNe) (Or.inr hCold)
        (fun _ => ⟨rfl, fun fPtr hFlagNe =>
          stdoutCleanupInit_end_to_end_fnSpecAt (runCfg := runCfg) (tls := some tp) (pl := pl) (ctx := ctx)
            fPtr 0#8 hFlagNe hOnceCallAddr hCodeInit hCodeOnceCall hCodeInitClo hVtableInit hNoExt
            hDefOnceCall hGotOnceCall hDefSyscall hDefErrno hGotSyscall hGotErrno hDefUnwrap hGotUnwrap⟩)
        (fun h0 => absurd (hCold.symm.trans h0) (by decide))
        (hDropSpec mainAltFin)
      have h1 := hOc rb retAddr capStk hAlign hDf (by dsimp only [lsOnceCallFnSpec] at hCap ⊢; omega)
      dsimp only [lsOnceCallFnSpec] at h1
      rw [Helpers.readCallConvArgs_sysv6] at h1
      dsimp only at h1
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (P6 mainAltFin stdoutBufPtr ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (hColdFlushEq hCold mainAltFin stdoutBufPtr)) ?_
      refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) h1)
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' =>
        X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
      sep_perm
  exact lang_start_internal_with_args_fnSpecAt (runCfg := runCfg) (pl := pl) (ctx := ctx)
    (tls := some tp) (tlsInv := X86.ptsToU64 tp qSelf tp)
    (mainData := mainData) (mainVtable := mainVtable) (mainFnPtr := mainFnPtr) (qVtable := qVtable)
    (argc := argc) (argv := argv) (exitCode32 := exitCode32)
    (tlsIdSlotAddr := tlsIdSlotAddr) (tid0 := tid0) (counter0 := counter0) (mainTid0 := mainTid0)
    (pageSize0 := pageSize0) (pageSize := pageSize) (needAlt0 := needAlt0)
    (mainAlt0 := mainAlt0) (oldSegv := oldSegv) (oldBus := oldBus)
    (argc0 := argc0) (argv0 := argv0) (cleanup0 := 3#32) (cleanupFin := 0#32) (errnoAddr := errnoAddr)
    (P0 := P0) (P1 := P1) (P2 := P2) (P3 := P3) (P4 := P4)
    (P4Post := P4Post) (P5Pre := P5Pre) (P5 := P5)
    (P6 := fun mainAltFin =>
      ∃ₛ stdoutBufPtr : BitVec 64,
        rtCleanupStdoutPre pl stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7 ∗
        dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr)
    (P7 := fun mainAltFin =>
      rtCleanupStdoutPost pl ∗
      dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin)
    (P8 := P8) (Q := Q) (calleeStackNeed := calleeStackNeed)
    { hAddr := hAddr
      hCode := hCodeLs
      hRoPoll := hRoPoll
      hRoJtbl := hRoJtbl
      hGotPoll := hGotPoll
      hGotErrno := hGotErrno
      hGotSignal := hGotSignal
      hGotSysconf := hGotSysconf
      hGotSigaction := hGotSigaction
      hGotOnceCall := hGotOnceCall
      hDefPoll := hDefPoll
      hDefErrno := hDefErrno
      hDefSignal := hDefSignal
      hDefSysconf := hDefSysconf
      hDefSigaction := hDefSigaction
      hDefOnceCall := hDefOnceCall
      hNoExt := hNoExt
      hCounterNe := hCounterNe
      hTlsGd := langStart_tlsGdSliceSpec tp qSelf hCodeLs hDefId hNoExt
      hPoll := hPoll
      hSignal := hSignal
      hSysconf := hSysconf
      hSigactionSegvQuery := hSigactionSegvQuery
      hMakeHandlerSegv := hMakeHandlerSegv
      hNoMakeHandlerSegv := hNoMakeHandlerSegv
      hSigactionSegvInstall := hSigactionSegvInstall
      hSigactionBusQuery := hSigactionBusQuery
      hMakeHandlerBus := hMakeHandlerBus
      hNoMakeHandlerBus := hNoMakeHandlerBus
      hSigactionBusInstall := hSigactionBusInstall
      hMain := hMain
      hOnceCall := fun _ => hOnceCall
      hCleanupZero := fun h0 => absurd h0 (by decide)
      hErrnoLoc := hErrnoLoc
      hPostEq := hPostEq }

/-- Turnkey end-to-end `FnSpecAt` for `std::rt::lang_start_internal` discharging:
    - `TlsGdSliceSpec` via `TlsGd.langStart_tlsGdSliceSpec`,
    - `rt::cleanup` `Once::call` (`cleanup0 = 3#32 → cleanupFin = 0#32`) via `rtCleanupOnceCall_fnSpecAt`
      + `stdoutCleanupInit_end_to_end_fnSpecAt` + `DropHandler.dropHandler_fnSpecAt`,
    - `make_handler` via caller-provided `MakeHandler` contract (discharged from
      `MakeHandler.makeHandler_active_fnSpecAt` or `MakeHandler.makeHandler_install_fnSpecAt`). -/
public theorem lang_start_internal_end_to_end_fnSpecAt {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {qSelf qVtable qPanic qPoison qRoot : Dfrac}
    {mainData mainVtable mainFnPtr argc argv argc0 argv0 : BitVec 64} {exitCode32 : BitVec 32}
    {tid0 counter0 mainTid0 pageSize0 pageSize : BitVec 64}
    {needAlt0 : BitVec 8} {mainAlt0 oldSegv oldBus errnoAddr : BitVec 64}
    {stdoutOnceVal : BitVec 32} {stdoutCap : BitVec 64} {stdoutPad7 : List (BitVec 8)}
    {minSigStkSz ssSize dropErrnoAddr : BitVec 64} {poisonByte : BitVec 8}
    {P0 P1 P2 P3 P4 : X86.SepProp}
    {P4Post P5Pre P5 PFlushPost PDrop1 PDrop2 PDrop3 PDrop4 P8 Q : BitVec 64 → X86.SepProp}
    {P6 : BitVec 64 → BitVec 64 → X86.SepProp}
    {calleeStackNeed dropSubStackNeed : Nat}
    (hAddr : pl.symAddr langStartInternalSym = pl.atomAddr langStartInternalAtom.id)
    (hOnceCallAddr : pl.symAddr lsOnceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeLs : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl)
    (hRoPoll : ctx ⊢ RODataAtomLoaded langStartPollConstAtom pl)
    (hRoJtbl : ctx ⊢ RODataAtomLoaded langStartSigpipeJtblAtom pl)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hJtblOnceCall : ctx ⊢ RODataAtomLoaded onceCallJumpTableAtom pl)
    (hVtableRt : ctx ⊢ RODataAtomLoaded rtCleanupVtableAtom pl)
    (hCodeRt : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hCodeDrop : ctx ⊢ CodeAtomLoaded dropHandlerAtom pl)
    (hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitCleanupAtom pl)
    (hCodeInitClo : ctx ⊢ CodeAtomLoaded stdoutCleanupInitClosureAtom pl)
    (hVtableInit : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableAtom pl)
    (hGotPoll : ctx ⊢ GotSlotFrozen pl (.sym "poll" false))
    (hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hGotSignal : ctx ⊢ GotSlotFrozen pl (.sym "signal" false))
    (hGotSysconf : ctx ⊢ GotSlotFrozen pl (.sym "sysconf" false))
    (hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false))
    (hGotOnceCall : ctx ⊢ GotSlotFrozen pl (.sym lsOnceCallSym false))
    (hGotSyscall : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hGotUnwrap : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hGotPanic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (hDefPoll : pl.isUndefWeakTarget (.sym "poll" false) = false)
    (hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hDefSignal : pl.isUndefWeakTarget (.sym "signal" false) = false)
    (hDefSysconf : pl.isUndefWeakTarget (.sym "sysconf" false) = false)
    (hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false)
    (hDefOnceCall : pl.isUndefWeakTarget (.sym lsOnceCallSym false) = false)
    (hDefSyscall : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hDefUnwrap : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hDefPanic : pl.isUndefWeakTarget (.sym globalPanicCountSym false) = false)
    (hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCounterNe : tid0 = 0#64 → counter0 ≠ 0xffffffffffffffff#64)
    (hOnceCases : stdoutOnceVal = 0#32 ∨ stdoutOnceVal = 3#32)
    (hStackBound : max 8192 (dropSubStackNeed + 224) + 176 ≤ calleeStackNeed)
    (hPoll :
      ∀ (fdsAddr : BitVec 64), ∃ pollRet32 b0 b1 b2,
        FnSpecAt runCfg (pl.symAddr "poll") ctx
          (lsPollFnSpec fdsAddr pollRet32 b0 b1 b2 P0 P1 calleeStackNeed (some tp)))
    (hSignal : FnSpecAt runCfg (pl.symAddr "signal") ctx (lsSignalFnSpec P1 P2 calleeStackNeed (some tp)))
    (hSysconf : FnSpecAt runCfg (pl.symAddr "sysconf") ctx (lsSysconfFnSpec pageSize P2 P3 calleeStackNeed (some tp)))
    (hSigactionSegvQuery : ∀ (buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0xb#64 buf oldSegv P3 P4 calleeStackNeed (some tp)))
    (hMakeHandlerSegv :
      oldSegv = 0#64 → needAlt0 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4Post altstackPtr)
          calleeStackNeed (some tp)))
    (hNoMakeHandlerSegv : ¬ (oldSegv = 0#64 ∧ needAlt0 = 0#8) → P4 ⊢ P4Post mainAlt0)
    (hSigactionSegvInstall : oldSegv = 0#64 → ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0xb#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P4Post mainAlt1) (P4Post mainAlt1) calleeStackNeed (some tp)))
    (hSigactionBusQuery : ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0x7#64 buf oldBus (P4Post mainAlt1) (P5Pre mainAlt1) calleeStackNeed (some tp)))
    (hMakeHandlerBus :
      oldBus = 0#64 → oldSegv ≠ 0#64 → needAlt0 = 0#8 →
      FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
        (lsMakeHandlerFnSpec
          (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5Pre mainAlt0)
          (fun altstackPtr =>
           X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
           X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 altstackPtr)
          calleeStackNeed (some tp)))
    (hNoMakeHandlerBus :
      ∀ (mainAlt1 : BitVec 64), ¬ (oldBus = 0#64 ∧ oldSegv ≠ 0#64 ∧ needAlt0 = 0#8) →
      P5Pre mainAlt1 ⊢ P5 mainAlt1)
    (hSigactionBusInstall : oldBus = 0#64 → ∀ (mainAltFin buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0x7#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P5 mainAltFin) (P5 mainAltFin) calleeStackNeed (some tp)))
    (hMain :
      let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
      let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
      ∀ (mainAltFin : BitVec 64),
        FnSpecAt runCfg mainFnPtr ctx
          (langStartMainFnSpec mainData exitCode32
            (lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P5 mainAltFin)
            (lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) tlsIdSlotAddr tidFin pageSize mainAltFin ∗
             (∃ₛ stdoutBufPtr : BitVec 64,
               rtCleanupStdoutPre pl stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7 ∗
               dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr))
            calleeStackNeed (some tp)))
    (hColdFlushEq : stdoutOnceVal = 3#32 →
      ∀ (mainAltFin stdoutBufPtr : BitVec 64), P6 mainAltFin stdoutBufPtr ⊢ PFlushPost mainAltFin)
    (hWarmDropGlue : stdoutOnceVal = 0#32 →
      ∀ (mainAltFin stdoutBufPtr : BitVec 64),
        FnSpecAt runCfg (pl.atomAddr dropGlueLineWriterStdoutAtom.id) ctx
          (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) stdoutCap stdoutBufPtr 0#8
            (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
             (dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr))
            (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
             (dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PFlushPost mainAltFin))
            8192 (some tp)))
    (hDropZeroEq : PFlushPost 0#64 ⊢ PDrop3 0#64)
    (hDropNonZero :
      ∀ (mainAltFin : BitVec 64), mainAltFin ≠ 0#64 →
      (ssSize = if (8193#64).ule minSigStkSz then minSigStkSz else 8192#64) ∧
      pl.isUndefWeakTarget (.sym "getauxval" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "getauxval" false)) ∧
      pl.isUndefWeakTarget (.sym "sigaltstack" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "sigaltstack" false)) ∧
      pl.isUndefWeakTarget (.sym "munmap" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "munmap" false)) ∧
      FnSpecAt runCfg (pl.symAddr "getauxval") ctx
        (mhGetauxvalFnSpec minSigStkSz (PFlushPost mainAltFin) (PDrop1 mainAltFin) dropSubStackNeed (some tp)) ∧
      (∀ (uss : BitVec 64),
        FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
          (dhSigaltstackDisableFnSpec uss ssSize (PDrop1 mainAltFin) (PDrop2 mainAltFin) dropSubStackNeed (some tp))) ∧
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        (dhMunmapFnSpec (mainAltFin - pageSize) (ssSize + pageSize) (PDrop2 mainAltFin) (PDrop3 mainAltFin) dropSubStackNeed (some tp)))
    (hDropErrno : ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
        (lsErrnoLocFnSpec dropErrnoAddr (PDrop3 mainAltFin) (PDrop4 mainAltFin) dropSubStackNeed (some tp)))
    (hErrnoLoc : ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
        (lsErrnoLocFnSpec errnoAddr
          (rtCleanupStdoutPost pl ∗ dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ PDrop4 mainAltFin)
          (P8 mainAltFin) calleeStackNeed (some tp)))
    (hPostEq : ∀ (mainAltFin : BitVec 64), P8 mainAltFin ⊢ Q mainAltFin) :
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
    let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
    let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
    FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
      (langStartInternalFnSpecTls mainData mainVtable argc argv 0#64 (exitCode32.signExtend 64)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 3#32 ∗ P0)
        (X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         (∃ₛ mainAltFin : BitVec 64,
           lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv 0#32 errnoAddr ∗
           Q mainAltFin))
        (calleeStackNeed + 240) (some tp)) :=
  lang_start_internal_end_to_end_with_args_fnSpecAt
    (mainTid0 := mainTid0) (pageSize0 := pageSize0) (argc0 := argc0) (argv0 := argv0)
    (stdoutPad7 := stdoutPad7)
    hAddr hOnceCallAddr hCodeLs hRoPoll hRoJtbl hCodeOnceCall hJtblOnceCall hVtableRt hCodeRt
    hCodeDrop hCodeInit hCodeInitClo hVtableInit hGotPoll hGotErrno hGotSignal hGotSysconf
    hGotSigaction hGotOnceCall hGotSyscall hGotUnwrap hGotPanic hDefPoll hDefErrno hDefSignal
    hDefSysconf hDefSigaction hDefOnceCall hDefSyscall hDefUnwrap hDefPanic hDefId hNoExt
    hCounterNe hOnceCases hStackBound hPoll hSignal hSysconf hSigactionSegvQuery hMakeHandlerSegv
    hNoMakeHandlerSegv hSigactionSegvInstall hSigactionBusQuery hMakeHandlerBus hNoMakeHandlerBus
    hSigactionBusInstall
    (fun mainAltFin =>
      FnSpec.weaken
        (s := (langStartMainFnSpec mainData exitCode32
          (lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) (tp + pl.symAddr threadCurrentIdSym)
            (if tid0 = 0#64 then counter0 + 1#64 else tid0) pageSize mainAltFin ∗ P5 mainAltFin)
          (lsStage5Shared pl (X86.ptsToU64 tp qSelf tp) (tp + pl.symAddr threadCurrentIdSym)
            (if tid0 = 0#64 then counter0 + 1#64 else tid0) pageSize mainAltFin ∗
           (∃ₛ stdoutBufPtr : BitVec 64,
             rtCleanupStdoutPre pl stdoutOnceVal stdoutCap stdoutBufPtr stdoutPad7 ∗
             dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P6 mainAltFin stdoutBufPtr))
          calleeStackNeed (some tp)).withFrame (lsStage5Args pl argc argv))
        (stackNeed' := calleeStackNeed) (Nat.le_refl _)
        (fun args => by
          dsimp only [FnSpec.withFrame, langStartMainFnSpec]
          split
          · sep_perm
          · exact X86.pure_elim False.elim)
        (fun _ rets => by
          dsimp only [FnSpec.withFrame, langStartMainFnSpec]
          split
          · sep_perm
          · exact X86.pure_false_elim _ _)
        (FnSpec.frame (lsStage5Args pl argc argv) (hMain mainAltFin)))
    hColdFlushEq hWarmDropGlue hDropZeroEq hDropNonZero hDropErrno hErrnoLoc hPostEq

end VerifiedLibraries.RustStdX86
