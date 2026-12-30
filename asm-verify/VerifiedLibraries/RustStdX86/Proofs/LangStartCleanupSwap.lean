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
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.DropHandlerDefs
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase

import ProofLib.X86.Lowering.Placement
import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit
import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves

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


/-- Minimal-frame segment `0x10b..0x148`: swaps dummy `LineWriter` into `STDOUT` and unlocks. -/
private theorem rc_warm_swap_10b_core {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (rbp ownerOld : BitVec 64) (vDummy0 vDummy1 vOld0 vOld1 : BitVec 128)
    (rb10b : X86Regs)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hRbp10b : rb10b.readReg64 .rbp = rbp)
    (hDf10b : rb10b.rflags.df = false) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    X86.Reaches runCfg (base + 0x10b#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb10b ∗
       X86.ptsToU128 (rbp - 0x30#64) .full vDummy0 ∗
       X86.ptsToU128 (rbp - 0x20#64) .full vDummy1 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl) .full ownerOld ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 1#32 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0xffffffffffffffff#64 ∗
       X86.ptsToU128 (stdoutGlobalAddr pl + 0x18#64) .full vOld0 ∗
       X86.ptsToU128 (stdoutGlobalAddr pl + 0x28#64) .full vOld1)
      (fun pc' => ⌜pc' = base + 0x148#64⌝ ∗ ∃ₛ rb146 : X86Regs,
        ⌜rb146.readReg64 .rsp = rb10b.readReg64 .rsp ∧
         rb146.rflags.df = false ∧
         (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb146.readReg64 r = rb10b.readReg64 r)⌝ ∗
        X86.codeAt base slice ∗ X86.regsOwn rb146 ∗
        X86.ptsToU128 (rbp - 0x30#64) .full vDummy0 ∗
        X86.ptsToU128 (rbp - 0x20#64) .full vDummy1 ∗
        X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 0#32 ∗
        X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0#64 ∗
        X86.ptsToU128 (stdoutGlobalAddr pl + 0x18#64) .full vDummy0 ∗
        X86.ptsToU128 (stdoutGlobalAddr pl + 0x28#64) .full vDummy1) := by
  intro base
  have hLenB : 0x182 ≤ rtCleanupClosureAtom.bytes.length := by decide +kernel
  have hcode : ∀ off len sub,
      sliceHasNoReloc rtCleanupClosureAtom.relocs off len = true →
      off + len ≤ 0x182 →
      (rtCleanupClosureAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0x10b (4B): movups xmm0, [rbp - 0x30]
  have h10b := step_movups_xmm_mem128_lsd (cfg := runCfg) (pc := base + 0x10b#64) (disp := -0x30#64)
    (bs := [0x0f#8, 0x10#8, 0x45#8, 0xd0#8]) (dst := .xmm0) (base := .rbp) (rb := rb10b)
    (q := .full) (v := vDummy0) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h10b
  rw [hRbp10b, show rbp + (-0x30#64) = rbp - 0x30#64 by rw [BitVec.sub_eq_add_neg]] at h10b
  refine step_bind_lsd (step_with_code (hcode 0x10b 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h10b) (by sep_perm) ?_
  rw [show base + 0x10b#64 + BitVec.ofNat 64 4 = base + 0x10f#64 by rw [BitVec.add_assoc]; rfl]
  let rb10f := rb10b.writeXmm .xmm0 vDummy0
  -- 0x10f (4B): movups xmm1, [rbp - 0x20]
  have h10f := step_movups_xmm_mem128_lsd (cfg := runCfg) (pc := base + 0x10f#64) (disp := -0x20#64)
    (bs := [0x0f#8, 0x10#8, 0x4d#8, 0xe0#8]) (dst := .xmm1) (base := .rbp) (rb := rb10f)
    (q := .full) (v := vDummy1) (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h10f
  rw [show rb10f.readReg64 .rbp = rbp from hRbp10b, show rbp + (-0x20#64) = rbp - 0x20#64 by rw [BitVec.sub_eq_add_neg]] at h10f
  refine step_bind_lsd (step_with_code (hcode 0x10f 4 _ (by decide) (by decide +kernel) (by decide +kernel)) h10f) (by sep_perm) ?_
  rw [show base + 0x10f#64 + BitVec.ofNat 64 4 = base + 0x113#64 by rw [BitVec.add_assoc]; rfl]
  let rb113 := rb10f.writeXmm .xmm1 vDummy1
  -- 0x113 (7B): movups [STDOUT + 0x28], xmm1
  obtain ⟨k0, k1, k2, k3, hAddr113, hCode113⟩ := rc_pc32_step_prep hreal
    { offset := 0x116, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 0x24 }
    0x113 7 [0x0f#8, 0x11#8, 0x0d#8] [] (stdoutGlobalAddr pl + 0x28#64)
  have h113 := step_movups_rip_mem128_xmm_lsd (cfg := runCfg) (pc := base + 0x113#64)
    (disp := (X86.Obj.word32OfBytesLE [k0, k1, k2, k3] 0).signExtend 64)
    (bs := [0x0f#8, 0x11#8, 0x0d#8, k0, k1, k2, k3]) (src := .xmm1) (rb := rb113) (vOld := vOld1)
    (hNoExt _) (by simp) (by simp) (decode_movups_rip_xmm1_lsd k0 k1 k2 k3)
  have hlen7k : ([0x0f#8, 0x11#8, 0x0d#8, k0, k1, k2, k3] : List (BitVec 8)).length = 7 := rfl
  have hXmm1 : rb113.readXmm .xmm1 = vDummy1 := rfl
  rw [hlen7k, hAddr113, hXmm1] at h113
  refine step_bind_lsd (step_with_code (by simpa using hCode113) h113) (by sep_perm) ?_
  rw [show base + 0x113#64 + BitVec.ofNat 64 7 = base + 0x11a#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x11a (7B): movups [STDOUT + 0x18], xmm0
  obtain ⟨l0, l1, l2, l3, hAddr11a, hCode11a⟩ := rc_pc32_step_prep hreal
    { offset := 0x11d, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 0x14 }
    0x11a 7 [0x0f#8, 0x11#8, 0x05#8] [] (stdoutGlobalAddr pl + 0x18#64)
  have h11a := step_movups_rip_mem128_xmm_lsd (cfg := runCfg) (pc := base + 0x11a#64)
    (disp := (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64)
    (bs := [0x0f#8, 0x11#8, 0x05#8, l0, l1, l2, l3]) (src := .xmm0) (rb := rb113) (vOld := vOld0)
    (hNoExt _) (by simp) (by simp) (decode_movups_rip_xmm0_lsd l0 l1 l2 l3)
  have hlen7l : ([0x0f#8, 0x11#8, 0x05#8, l0, l1, l2, l3] : List (BitVec 8)).length = 7 := rfl
  have hXmm0 : rb113.readXmm .xmm0 = vDummy0 := rfl
  rw [hlen7l, hAddr11a, hXmm0] at h11a
  refine step_bind_lsd (step_with_code (by simpa using hCode11a) h11a) (by sep_perm) ?_
  rw [show base + 0x11a#64 + BitVec.ofNat 64 7 = base + 0x121#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x121 (7B): inc qword ptr [STDOUT + 0x10] (`-1 -> 0`)
  obtain ⟨n0, n1, n2, n3, hAddr121, hCode121⟩ := rc_pc32_step_prep hreal
    { offset := 0x124, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 0xc }
    0x121 7 [0x48#8, 0xff#8, 0x05#8] [] (stdoutGlobalAddr pl + 0x10#64)
  have h121 := step_inc_rip_mem64_lsd (cfg := runCfg) (pc := base + 0x121#64)
    (disp := (X86.Obj.word32OfBytesLE [n0, n1, n2, n3] 0).signExtend 64)
    (v := 0xffffffffffffffff#64) (bs := [0x48#8, 0xff#8, 0x05#8, n0, n1, n2, n3]) (rb := rb113)
    (hNoExt _) (by simp) (by simp) (decode_inc_rip64_lsd n0 n1 n2 n3)
  have hlen7n : ([0x48#8, 0xff#8, 0x05#8, n0, n1, n2, n3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7n, hAddr121, show (0xffffffffffffffff#64 : BitVec 64) + 1#64 = 0#64 by decide] at h121
  refine step_bind_lsd (step_with_code (by simpa using hCode121) h121) (by sep_perm) ?_
  rw [show base + 0x121#64 + BitVec.ofNat 64 7 = base + 0x128#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((∃ₛ rf : RFlags, ⌜rf.df = rb113.rflags.df⌝ ∗
      X86.regsOwn (rb113.setRFlags rf) ∗ X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0#64) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rf128 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rf128.df = rb113.rflags.df⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hDf128Eq => ?_
  let rb128 := rb113.setRFlags rf128
  have hDf128 : rb128.rflags.df = false := by change rf128.df = false; rw [hDf128Eq]; exact hDf10b
  -- 0x128 (6B): dec dword ptr [STDOUT + 0xc] (`1 -> 0`, ZF = 1)
  obtain ⟨p0, p1, p2, p3, hAddr128, hCode128⟩ := rc_pc32_step_prep hreal
    { offset := 0x12a, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 8 }
    0x128 6 [0xff#8, 0x0d#8] [] (stdoutGlobalAddr pl + 0xc#64)
  have h128 := step_dec_rip_mem32_one_lsd (cfg := runCfg) (pc := base + 0x128#64)
    (disp := (X86.Obj.word32OfBytesLE [p0, p1, p2, p3] 0).signExtend 64)
    (bs := [0xff#8, 0x0d#8, p0, p1, p2, p3]) (rb := rb128)
    (hNoExt _) (by simp) (by simp) (decode_dec_rip32_lsd p0 p1 p2 p3)
  have hlen6p : ([0xff#8, 0x0d#8, p0, p1, p2, p3] : List (BitVec 8)).length = 6 := rfl
  rw [hlen6p, hAddr128] at h128
  refine step_bind_lsd (step_with_code (by simpa using hCode128) h128) (by sep_perm) ?_
  rw [show base + 0x128#64 + BitVec.ofNat 64 6 = base + 0x12e#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rb128.rflags.df⌝ ∗
      X86.regsOwn (rb128.setRFlags rf) ∗ X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 0#32) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rf12e => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rf12e.zf = true ∧ rf12e.df = rb128.rflags.df⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hZf12e, hDf12eEq⟩ => ?_
  let rb12e := rb128.setRFlags rf12e
  have hDf12e : rb12e.rflags.df = false := by change rf12e.df = false; rw [hDf12eEq]; exact hDf128
  -- 0x12e (2B): jne 0x148 (NOT taken)
  have h12e := step_jcc_rel (cfg := runCfg) (pc := base + 0x12e#64) (cc := .ne) (disp := 0x18#64)
    (bs := [0x75#8, 0x18#8]) (rb := rb12e) (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .ne rb12e.rflags = false by simp [evalCond, rb12e, X86Regs.setRFlags, hZf12e],
    ite_eq_right (by decide)] at h12e
  dsimp only [List.length] at h12e
  refine step_bind_lsd (step_with_code (hcode 0x12e 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h12e) (by sep_perm) ?_
  rw [show base + 0x12e#64 + BitVec.ofNat 64 2 = base + 0x130#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x130 (11B): mov qword ptr [STDOUT], 0
  obtain ⟨q0, q1, q2, q3, hAddr130, hCode130⟩ := rc_pc32_step_prep hreal
    { offset := 0x133, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -8 }
    0x130 11 [0x48#8, 0xc7#8, 0x05#8] [0x00#8, 0x00#8, 0x00#8, 0x00#8] (stdoutGlobalAddr pl)
    (by decide) (Or.inl rfl) (rc_notTlsPaired _ (by decide)) (by decide) (by decide) (by decide +kernel) (by decide) (Or.inr (by decide))
  have h130 := step_mov_rip_mem64_imm_w5 (cfg := runCfg) (pc := base + 0x130#64)
    (disp := (X86.Obj.word32OfBytesLE [q0, q1, q2, q3] 0).signExtend 64)
    (imm := 0#64) (oldVal := ownerOld)
    (bs := [0x48#8, 0xc7#8, 0x05#8, q0, q1, q2, q3, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb12e)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_imm0_lsd q0 q1 q2 q3)
  have hlen11q : ([0x48#8, 0xc7#8, 0x05#8, q0, q1, q2, q3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 11 := rfl
  rw [hlen11q, hAddr130] at h130
  refine step_bind_lsd (step_with_code (by simpa using hCode130) h130) (by sep_perm) ?_
  rw [show base + 0x130#64 + BitVec.ofNat 64 11 = base + 0x13b#64 by rw [BitVec.add_assoc]; rfl]
  -- 0x13b (2B): xor eax, eax
  have h13b := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x13b#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb12e) (hNoExt _) (by simp) (by simp) rfl
  refine step_bind_exists_lsd (hcode 0x13b 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h13b (by sep_perm) fun rb13d hAg13d => ?_
  dsimp only [List.length]; rw [show base + 0x13b#64 + BitVec.ofNat 64 2 = base + 0x13d#64 by rw [BitVec.add_assoc]; rfl]
  have hReg13d : ∀ r, rb13d.readReg64 r = (rb12e.writeReg64 .rax 0#64).readReg64 r :=
    fun r => (readReg64_of_agree0_lsd hAg13d r).symm
  have hDf13d : rb13d.rflags.df = false := by rw [← rflags_df_of_agree_af_lsd hAg13d]; exact hDf12e
  -- 0x13d (6B): xchg eax, [STDOUT + 8] (`1 -> 0`, `eax = 1`)
  obtain ⟨x0, x1, x2, x3, hAddr13d, hCode13d⟩ := rc_pc32_step_prep hreal
    { offset := 0x13f, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 4 }
    0x13d 6 [0x87#8, 0x05#8] [] (stdoutGlobalAddr pl + 8#64)
  have h13d := step_xchg_rip32_reg32_w5 (cfg := runCfg) (pc := base + 0x13d#64)
    (disp := (X86.Obj.word32OfBytesLE [x0, x1, x2, x3] 0).signExtend 64)
    (bs := [0x87#8, 0x05#8, x0, x1, x2, x3]) (r := .rax) (rb := rb13d) (oldVal := 1#32)
    (hNoExt _) (by simp) (by simp) (decode_xchg_rip32_eax_lsd x0 x1 x2 x3)
  have hlen6x : ([0x87#8, 0x05#8, x0, x1, x2, x3] : List (BitVec 8)).length = 6 := rfl
  rw [hlen6x, hAddr13d, show (rb13d.readReg64 .rax).truncate 32 = 0#32 by simp [hReg13d, readReg64_writeReg64_self]] at h13d
  refine step_bind_lsd (step_with_code (by simpa using hCode13d) h13d) (by sep_perm) ?_
  rw [show base + 0x13d#64 + BitVec.ofNat 64 6 = base + 0x143#64 by rw [BitVec.add_assoc]; rfl]
  let rb143 := rb13d.writeReg64 .rax ((1#32 : BitVec 32).zeroExtend 64)
  -- 0x143 (3B): cmp eax, 2 (`1 ≠ 2`)
  have h143 := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x143#64) (imm := 2#64)
    (bs := [0x83#8, 0xf8#8, 0x02#8]) (r := .rax) (rb := rb143)
    (hNoExt _) (by simp) (by simp) rfl
  dsimp only [List.length] at h143
  refine step_bind_lsd (step_with_code (hcode 0x143 3 _ (by decide) (by decide +kernel) (by decide +kernel)) h143) (by sep_perm) ?_
  rw [show base + 0x143#64 + BitVec.ofNat 64 3 = base + 0x146#64 by rw [BitVec.add_assoc]; rfl]
  let rf146 := (computeSub .D32 (((rb143.readReg64 .rax).truncate 32).zeroExtend 64) (2#64 &&& 0xffffffff#64) false rb143.rflags.df).2
  let rb146 := rb143.setRFlags rf146
  have hZf146 : rb146.rflags.zf = false := by
    change rf146.zf = false; simp [rf146, rb143, readReg64_writeReg64_self, computeSub, opSizeMask]
  have hDf146 : rb146.rflags.df = false := by
    change rf146.df = false; rw [show rf146.df = rb143.rflags.df by simp [rf146, computeSub]]; exact hDf13d
  -- 0x146 (2B): je 0x191 (NOT taken)
  have h146 := step_jcc_rel (cfg := runCfg) (pc := base + 0x146#64) (cc := .e) (disp := 0x49#64)
    (bs := [0x74#8, 0x49#8]) (rb := rb146) (hNoExt _) (by simp) (by simp) rfl
  rw [show evalCond .e rb146.rflags = false by simp [evalCond, hZf146], ite_eq_right (by decide)] at h146
  dsimp only [List.length] at h146
  refine step_bind_lsd (step_with_code (hcode 0x146 2 _ (by decide) (by decide +kernel) (by decide +kernel)) h146) (by sep_perm) ?_
  rw [show base + 0x146#64 + BitVec.ofNat 64 2 = base + 0x148#64 by rw [BitVec.add_assoc]; rfl]
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x148#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb146)
  refine X86.pure_sepConj_intro_left ⟨?_, hDf146, ?_⟩ (by sep_perm)
  · simp [rb146, rb143, hReg13d, rb12e, rb128, rb113, rb10f, readReg64_setRFlags,
      readReg64_writeReg64_of_ne]; rfl
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      (simp [rb146, rb143, hReg13d, rb12e, rb128, rb113, rb10f, readReg64_setRFlags,
        readReg64_writeReg64_of_ne]; rfl)

/-- Helper: warm-path post-`drop_glue` swap (`0x10b..0x148`) + epilogue for `rtCleanupClosure`. -/
public theorem rc_warm_swap_10b {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp : BitVec 64) (qSelf qMainAlt : Dfrac)
    (argPtr flagPtr tidFin mainAltVal cap bufPtr ownerOld : BitVec 64)
    (pad7 : List (BitVec 8))
    (PFlushPost PDropPost : X86.SepProp) (dropStackNeed : Nat)
    (rb0 rb10b : X86Regs) (retAddr : BitVec 64) (capStk : Nat)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice rtCleanupClosureAtom pl slice = true)
    (hPad7Len : pad7.length = 7)
    (h56 : 56 ≤ capStk) (hCapLe64 : capStk ≤ 2 ^ 64)
    (hRspGe56 : 56 ≤ (rb0.readReg64 .rsp).toNat)
    (hDropCap : dropStackNeed + 64 ≤ capStk)
    (hRspAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 56#64))
    (hRspGe8 : 8 ≤ (rb0.readReg64 .rsp - 56#64).toNat)
    (hRsp10b : rb10b.readReg64 .rsp = rb0.readReg64 .rsp - 56#64)
    (hRbp10b : rb10b.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hDf10b : rb10b.rflags.df = false) (hDf0 : rb0.rflags.df = false)
    (hCallee10b : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb10b.readReg64 r = rb0.readReg64 r)
    (hDrop : FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerFnSpec mainAltVal PFlushPost PDropPost dropStackNeed (some tp))) :
    let base := pl.atomAddr rtCleanupClosureAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    let rsp := rsp0 - 56#64
    let cap' := capStk - 56
    let tlsIdSlotAddr := tp + pl.symAddr threadCurrentIdSym
    X86.Reaches runCfg (base + 0x10b#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
       X86.regsOwn rb10b ∗ X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rbp - 0x30#64) .full 0#64 ∗ X86.ptsToU64 (rbp - 0x28#64) .full 1#64 ∗
       X86.ptsToU64 (rbp - 0x20#64) .full 0#64 ∗ X86.ptsTo (rbp - 0x18#64) .full [0#8] ∗
       X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 0x10#64) 7 ∗
       X86.ptsTo (rbp - 9#64) .full [0#8] ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
       X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
       X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
       X86.ptsToU64 (stdoutGlobalAddr pl) .full ownerOld ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32 ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 1#32 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0xffffffffffffffff#64 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full cap ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full bufPtr ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7 ∗
       X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
       PFlushPost)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 capStk ∗
        X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
        X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
        X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
        rtCleanupStdoutPost pl ∗ PDropPost) := by
  intro base rsp0 rbp rsp cap' tlsIdSlotAddr
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.ptsToUninit (rbp - 0x17#64) 7 ∗ _)) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo (rbp - 0x17#64) 7 fun stkPad7 hStkPad7Len => ?_
  obtain ⟨vDummy0, hDummy0Eq, hDummy0Lo, hDummy0Hi⟩ :=
    rc_ptsToU128_u64x2 (rbp - 0x30#64) .full 0#64 1#64
  obtain ⟨vDummy1, hDummy1Eq, hDummy1Bytes⟩ :=
    rc_ptsToU128_of_8_1_7 (rbp - 0x20#64) .full 0#64 0#8 stkPad7 hStkPad7Len
  obtain ⟨vOld0, hOld0Eq, _, _⟩ :=
    rc_ptsToU128_u64x2 (stdoutGlobalAddr pl + 0x18#64) .full cap bufPtr
  obtain ⟨vOld1, hOld1Eq, _⟩ :=
    rc_ptsToU128_of_8_1_7 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 0#8 pad7 hPad7Len
  rw [show rbp - 0x30#64 + 8#64 = rbp - 0x28#64 by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at hDummy0Eq
  rw [show rbp - 0x20#64 + 8#64 = rbp - 0x18#64 by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show rbp - 0x20#64 + 9#64 = rbp - 0x17#64 by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at hDummy1Eq
  rw [show stdoutGlobalAddr pl + 0x18#64 + 8#64 = stdoutGlobalAddr pl + 0x20#64 by rw [BitVec.add_assoc]; rfl] at hOld0Eq
  rw [show stdoutGlobalAddr pl + 0x28#64 + 8#64 = stdoutGlobalAddr pl + 0x30#64 by rw [BitVec.add_assoc]; rfl,
    show stdoutGlobalAddr pl + 0x28#64 + 9#64 = stdoutGlobalAddr pl + 0x31#64 by rw [BitVec.add_assoc]; rfl] at hOld1Eq
  let FUntouched : X86.SepProp :=
    ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
    X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
    X86.ptsToUninit (rbp - 0x10#64) 7 ∗ X86.ptsTo (rbp - 9#64) .full [0#8] ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
    X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
    X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) qMainAlt mainAltVal ∗
    X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗ PFlushPost
  have hCore := rc_warm_swap_10b_core (runCfg := runCfg) (pl := pl) (slice := slice)
    rbp ownerOld vDummy0 vDummy1 vOld0 vOld1 rb10b hNoExt hreal hRbp10b hDf10b
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (rbp - 0x30#64) .full 0#64 ∗ X86.ptsToU64 (rbp - 0x28#64) .full 1#64) ∗
           (X86.ptsToU64 (rbp - 0x20#64) .full 0#64 ∗ X86.ptsTo (rbp - 0x18#64) .full [0#8] ∗
            X86.ptsTo (rbp - 0x17#64) .full stkPad7) ∗
           (X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full cap ∗
            X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full bufPtr) ∗
           (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full pad7) ∗ _)) ?_
    rw [hDummy0Eq, hDummy1Eq, hOld0Eq, hOld1Eq]
    dsimp only [FUntouched]; sep_perm) (X86.Reaches.frame FUntouched hCore)) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0x148#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPc => ?_; subst hPc
  refine X86.Reaches.mono_pre (X86.pure_sepConj_elim_left fun _ =>
    X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rb146 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb146.readReg64 .rsp = rb10b.readReg64 .rsp ∧
          rb146.rflags.df = false ∧
          (∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb146.readReg64 r = rb10b.readReg64 r)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp146, hDf146, hCallee146'⟩ => ?_
  have hOut0 : X86.ptsToU128 (stdoutGlobalAddr pl + 0x18#64) .full vDummy0 =
      (X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full 1#64) := by
    rw [ptsToU128_iff_ptsToU64x2, hDummy0Lo, hDummy0Hi,
      show stdoutGlobalAddr pl + 0x18#64 + 8#64 = stdoutGlobalAddr pl + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  have hOut1 : X86.ptsToU128 (stdoutGlobalAddr pl + 0x28#64) .full vDummy1 =
      (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full stkPad7) := by
    have h := rc_ptsToU128_to_8_1_7 (stdoutGlobalAddr pl + 0x28#64) .full vDummy1 0#64 0#8 stkPad7
      hStkPad7Len hDummy1Bytes
    simpa [show stdoutGlobalAddr pl + 0x28#64 + 8#64 = stdoutGlobalAddr pl + 0x30#64 by rw [BitVec.add_assoc]; rfl,
      show stdoutGlobalAddr pl + 0x28#64 + 9#64 = stdoutGlobalAddr pl + 0x31#64 by rw [BitVec.add_assoc]; rfl] using h
  have hToUninit :
      (X86.ptsToU128 (rbp - 0x30#64) .full vDummy0 ∗
       X86.ptsToU128 (rbp - 0x20#64) .full vDummy1 ∗
       X86.ptsTo (rbp - 9#64) .full [0#8] ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full stkPad7) ⊢
      |==> (X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x28#64) 8 ∗
            X86.ptsToUninit (rbp - 0x20#64) 8 ∗ X86.ptsToUninit (rbp - 0x18#64) 1 ∗
            X86.ptsToUninit (rbp - 0x17#64) 7 ∗ X86.ptsToUninit (rbp - 9#64) 1 ∗
            X86.ptsToUninit (stdoutGlobalAddr pl + 0x31#64) 7) := by
    rw [← hDummy0Eq, ← hDummy1Eq]
    have u1 := ptsToU64_to_uninit_lsd (rbp - 0x30#64) 0#64
    have u2 := ptsToU64_to_uninit_lsd (rbp - 0x28#64) 1#64
    have u3 := ptsToU64_to_uninit_lsd (rbp - 0x20#64) 0#64
    have u4 : X86.ptsTo (rbp - 0x18#64) .full [0#8] ⊢ |==> X86.ptsToUninit (rbp - 0x18#64) 1 :=
      X86.ptsTo_to_uninit (addr := rbp - 0x18#64) (bs := [0#8])
    have u5 : X86.ptsTo (rbp - 0x17#64) .full stkPad7 ⊢ |==> X86.ptsToUninit (rbp - 0x17#64) 7 := by
      simpa [hStkPad7Len] using X86.ptsTo_to_uninit (addr := rbp - 0x17#64) (bs := stkPad7)
    have u6 : X86.ptsTo (rbp - 9#64) .full [0#8] ⊢ |==> X86.ptsToUninit (rbp - 9#64) 1 :=
      X86.ptsTo_to_uninit (addr := rbp - 9#64) (bs := [0#8])
    have u7 : X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full stkPad7 ⊢
        |==> X86.ptsToUninit (stdoutGlobalAddr pl + 0x31#64) 7 := by
      simpa [hStkPad7Len] using X86.ptsTo_to_uninit (addr := stdoutGlobalAddr pl + 0x31#64) (bs := stkPad7)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (rbp - 0x30#64) .full 0#64 ∗ X86.ptsToU64 (rbp - 0x28#64) .full 1#64 ∗
           X86.ptsToU64 (rbp - 0x20#64) .full 0#64 ∗ X86.ptsTo (rbp - 0x18#64) .full [0#8] ∗
           X86.ptsTo (rbp - 0x17#64) .full stkPad7 ∗ X86.ptsTo (rbp - 9#64) .full [0#8] ∗
           X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full stkPad7)) ?_
    exact bupd_sepConj_lsd u1 (bupd_sepConj_lsd u2 (bupd_sepConj_lsd u3
      (bupd_sepConj_lsd u4 (bupd_sepConj_lsd u5 (bupd_sepConj_lsd u6 u7)))))
  have hEpi := rc_epilogue_148 (runCfg := runCfg) (tls := some tp) (pl := pl) (slice := slice)
    (ctx := ctx) (rb0 := rb0) (rb148 := rb146) (retAddr := retAddr) (mainAltVal := mainAltVal)
    (qMainAlt := qMainAlt) (PDropPre := PFlushPost) (PDropPost := PDropPost)
    (PRest := X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [0#8] ∗
      X86.ptsToU64 tp qSelf tp ∗ X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
      X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
      X86.ptsToUninit (stdoutGlobalAddr pl + 0x31#64) 7 ∗
      stdoutLockInitFields (stdoutGlobalAddr pl) 0#64 1#64)
    (dropStackNeed := dropStackNeed) (cap := capStk)
    hNoExt hreal h56 hCapLe64 hRspGe56 (by omega)
    hRspAlign hRspGe8 (hRsp146.trans hRsp10b) hDf146 hDf0
    ((hCallee146' .r12 (by simp)).trans (hCallee10b .r12 (by simp)))
    ((hCallee146' .r13 (by simp)).trans (hCallee10b .r13 (by simp)))
    ((hCallee146' .r14 (by simp)).trans (hCallee10b .r14 (by simp)))
    ((hCallee146' .r15 (by simp)).trans (hCallee10b .r15 (by simp)))
    hDrop
  refine X86.Reaches.bupd_left ?_ (X86.Reaches.mono_post (fun pc' => ?_) hEpi)
  · rw [hOut0, hOut1]
    dsimp only [FUntouched, stdoutLockInitFields, rtCleanupStdoutPost, cap']
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU128 (rbp - 0x30#64) .full vDummy0 ∗
            X86.ptsToU128 (rbp - 0x20#64) .full vDummy1 ∗
            X86.ptsTo (rbp - 9#64) .full [0#8] ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full stkPad7) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hToUninit) ?_
    exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))
  · refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' =>
      X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
    dsimp only [rtCleanupStdoutPost, rsp0]; sep_perm


end VerifiedLibraries.RustStdX86
