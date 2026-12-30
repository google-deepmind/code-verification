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
import VerifiedLibraries.RustStdX86.Proofs.LangStartBase

/-!
# Stage 5 (`0x3e8..0x422`): `ARGC`/`ARGV`, `main`, Cleanup, & Exit for `lang_start_internal`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

public section

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ### Stage 5 (`0x3e8..0x422`): Store `ARGC`/`ARGV`, Call `main`, Cleanup, & `EXITING_THREAD_ID` -/

theorem ls_stage5_main_exit {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)} {rb5 : X86Regs}
    {rsp rbp mainVtable mainFnPtr argc argv mainData : BitVec 64}
    {qVtable : Dfrac} {exitCode32 : BitVec 32}
    {argc0 argv0 : BitVec 64} {cleanup0 cleanupFin : BitVec 32} {errnoAddr : BitVec 64}
    {P5 P6 P7 P8 : X86.SepProp} {cap' calleeStackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hDefOnce : pl.isUndefWeakTarget (.sym lsOnceCallSym false) = false)
    (hGotOnce : ctx ⊢ GotSlotFrozen pl (.sym lsOnceCallSym false))
    (hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hMain : FnSpecAt runCfg mainFnPtr ctx
      (langStartMainFnSpec mainData exitCode32
        (lsStage5Args pl argc argv ∗ P5)
        (lsStage5Args pl argc argv ∗ P6) calleeStackNeed tls))
    (hOnce : cleanup0 ≠ 0#32 →
      FnSpecAt runCfg (pl.symAddr lsOnceCallSym) ctx
        (lsOnceCallFnSpec pl (rbp - 0xe0#64) (rbp - 0x29#64)
          (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗ P6)
          (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗ P7)
          calleeStackNeed tls))
    (hCleanupZero : cleanup0 = 0#32 → cleanupFin = 0#32 ∧ (P6 ⊢ P7))
    (hErrno : FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
      (lsErrnoLocFnSpec errnoAddr P7 P8 calleeStackNeed tls))
    (hRsp : rb5.readReg64 .rsp = rsp) (hRbp : rb5.readReg64 .rbp = rbp)
    (hRbx : rb5.readReg64 .rbx = mainVtable) (hR12 : rb5.readReg64 .r12 = argc)
    (hR14 : rb5.readReg64 .r14 = mainData) (hR15 : rb5.readReg64 .r15 = argv)
    (hDf : rb5.rflags.df = false) (hAlign : X86.rspAligned16 rsp)
    (hRspGe : 8 ≤ rsp.toNat) (hCap : calleeStackNeed + 8 ≤ cap') :
    let base := pl.atomAddr langStartInternalAtom.id
    X86.Reaches runCfg (base + 0x3e8#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb5 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsToUninit (rbp - 0x29#64) 1 ∗
       X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
       X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc0 ∗
       X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv0 ∗
       X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
       X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64 ∗ P5)
      (fun pc' =>
        ⌜pc' = base + 0x422#64⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜rbOut.readReg64 .rsp = rsp ∧ rbOut.readReg64 .rbp = rbp ∧
           rbOut.readReg64 .rax = exitCode32.signExtend 64 ∧ rbOut.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
          X86.regsOwn rbOut ∗ X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsToUninit (rbp - 0x29#64) 1 ∗
          X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
          X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
          X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
          X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
          X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full errnoAddr ∗ P8) := by
  intro base
  -- 0x3e8 (7B): mov [ARGC_0], r12
  obtain ⟨a0, a1, a2, a3, hAddr3eb, hCode3e8⟩ := ls_pc32_step_prep hreal
    { offset := 0x3eb, kind := .pc32, target := .atom lsArgcAtomId 0, addend := -4 }
    0x3e8 7 [0x4c#8, 0x89#8, 0x25#8] [] (pl.atomAddr lsArgcAtomId)
  have h3e8 := step_mov_rip_mem64_reg64_ls (cfg := runCfg) (pc := base + 0x3e8#64)
    (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
    (bs := [0x4c#8, 0x89#8, 0x25#8, a0, a1, a2, a3]) (src := .r12) (rb := rb5) (oldVal := argc0)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_r12 a0 a1 a2 a3)
  have hlen7a : ([0x4c#8, 0x89#8, 0x25#8, a0, a1, a2, a3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7a, hAddr3eb, hR12] at h3e8
  refine ls_bind (step_with_code (by simpa using hCode3e8) h3e8) (by sep_perm) ?_
  rw [show base + 0x3e8#64 + BitVec.ofNat 64 7 = base + 0x3ef#64 by bv_omega]
  -- 0x3ef (7B): mov [ARGV_0], r15
  obtain ⟨v0, v1, v2, v3, hAddr3f2, hCode3ef⟩ := ls_pc32_step_prep hreal
    { offset := 0x3f2, kind := .pc32, target := .atom lsArgvAtomId 0, addend := -4 }
    0x3ef 7 [0x4c#8, 0x89#8, 0x3d#8] [] (pl.atomAddr lsArgvAtomId)
  have h3ef := step_mov_rip_mem64_reg64_ls (cfg := runCfg) (pc := base + 0x3ef#64)
    (disp := (X86.Obj.word32OfBytesLE [v0, v1, v2, v3] 0).signExtend 64)
    (bs := [0x4c#8, 0x89#8, 0x3d#8, v0, v1, v2, v3]) (src := .r15) (rb := rb5) (oldVal := argv0)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_r15 v0 v1 v2 v3)
  have hlen7v : ([0x4c#8, 0x89#8, 0x3d#8, v0, v1, v2, v3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7v, hAddr3f2, hR15] at h3ef
  refine ls_bind (step_with_code (by simpa using hCode3ef) h3ef) (by sep_perm) ?_
  rw [show base + 0x3ef#64 + BitVec.ofNat 64 7 = base + 0x3f6#64 by bv_omega]
  -- 0x3f6 (3B): mov rdi, r14
  have h3f6 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x3f6#64)
    (bs := [0x4c#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .r14) (rb := rb5)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hR14] at h3f6
  refine ls_bind (step_with_code (ls_noReloc hreal 0x3f6 3 _ (by decide) (by decide)) h3f6)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x3f6#64 + BitVec.ofNat 64 3 = base + 0x3f9#64 by bv_omega]
  let rb3f9 := rb5.writeReg64 .rdi mainData
  have hRsp3f9 : rb3f9.readReg64 .rsp = rsp := by simp [rb3f9, readReg64_writeReg64_of_ne, hRsp]
  have hRbp3f9 : rb3f9.readReg64 .rbp = rbp := by simp [rb3f9, readReg64_writeReg64_of_ne, hRbp]
  have hRbx3f9 : rb3f9.readReg64 .rbx = mainVtable := by simp [rb3f9, readReg64_writeReg64_of_ne, hRbx]
  have hRdi3f9 : rb3f9.readReg64 .rdi = mainData := readReg64_writeReg64_self _ _ _
  -- 0x3f9 (3B): call QWORD [rbx + 0x28] -> mainFnPtr(mainData)
  let mainFramedSpec := (langStartMainFnSpec mainData exitCode32
    (lsStage5Args pl argc argv ∗ P5) (lsStage5Args pl argc argv ∗ P6) calleeStackNeed tls).withFrame
    (X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr)
  have hMainFramed : FnSpecAt runCfg mainFnPtr ctx mainFramedSpec :=
    FnSpec.frame (X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr) hMain
  have hCallMain := cert_call_ind_mem (runCfg := runCfg) (pc := base + 0x3f9#64)
    (eff := mainVtable + 0x28#64) (addr := baseDispAddr .rbx 0x28#64)
    (dq := qVtable) (memBs := AsmCore.leBytes64 mainFnPtr)
    (bs := [0xff#8, 0x53#8, 0x28#8]) (ctx := ctx) (fnSpec := mainFramedSpec)
    (rb := rb3f9) (cap := cap')
    (hNoExt _) (by decide) (by decide) (by decide)
    rfl
    (fun s _ hrb => by
      have hrbx : s.readReg64 .rbx = mainVtable := by
        change (X86Regs.ofState s).readReg64 .rbx = mainVtable; rw [hrb]; exact hRbx3f9
      simp only [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, Bool.false_eq_true,
        ↓reduceIte, BitVec.add_zero]
      exact congrArg (· + 0x28#64) hrbx)
    rsp_not_mem_sysv6_argLocs (by rw [hRsp3f9]; exact hAlign) (by rw [hRsp3f9]; exact hRspGe) hDf hCap
    (by rw [word64OfBytesLE_leBytes64]; exact hMainFramed)
  have hPreMain :
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb3f9 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
       (lsStage5Args pl argc argv ∗ P5)) ⊢
      (X86.codeAt (base + 0x3f9#64) [0xff#8, 0x53#8, 0x28#8] ∗ ctx ∗ tlsRes mainFramedSpec.tls ∗
       x86V4Arch.ditInv mainFramedSpec.lm ∗ X86.regsOwn rb3f9 ∗
       X86.stackBytes (rb3f9.readReg64 .rsp) cap' ∗
       X86.ptsTo (mainVtable + 0x28#64) qVtable (AsmCore.leBytes64 mainFnPtr) ∗
       (X86.ptsTo (mainVtable + 0x28#64) qVtable (AsmCore.leBytes64 mainFnPtr) -∗
         mainFramedSpec.spec.pre (readCallConvArgs mainFramedSpec.cc rb3f9))) ∗
      (X86.codeAt base slice ∗ ctx) := by
    dsimp only [mainFramedSpec, FnSpec.withFrame, langStartMainFnSpec]
    rw [Helpers.readCallConvArgs_sysv6, hRsp3f9]
    dsimp only [langStartMainFnSpec]
    have hWand : (lsStage5Args pl argc argv ∗ P5) ⊢
        (X86.ptsTo (mainVtable + 0x28#64) qVtable (AsmCore.leBytes64 mainFnPtr) -∗
          ((⌜rb3f9.readReg64 .rdi = mainData⌝ ∗ (lsStage5Args pl argc argv ∗ P5)) ∗
            X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr)) := by
      refine X86.sepImp_intro ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hRdi3f9 X86.Entails.rfl)) ?_
      change ((⌜rb3f9.readReg64 .rdi = mainData⌝ ∗ (lsStage5Args pl argc argv ∗ P5)) ∗
        X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr) ⊢ _
      exact X86.Entails.rfl
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ (ctx ∗ ctx) ∗
           (tlsRes tls ∗ x86V4Arch.ditInv default ∗ X86.regsOwn rb3f9 ∗ X86.stackBytes rsp cap' ∗
            X86.ptsTo (mainVtable + 0x28#64) qVtable (AsmCore.leBytes64 mainFnPtr) ∗
            (lsStage5Args pl argc argv ∗ P5)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (by sep_perm :
      X86.codeAt base slice ⊢ X86.codeAt base slice ∗ X86.codeAt base slice)
      (X86.sepConj_mono_left _ (ls_noReloc hreal 0x3f9 3 [0xff#8, 0x53#8, 0x28#8] (by decide) (by decide))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWand))))))) (by sep_perm)
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
      X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
      X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64)
    (by
      refine X86.Entails.trans (by dsimp only [lsStage5Args]; sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rb3f9 ∗ X86.stackBytes rsp cap' ∗
              X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
              (lsStage5Args pl argc argv ∗ P5)) ∗
             (tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
              X86.ptsToUninit (rbp - 0x29#64) 1 ∗
              X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
              X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64))) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hPreMain) (by sep_perm))
    hCallMain fun rb3fc => ?_
  dsimp only [List.length, mainFramedSpec, FnSpec.withFrame, langStartMainFnSpec, lsStage5Args]
  rw [show base + 0x3f9#64 + BitVec.ofNat 64 3 = base + 0x3fc#64 by bv_omega,
    hRsp3f9, Helpers.readCallConvRets_sysv6]
  dsimp only [langStartMainFnSpec]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb3fc.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb3f9.writeReg64 .rsp (rsp - 8#64)) rb3fc⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp3fc, hPres3fc⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜(rb3fc.readReg64 .rax).truncate 32 = exitCode32⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hExit32 => ?_
  have hDf3fc : rb3fc.rflags.df = false := sysv_df_eq hPres3fc hDf
  have hRbp3fc : rb3fc.readReg64 .rbp = rbp := by
    have := sysv_reg_eq hPres3fc .rbp; simpa [hRbp3f9] using this
  -- 0x3fc (3B): movsxd rbx, eax
  have h3fc := step_movsxd_reg64_reg32 (cfg := runCfg) (pc := base + 0x3fc#64)
    (bs := [0x48#8, 0x63#8, 0xd8#8]) (dst := .rbx) (src := .rax) (rb := rb3fc)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hExit32] at h3fc
  refine ls_bind (step_with_code (ls_noReloc hreal 0x3fc 3 _ (by decide) (by decide)) h3fc)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x3fc#64 + BitVec.ofNat 64 3 = base + 0x3ff#64 by bv_omega]
  let rb3ff := rb3fc.writeReg64 .rbx (exitCode32.signExtend 64)
  -- 0x3ff (6B): mov eax, DWORD [CLEANUP]
  obtain ⟨c0, c1, c2, c3, hAddr401, hCode3ff⟩ := ls_pc32_step_prep hreal
    { offset := 0x401, kind := .pc32, target := .atom lsCleanupAtomId 0, addend := -4 }
    0x3ff 6 [0x8b#8, 0x05#8] [] (pl.atomAddr lsCleanupAtomId)
  have h3ff := step_mov_reg32_rip_mem32 (cfg := runCfg) (pc := base + 0x3ff#64)
    (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
    (bs := [0x8b#8, 0x05#8, c0, c1, c2, c3]) (dst := .rax) (rb := rb3ff) (q := .full) (v := cleanup0)
    (hNoExt _) (by simp) (by simp) (decode_mov_eax_rip32 c0 c1 c2 c3)
  have hlen6c : ([0x8b#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length = 6 := rfl
  rw [hlen6c, hAddr401] at h3ff
  refine ls_bind (step_with_code (by simpa using hCode3ff) h3ff) (by sep_perm) ?_
  rw [show base + 0x3ff#64 + BitVec.ofNat 64 6 = base + 0x405#64 by bv_omega]
  let rb405 := rb3ff.writeReg64 .rax (cleanup0.zeroExtend 64)
  -- 0x405 (2B): test eax, eax
  have h405 := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 0x405#64)
    (bs := [0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb405)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (ls_noReloc hreal 0x405 2 _ (by decide) (by decide))
    h405 (by sep_perm) fun rb407 hAg407 => ?_
  dsimp only [List.length]; rw [show base + 0x405#64 + BitVec.ofNat 64 2 = base + 0x407#64 by bv_omega]
  have hReg407 : ∀ r : Reg64, rb407.readReg64 r = rb405.readReg64 r := fun r =>
    (readReg64_of_agree0 hAg407 r).symm
  have hDf407 : rb407.rflags.df = false := by
    have := rflags_df_of_agree_af hAg407; rw [← this]; exact hDf3fc
  have hEax405 : (rb405.readReg64 .rax).truncate 32 = cleanup0 := by
    rw [show rb405.readReg64 .rax = cleanup0.zeroExtend 64 from readReg64_writeReg64_self _ _ _]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.setWidth 64 cleanup0)).getLsbD i = cleanup0.getLsbD i
    simp [hi]
  have hZf407 : rb407.rflags.zf = decide (cleanup0 = 0#32) := by
    have h1 := rflags_zf_of_agree_af hAg407
    rw [← h1]
    dsimp only [X86Regs.setRFlags, computeLogicFlags, opSizeMask]
    rw [hEax405, BitVec.and_self]
    by_cases h0 : cleanup0 = 0#32
    · rw [h0]; rfl
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro heq; apply h0
      have := congrArg (BitVec.truncate 32) heq
      rw [bv64_and_mask32_trunc_ls] at this
      have htr : (cleanup0.zeroExtend 64).truncate 32 = cleanup0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 32 (BitVec.setWidth 64 cleanup0)).getLsbD i = _; simp [hi]
      rwa [htr] at this
  -- Shared merge from 0x409 to 0x422
  have hAt409 : ∀ (rb409 : X86Regs),
      rb409.readReg64 .rsp = rsp → rb409.readReg64 .rbp = rbp →
      rb409.readReg64 .rbx = exitCode32.signExtend 64 → rb409.rflags.df = false →
      X86.Reaches runCfg (base + 0x409#64)
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
         X86.regsOwn rb409 ∗ X86.stackBytes rsp cap' ∗
         X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
         X86.ptsToUninit (rbp - 0x29#64) 1 ∗
         X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
         X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
         X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
         X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64 ∗ P7)
        (fun pc' =>
          ⌜pc' = base + 0x422#64⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜rbOut.readReg64 .rsp = rsp ∧ rbOut.readReg64 .rbp = rbp ∧
             rbOut.readReg64 .rax = exitCode32.signExtend 64 ∧ rbOut.rflags.df = false⌝ ∗
            X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
            X86.regsOwn rbOut ∗ X86.stackBytes rsp cap' ∗
            X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
            X86.ptsToUninit (rbp - 0x29#64) 1 ∗
            X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
            X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
            X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
            X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
            X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full errnoAddr ∗ P8) := by
    intro rb409 hRsp409 hRbp409 hRbx409 hDf409
    -- 0x409 (6B): call [GOT(__errno_location)] (reloc at +0x40b)
    have hCallErr := step_got_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
      (r := { offset := 0x40b, kind := .gotpcrel, target := .sym "__errno_location" false, addend := -4 })
      (off := 0x409) (fnSpec := lsErrnoLocFnSpec errnoAddr P7 P8 calleeStackNeed tls)
      (rb := rb409) (cap := cap')
      hNoExt hreal (by decide) rfl (notTlsPaired_of_bool (by decide)) (gotClear_of_bool (by decide))
      rfl (by decide) rfl hDefErrno (by decide) hGotErrno rsp_not_mem_sysv6_argLocs
      (by rw [hRsp409]; exact hAlign) (by rw [hRsp409]; exact hRspGe) hDf409 hCap
      (by simp [LinkPlacement.codeTargetBase, hDefErrno, LinkPlacement.targetBase]; exact hErrno)
    refine step_call_bind_frame_ls
      (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
        X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
        X86.ptsToUninit (rbp - 0x29#64) 1 ∗
        X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
        X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
        X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
        X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
        X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64)
      (by rw [hRsp409]; dsimp only [lsErrnoLocFnSpec]; sep_perm)
      hCallErr fun rb40f => ?_
    dsimp only [lsErrnoLocFnSpec]
    rw [show base + BitVec.ofNat 64 (0x409 + 6) = base + 0x40f#64 by bv_omega,
      hRsp409, Helpers.readCallConvRets_sysv6]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb40f.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb409.writeReg64 .rsp (rsp - 8#64)) rb40f⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp40f, hPres40f⟩ => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb40f.readReg64 .rax)] = [Val.int .w64 errnoAddr]⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hErrRet => ?_
    have hRax40f : rb40f.readReg64 .rax = errnoAddr := by injection hErrRet with h1; injection h1
    have hDf40f : rb40f.rflags.df = false := sysv_df_eq hPres40f hDf409
    have hRbp40f : rb40f.readReg64 .rbp = rbp := by
      have := sysv_reg_eq hPres40f .rbp; simpa [hRbp409] using this
    have hRbx40f : rb40f.readReg64 .rbx = exitCode32.signExtend 64 := by
      have := sysv_reg_eq hPres40f .rbx; simpa [hRbx409] using this
    -- 0x40f (3B): mov rcx, rax
    have h40f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x40f#64)
      (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rb40f)
      (hNoExt _) (by decide) (by decide) (by decide)
    rw [hRax40f] at h40f
    refine ls_bind (step_with_code (ls_noReloc hreal 0x40f 3 _ (by decide) (by decide)) h40f)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [show base + 0x40f#64 + BitVec.ofNat 64 3 = base + 0x412#64 by bv_omega]
    let rb412 := rb40f.writeReg64 .rcx errnoAddr
    -- 0x412 (2B): xor eax, eax
    have h412 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x412#64)
      (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb412)
      (hNoExt _) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure (ls_noReloc hreal 0x412 2 _ (by decide) (by decide))
      h412 (by sep_perm) fun rb414 hAg414 => ?_
    dsimp only [List.length]; rw [show base + 0x412#64 + BitVec.ofNat 64 2 = base + 0x414#64 by bv_omega]
    have hReg414 : ∀ r : Reg64, rb414.readReg64 r = (rb412.writeReg64 .rax 0#64).readReg64 r := fun r =>
      (readReg64_of_agree0 hAg414 r).symm
    have hDf414 : rb414.rflags.df = false := by
      have := rflags_df_of_agree_af hAg414; rw [← this]; exact hDf40f
    have hRax414 : rb414.readReg64 .rax = 0#64 := by simp [hReg414, readReg64_writeReg64_self]
    have hRcx414 : rb414.readReg64 .rcx = errnoAddr := by
      simp [hReg414, rb412, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    -- 0x414 (9B): lock cmpxchg [EXITING_THREAD_ID], rcx (reloc at +0x419)
    obtain ⟨e0, e1, e2, e3, hAddr419, hCode414⟩ := ls_pc32_step_prep hreal
      { offset := 0x419, kind := .pc32, target := .atom lsExitingTidAtomId 0, addend := -4 }
      0x414 9 [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x0d#8] [] (pl.atomAddr lsExitingTidAtomId)
    have h414 := step_lock_cmpxchg_rip64_eq (cfg := runCfg) (pc := base + 0x414#64)
      (disp := (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64)
      (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x0d#8, e0, e1, e2, e3]) (src := .rcx) (rb := rb414)
      (oldVal := 0#64) (hNoExt _) (by simp) (by simp) (decode_lock_cmpxchg_rip_rcx e0 e1 e2 e3) hRax414
    have hlen9e : ([0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x0d#8, e0, e1, e2, e3] : List (BitVec 8)).length = 9 := rfl
    rw [hlen9e, hAddr419, hRcx414] at h414
    refine ls_bind (step_with_code (by simpa using hCode414) h414) (by sep_perm) ?_
    rw [show base + 0x414#64 + BitVec.ofNat 64 9 = base + 0x41d#64 by bv_omega]
    let rf41d := (computeSub .Q64 0#64 0#64 false rb414.rflags.df).2
    let rb41d := rb414.setRFlags rf41d
    -- 0x41d (2B): jne 0x434 (not taken since cmpxchg succeeded -> zf = true)
    have h41d := step_jcc_rel (cfg := runCfg) (pc := base + 0x41d#64) (cc := .ne) (disp := 0x15#64)
      (bs := [0x75#8, 0x15#8]) (rb := rb41d) (hNoExt _) (by decide) (by decide) (by decide)
    have hNe41d : evalCond .ne rb41d.rflags = false := by
      simp only [evalCond, rb41d, rf41d, X86Regs.setRFlags, computeSub, opSizeMask]; rfl
    refine ls_bind (step_with_code (ls_noReloc hreal 0x41d 2 _ (by decide) (by decide)) h41d)
      (by sep_perm) ?_
    rw [hNe41d, ite_eq_right (by decide)]; dsimp only [List.length]
    rw [show base + 0x41d#64 + BitVec.ofNat 64 2 = base + 0x41f#64 by bv_omega]
    -- 0x41f (3B): mov rax, rbx
    have h41f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x41f#64)
      (bs := [0x48#8, 0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx) (rb := rb41d)
      (hNoExt _) (by decide) (by decide) (by decide)
    have hRbx41d : rb41d.readReg64 .rbx = exitCode32.signExtend 64 := by
      simp [rb41d, readReg64_setRFlags, hReg414, rb412, readReg64_writeReg64_of_ne, hRbx40f]
    rw [hRbx41d] at h41f
    refine ls_bind (step_with_code (ls_noReloc hreal 0x41f 3 _ (by decide) (by decide)) h41f)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [show base + 0x41f#64 + BitVec.ofNat 64 3 = base + 0x422#64 by bv_omega]
    let rb422 := rb41d.writeReg64 .rax (exitCode32.signExtend 64)
    refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x422#64) _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb422)
    refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
    refine ⟨by simp [rb422, rb41d, readReg64_setRFlags, hReg414, rb412, readReg64_writeReg64_of_ne, hRsp40f],
      by simp [rb422, rb41d, readReg64_setRFlags, hReg414, rb412, readReg64_writeReg64_of_ne, hRbp40f],
      readReg64_writeReg64_self _ _ _,
      by change rf41d.df = false; exact hDf414⟩
  -- 0x407 (2B): jne 0x44e (last byte 0x408 overlaps GOT window of call __errno_location at 0x40b)
  have h407 := step_jcc_rel (cfg := runCfg) (pc := base + 0x407#64) (cc := .ne) (disp := 0x45#64)
    (bs := [0x75#8, 0x45#8]) (rb := rb407) (hNoExt _) (by decide) (by decide) (by decide)
  have hCode407 := ls_noReloc_before_got_call hreal 0x407 2 [0x75#8, 0x45#8]
    { offset := 0x40b, kind := .gotpcrel, target := .sym "__errno_location" false, addend := -4 }
  refine ls_bind (step_with_code hCode407 h407) (by sep_perm) ?_
  dsimp only [List.length]
  by_cases hClean0 : cleanup0 = 0#32
  · -- cleanup0 = 0: jne NOT taken -> fall through directly to 0x409
    have hNeF : evalCond .ne rb407.rflags = false := by simp [evalCond, hZf407, hClean0]
    rw [hNeF, ite_eq_right (by decide), show base + 0x407#64 + BitVec.ofNat 64 2 = base + 0x409#64 by bv_omega]
    obtain ⟨hCF, hP67⟩ := hCleanupZero hClean0
    rw [hClean0, ← hCF]
    exact X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (P6 ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hP67) (by sep_perm)))
      (hAt409 rb407
      (by simp [hReg407, rb405, rb3ff, readReg64_writeReg64_of_ne, hRsp3fc])
      (by simp [hReg407, rb405, rb3ff, readReg64_writeReg64_of_ne, hRbp3fc])
      (by simp [hReg407, rb405, rb3ff, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      hDf407)
  · -- cleanup0 ≠ 0: jne TAKEN -> run Once::call at 0x44e..0x483, jmp back to 0x409
    have hNeT : evalCond .ne rb407.rflags = true := by simp [evalCond, hZf407, hClean0]
    rw [hNeT, ite_eq_left rfl,
      show base + 0x407#64 + BitVec.ofNat 64 2 + 0x45#64 = base + 0x44e#64 by bv_omega]
    have hRbp407 : rb407.readReg64 .rbp = rbp := by
      simp [hReg407, rb405, rb3ff, readReg64_writeReg64_of_ne, hRbp3fc]
    -- 0x44e (4B): mov BYTE [rbp - 0x29], 1
    have h44e := step_mov_mem8_imm_uninit (cfg := runCfg) (pc := base + 0x44e#64)
      (disp := (-0x29 : BitVec 64)) (imm := 1#64) (bs := [0xc6#8, 0x45#8, 0xd7#8, 0x01#8])
      (base := .rbp) (rb := rb407) (hNoExt _) (by decide) (by decide) (by decide)
    rw [hRbp407, show rbp + (-0x29 : BitVec 64) = rbp - 0x29#64 by bv_omega,
      show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at h44e
    refine ls_bind (step_with_code (ls_noReloc hreal 0x44e 4 _ (by decide) (by decide)) h44e)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [show base + 0x44e#64 + BitVec.ofNat 64 4 = base + 0x452#64 by bv_omega]
    -- 0x452 (4B): lea rax, [rbp - 0x29]
    have h452 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x452#64)
      (disp := (-0x29 : BitVec 64)) (bs := [0x48#8, 0x8d#8, 0x45#8, 0xd7#8])
      (dst := .rax) (base := .rbp) (rb := rb407) (hNoExt _) (by decide) (by decide) (by decide)
    rw [hRbp407, show rbp + (-0x29 : BitVec 64) = rbp - 0x29#64 by bv_omega] at h452
    refine ls_bind (step_with_code (ls_noReloc hreal 0x452 4 _ (by decide) (by decide)) h452)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [show base + 0x452#64 + BitVec.ofNat 64 4 = base + 0x456#64 by bv_omega]
    let rb456 := rb407.writeReg64 .rax (rbp - 0x29#64)
    have hSplit152 : X86.ptsToUninit (rbp - 0xe0#64) 152 =
        X86.ptsToUninit (rbp - 0xe0#64) 8 ∗ X86.ptsToUninit (rbp - 0xd8#64) 144 := by
      have h := X86.ptsToUninit_add (addr := rbp - 0xe0#64) (n := 8) (m := 144) le152_pow64_ls
      rw [show rbp - 0xe0#64 + BitVec.ofNat 64 8 = rbp - 0xd8#64 by bv_omega] at h; exact h
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp - 0xe0#64) 152 ∗ _))
        (X86.sepConj_mono_left _ (X86.Entails.of_eq hSplit152))) ?_
    -- 0x456 (7B): mov QWORD [rbp - 0xe0], rax
    have h456 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x456#64)
      (disp := (-0xe0 : BitVec 64)) (bs := [0x48#8, 0x89#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
      (base := .rbp) (src := .rax) (rb := rb456) (hNoExt _) (by decide) (by decide) (by decide)
    have hRbp456 : rb456.readReg64 .rbp = rbp := by simp [rb456, readReg64_writeReg64_of_ne, hRbp407]
    rw [hRbp456, show rb456.readReg64 .rax = rbp - 0x29#64 from readReg64_writeReg64_self _ _ _,
      show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 by bv_omega] at h456
    refine ls_bind (step_with_code (ls_noReloc hreal 0x456 7 _ (by decide) (by decide)) h456)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [show base + 0x456#64 + BitVec.ofNat 64 7 = base + 0x45d#64 by bv_omega]
    -- 0x45d (7B): lea rdi, [CLEANUP]
    obtain ⟨d0, d1, d2, d3, hAddr460, hCode45d⟩ := ls_pc32_step_prep hreal
      { offset := 0x460, kind := .pc32, target := .atom lsCleanupAtomId 0, addend := -4 }
      0x45d 7 [0x48#8, 0x8d#8, 0x3d#8] [] (pl.atomAddr lsCleanupAtomId)
    have h45d := step_lea_rip (cfg := runCfg) (pc := base + 0x45d#64)
      (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, d0, d1, d2, d3]) (dst := .rdi) (rb := rb456)
      (hNoExt _) (by simp) (by simp) (decode_lea_rdi_rip d0 d1 d2 d3)
    have hlen7d : ([0x48#8, 0x8d#8, 0x3d#8, d0, d1, d2, d3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7d, hAddr460] at h45d
    refine ls_bind (step_with_code (by simpa using hCode45d) h45d) (by sep_perm) ?_
    rw [show base + 0x45d#64 + BitVec.ofNat 64 7 = base + 0x464#64 by bv_omega]
    let rb464 := rb456.writeReg64 .rdi (pl.atomAddr lsCleanupAtomId)
    -- 0x464 (7B): lea rcx, [anon_10]
    obtain ⟨f0, f1, f2, f3, hAddr467, hCode464⟩ := ls_pc32_step_prep hreal
      { offset := 0x467, kind := .pc32, target := .atom lsCleanupFnAnonAtomId 0, addend := -4 }
      0x464 7 [0x48#8, 0x8d#8, 0x0d#8] [] (pl.atomAddr lsCleanupFnAnonAtomId)
    have h464 := step_lea_rip (cfg := runCfg) (pc := base + 0x464#64)
      (disp := (X86.Obj.word32OfBytesLE [f0, f1, f2, f3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x0d#8, f0, f1, f2, f3]) (dst := .rcx) (rb := rb464)
      (hNoExt _) (by simp) (by simp) (decode_lea_rcx_rip f0 f1 f2 f3)
    have hlen7f : ([0x48#8, 0x8d#8, 0x0d#8, f0, f1, f2, f3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7f, hAddr467] at h464
    refine ls_bind (step_with_code (by simpa using hCode464) h464) (by sep_perm) ?_
    rw [show base + 0x464#64 + BitVec.ofNat 64 7 = base + 0x46b#64 by bv_omega]
    let rb46b := rb464.writeReg64 .rcx (pl.atomAddr lsCleanupFnAnonAtomId)
    -- 0x46b (7B): lea r8, [anon_343]
    obtain ⟨g0, g1, g2, g3, hAddr46e, hCode46b⟩ := ls_pc32_step_prep hreal
      { offset := 0x46e, kind := .pc32, target := .atom lsCleanupLocAnonAtomId 0, addend := -4 }
      0x46b 7 [0x4c#8, 0x8d#8, 0x05#8] [] (pl.atomAddr lsCleanupLocAnonAtomId)
    have h46b := step_lea_rip (cfg := runCfg) (pc := base + 0x46b#64)
      (disp := (X86.Obj.word32OfBytesLE [g0, g1, g2, g3] 0).signExtend 64)
      (bs := [0x4c#8, 0x8d#8, 0x05#8, g0, g1, g2, g3]) (dst := .r8) (rb := rb46b)
      (hNoExt _) (by simp) (by simp) (decode_lea_r8_rip g0 g1 g2 g3)
    have hlen7g : ([0x4c#8, 0x8d#8, 0x05#8, g0, g1, g2, g3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7g, hAddr46e] at h46b
    refine ls_bind (step_with_code (by simpa using hCode46b) h46b) (by sep_perm) ?_
    rw [show base + 0x46b#64 + BitVec.ofNat 64 7 = base + 0x472#64 by bv_omega]
    let rb472 := rb46b.writeReg64 .r8 (pl.atomAddr lsCleanupLocAnonAtomId)
    -- 0x472 (7B): lea rdx, [rbp - 0xe0]
    have h472 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x472#64)
      (disp := (-0xe0 : BitVec 64)) (bs := [0x48#8, 0x8d#8, 0x95#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
      (dst := .rdx) (base := .rbp) (rb := rb472) (hNoExt _) (by decide) (by decide) (by decide)
    have hRbp472 : rb472.readReg64 .rbp = rbp := by
      simp [rb472, rb46b, rb464, readReg64_writeReg64_of_ne, hRbp456]
    rw [hRbp472, show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 by bv_omega] at h472
    refine ls_bind (step_with_code (ls_noReloc hreal 0x472 7 _ (by decide) (by decide)) h472)
      (by sep_perm) ?_
    dsimp only [List.length]; rw [show base + 0x472#64 + BitVec.ofNat 64 7 = base + 0x479#64 by bv_omega]
    let rb479 := rb472.writeReg64 .rdx (rbp - 0xe0#64)
    -- 0x479 (2B): xor esi, esi (before call [GOT(Once::call)] at 0x47b, reloc at 0x47d)
    have h479 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x479#64)
      (bs := [0x31#8, 0xf6#8]) (r := .rsi) (rb := rb479) (hNoExt _) (by decide) (by decide) (by decide)
    have hCode479 := ls_noReloc_before_got_call hreal 0x479 2 [0x31#8, 0xf6#8]
      { offset := 0x47d, kind := .gotpcrel, target := .sym lsOnceCallSym false, addend := -4 }
    refine step_bind_exists_pure hCode479 h479 (by sep_perm) fun rb47b hAg47b => ?_
    dsimp only [List.length]; rw [show base + 0x479#64 + BitVec.ofNat 64 2 = base + 0x47b#64 by bv_omega]
    have hReg47b : ∀ r : Reg64, rb47b.readReg64 r = (rb479.writeReg64 .rsi 0#64).readReg64 r := fun r =>
      (readReg64_of_agree0 hAg47b r).symm
    have hDf47b : rb47b.rflags.df = false := by
      have := rflags_df_of_agree_af hAg47b; rw [← this]; exact hDf407
    have hRsp47b : rb47b.readReg64 .rsp = rsp := by
      simp [hReg47b, rb479, rb472, rb46b, rb464, rb456, hReg407, rb405, rb3ff, readReg64_writeReg64_of_ne, hRsp3fc]
    have hRdi47b : rb47b.readReg64 .rdi = pl.atomAddr lsCleanupAtomId := by
      simp [hReg47b, rb479, rb472, rb46b, rb464, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hRsi47b : rb47b.readReg64 .rsi = 0#64 := by simp [hReg47b, readReg64_writeReg64_self]
    have hRdx47b : rb47b.readReg64 .rdx = rbp - 0xe0#64 := by
      simp [hReg47b, rb479, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hRcx47b : rb47b.readReg64 .rcx = pl.atomAddr lsCleanupFnAnonAtomId := by
      simp [hReg47b, rb479, rb472, rb46b, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hR8_47b : rb47b.readReg64 .r8 = pl.atomAddr lsCleanupLocAnonAtomId := by
      simp [hReg47b, rb479, rb472, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    -- 0x47b (6B): call [GOT(Once::call)]
    have hCallOnce := step_got_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
      (r := { offset := 0x47d, kind := .gotpcrel, target := .sym lsOnceCallSym false, addend := -4 })
      (off := 0x47b)
      (fnSpec := lsOnceCallFnSpec pl (rbp - 0xe0#64) (rbp - 0x29#64)
        (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗ P6)
        (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗ P7)
        calleeStackNeed tls)
      (rb := rb47b) (cap := cap')
      hNoExt hreal (by decide) rfl (notTlsPaired_of_bool (by decide)) (gotClear_of_bool (by decide))
      rfl (by decide) rfl hDefOnce (by decide) hGotOnce rsp_not_mem_sysv6_argLocs
      (by rw [hRsp47b]; exact hAlign) (by rw [hRsp47b]; exact hRspGe) hDf47b hCap
      (by simp [LinkPlacement.codeTargetBase, hDefOnce, LinkPlacement.targetBase]; exact hOnce hClean0)
    refine step_call_bind_frame_ls
      (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
        X86.ptsToUninit (rbp - 0xd8#64) 144 ∗
        X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
        X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
        X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
        X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64)
      (by
        dsimp only [lsOnceCallFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp47b]
        dsimp only [lsOnceCallFnSpec]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                X86.regsOwn rb47b ∗ X86.stackBytes rsp cap' ∗
                (X86.ptsToU64 (rbp - 0xe0#64) .full (rbp - 0x29#64) ∗
                 X86.ptsTo (rbp - 0x29#64) .full [1#8] ∗
                 X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗ P6)) ∗
               (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                X86.ptsToUninit (rbp - 0xd8#64) 144 ∗
                X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
                X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
                X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
                X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64))) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
        exact X86.pure_sepConj_intro_left
          (And.intro hRdi47b (And.intro hRsi47b (And.intro hRdx47b (And.intro hRcx47b hR8_47b))))
          X86.Entails.rfl)
      hCallOnce fun rb481 => ?_
    dsimp only [lsOnceCallFnSpec]
    rw [show base + BitVec.ofNat 64 (0x47b + 6) = base + 0x481#64 by bv_omega, hRsp47b]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb481.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb47b.writeReg64 .rsp (rsp - 8#64)) rb481⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp481, hPres481⟩ => ?_
    -- 0x481 (2B): jmp 0x409 (disp = -0x7a = 0x86 sign-extended)
    have h481 := step_jmp_rel (cfg := runCfg) (pc := base + 0x481#64) (disp := (-0x7a : BitVec 64))
      (bs := [0xeb#8, 0x86#8]) (rb := rb481) (hNoExt _) (by decide) (by decide) (by decide)
    refine ls_bind (step_with_code (ls_noReloc hreal 0x481 2 _ (by decide) (by decide)) h481)
      (by sep_perm) ?_
    dsimp only [List.length]
    rw [show base + 0x481#64 + BitVec.ofNat 64 2 + (-0x7a : BitVec 64) = base + 0x409#64 by bv_omega]
    have hRejoin152 : (X86.ptsToUninit (rbp - 0xe0#64) 8 ∗ X86.ptsToUninit (rbp - 0xd8#64) 144) ⊢
        X86.ptsToUninit (rbp - 0xe0#64) 152 := X86.Entails.of_eq hSplit152.symm
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit (rbp - 0xe0#64) 8 ∗ X86.ptsToUninit (rbp - 0xd8#64) 144) ∗ _))
        (X86.sepConj_mono_left _ hRejoin152)) ?_
    exact X86.Reaches.mono_pre (by sep_perm) (hAt409 rb481 hRsp481
      (by have := sysv_reg_eq hPres481 .rbp; simpa [hReg47b, rb479, readReg64_writeReg64_of_ne, hRbp472] using this)
      (by have := sysv_reg_eq hPres481 .rbx; simpa [hReg47b, rb479, rb472, rb46b, rb464, rb456, hReg407, rb405, rb3ff, readReg64_writeReg64_of_ne, readReg64_writeReg64_self] using this)
      (sysv_df_eq hPres481 hDf47b))


end VerifiedLibraries.RustStdX86
