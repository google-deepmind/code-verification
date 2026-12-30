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
# Stage 3 (`0x1f1..0x314`): `SIGPIPE` Dispatch & `sysconf(_SC_PAGESIZE)` for `lang_start_internal`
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

private theorem ls_uninit152_split_zero (rbp : BitVec 64) :
    X86.ptsToUninit (rbp - 0xe0#64) 152 ⊢
      X86.ptsToUninit (rbp - 0xe0#64) 16 ∗
      X86.ptsToUninit (rbp - 0xd0#64) 16 ∗
      X86.ptsToUninit (rbp - 0xc0#64) 16 ∗
      X86.ptsToUninit (rbp - 0xb0#64) 16 ∗
      X86.ptsToUninit (rbp - 0xa0#64) 16 ∗
      X86.ptsToUninit (rbp - 0x90#64) 16 ∗
      X86.ptsToUninit (rbp - 0x80#64) 16 ∗
      X86.ptsToUninit (rbp - 0x70#64) 16 ∗
      X86.ptsToUninit (rbp - 0x60#64) 16 ∗
      X86.ptsToUninit (rbp - 0x50#64) 8 := by
  have hle : ∀ n : Nat, n ≤ 152 → n ≤ 2 ^ 64 := fun _ h => Nat.le_trans h le152_pow64_ls
  have s0 := X86.ptsToUninit_add (addr := rbp - 0xe0#64) (n := 16) (m := 136) (hle 152 (by decide))
  have s1 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 16) (m := 120) (hle 136 (by decide))
  have s2 := X86.ptsToUninit_add (addr := rbp - 0xc0#64) (n := 16) (m := 104) (hle 120 (by decide))
  have s3 := X86.ptsToUninit_add (addr := rbp - 0xb0#64) (n := 16) (m := 88) (hle 104 (by decide))
  have s4 := X86.ptsToUninit_add (addr := rbp - 0xa0#64) (n := 16) (m := 72) (hle 88 (by decide))
  have s5 := X86.ptsToUninit_add (addr := rbp - 0x90#64) (n := 16) (m := 56) (hle 72 (by decide))
  have s6 := X86.ptsToUninit_add (addr := rbp - 0x80#64) (n := 16) (m := 40) (hle 56 (by decide))
  have s7 := X86.ptsToUninit_add (addr := rbp - 0x70#64) (n := 16) (m := 24) (hle 40 (by decide))
  have s8 := X86.ptsToUninit_add (addr := rbp - 0x60#64) (n := 16) (m := 8) (hle 24 (by decide))
  rw [show (rbp - 0xe0#64) + 16#64 = rbp - 0xd0#64 by bv_omega] at s0
  rw [show (rbp - 0xd0#64) + 16#64 = rbp - 0xc0#64 by bv_omega] at s1
  rw [show (rbp - 0xc0#64) + 16#64 = rbp - 0xb0#64 by bv_omega] at s2
  rw [show (rbp - 0xb0#64) + 16#64 = rbp - 0xa0#64 by bv_omega] at s3
  rw [show (rbp - 0xa0#64) + 16#64 = rbp - 0x90#64 by bv_omega] at s4
  rw [show (rbp - 0x90#64) + 16#64 = rbp - 0x80#64 by bv_omega] at s5
  rw [show (rbp - 0x80#64) + 16#64 = rbp - 0x70#64 by bv_omega] at s6
  rw [show (rbp - 0x70#64) + 16#64 = rbp - 0x60#64 by bv_omega] at s7
  rw [show (rbp - 0x60#64) + 16#64 = rbp - 0x50#64 by bv_omega] at s8
  rw [show (152 : Nat) = 16 + 136 from rfl, s0,
    show (136 : Nat) = 16 + 120 from rfl, s1,
    show (120 : Nat) = 16 + 104 from rfl, s2,
    show (104 : Nat) = 16 + 88 from rfl, s3,
    show (88 : Nat) = 16 + 72 from rfl, s4,
    show (72 : Nat) = 16 + 56 from rfl, s5,
    show (56 : Nat) = 16 + 40 from rfl, s6,
    show (40 : Nat) = 16 + 24 from rfl, s7,
    show (24 : Nat) = 16 + 8 from rfl, s8]
  exact X86.Entails.rfl

private theorem ls_zero152_to_uninit (rbp : BitVec 64) :
    (X86.ptsToU128 (rbp - 0xe0#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0xd0#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0xc0#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0xb0#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0xa0#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0x90#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0x80#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0x70#64) .full 0#128 ∗
     X86.ptsToU128 (rbp - 0x60#64) .full 0#128 ∗
     X86.ptsToU64 (rbp - 0x50#64) .full 0#64) ⊢
      |==> X86.ptsToUninit (rbp - 0xe0#64) 152 := by
  have hle : ∀ n : Nat, n ≤ 152 → n ≤ 2 ^ 64 := fun _ h => Nat.le_trans h le152_pow64_ls
  have s0 := X86.ptsToUninit_add (addr := rbp - 0xe0#64) (n := 16) (m := 136) (hle 152 (by decide))
  have s1 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 16) (m := 120) (hle 136 (by decide))
  have s2 := X86.ptsToUninit_add (addr := rbp - 0xc0#64) (n := 16) (m := 104) (hle 120 (by decide))
  have s3 := X86.ptsToUninit_add (addr := rbp - 0xb0#64) (n := 16) (m := 88) (hle 104 (by decide))
  have s4 := X86.ptsToUninit_add (addr := rbp - 0xa0#64) (n := 16) (m := 72) (hle 88 (by decide))
  have s5 := X86.ptsToUninit_add (addr := rbp - 0x90#64) (n := 16) (m := 56) (hle 72 (by decide))
  have s6 := X86.ptsToUninit_add (addr := rbp - 0x80#64) (n := 16) (m := 40) (hle 56 (by decide))
  have s7 := X86.ptsToUninit_add (addr := rbp - 0x70#64) (n := 16) (m := 24) (hle 40 (by decide))
  have s8 := X86.ptsToUninit_add (addr := rbp - 0x60#64) (n := 16) (m := 8) (hle 24 (by decide))
  rw [show (rbp - 0xe0#64) + 16#64 = rbp - 0xd0#64 by bv_omega] at s0
  rw [show (rbp - 0xd0#64) + 16#64 = rbp - 0xc0#64 by bv_omega] at s1
  rw [show (rbp - 0xc0#64) + 16#64 = rbp - 0xb0#64 by bv_omega] at s2
  rw [show (rbp - 0xb0#64) + 16#64 = rbp - 0xa0#64 by bv_omega] at s3
  rw [show (rbp - 0xa0#64) + 16#64 = rbp - 0x90#64 by bv_omega] at s4
  rw [show (rbp - 0x90#64) + 16#64 = rbp - 0x80#64 by bv_omega] at s5
  rw [show (rbp - 0x80#64) + 16#64 = rbp - 0x70#64 by bv_omega] at s6
  rw [show (rbp - 0x70#64) + 16#64 = rbp - 0x60#64 by bv_omega] at s7
  rw [show (rbp - 0x60#64) + 16#64 = rbp - 0x50#64 by bv_omega] at s8
  have hjoin :
      (X86.ptsToUninit (rbp - 0xe0#64) 16 ∗ X86.ptsToUninit (rbp - 0xd0#64) 16 ∗
       X86.ptsToUninit (rbp - 0xc0#64) 16 ∗ X86.ptsToUninit (rbp - 0xb0#64) 16 ∗
       X86.ptsToUninit (rbp - 0xa0#64) 16 ∗ X86.ptsToUninit (rbp - 0x90#64) 16 ∗
       X86.ptsToUninit (rbp - 0x80#64) 16 ∗ X86.ptsToUninit (rbp - 0x70#64) 16 ∗
       X86.ptsToUninit (rbp - 0x60#64) 16 ∗ X86.ptsToUninit (rbp - 0x50#64) 8) ⊢
        X86.ptsToUninit (rbp - 0xe0#64) 152 := by
    rw [show (152 : Nat) = 16 + 136 from rfl, s0,
      show (136 : Nat) = 16 + 120 from rfl, s1,
      show (120 : Nat) = 16 + 104 from rfl, s2,
      show (104 : Nat) = 16 + 88 from rfl, s3,
      show (88 : Nat) = 16 + 72 from rfl, s4,
      show (72 : Nat) = 16 + 56 from rfl, s5,
      show (56 : Nat) = 16 + 40 from rfl, s6,
      show (40 : Nat) = 16 + 24 from rfl, s7,
      show (24 : Nat) = 16 + 8 from rfl, s8]
    exact X86.Entails.rfl
  have stepU : ∀ {P1 P2 Q1 Q2 : X86.SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) :=
    fun h1 h2 => X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj _ _)
  refine X86.Entails.trans ?_ (X86.bupd_mono hjoin)
  exact stepU (ls_ptsToU128_to_uninit _ _)
    (stepU (ls_ptsToU128_to_uninit _ _)
      (stepU (ls_ptsToU128_to_uninit _ _)
        (stepU (ls_ptsToU128_to_uninit _ _)
          (stepU (ls_ptsToU128_to_uninit _ _)
            (stepU (ls_ptsToU128_to_uninit _ _)
              (stepU (ls_ptsToU128_to_uninit _ _)
                (stepU (ls_ptsToU128_to_uninit _ _)
                  (stepU (ls_ptsToU128_to_uninit _ _)
                    (ls_ptsToU64_to_uninit _ _)))))))))

/-- Stage 3 (`[0x1f1 .. 0x314)`): `SIGPIPE` jump table dispatch (`sigpipe = 0`), `signal(13, 1)`,
    `sysconf(_SC_PAGESIZE)`, store `PAGE_SIZE_0`, and zero the 152-byte `sigaction` buffer. -/
theorem ls_stage3_sigpipe_sysconf {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tls : Option (BitVec 64)}
    {rb3 : X86Regs} {rsp rbp mainData mainVtable argc argv pageSize0 pageSize : BitVec 64}
    {cap' calleeStackNeed : Nat} {P1 P2 P3 : X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice langStartInternalAtom pl slice = true)
    (hRoJtbl : ctx ⊢ RODataAtomLoaded langStartSigpipeJtblAtom pl)
    (hGotSignal : ctx ⊢ GotSlotFrozen pl (.sym "signal" false))
    (hGotSysconf : ctx ⊢ GotSlotFrozen pl (.sym "sysconf" false))
    (hDefSignal : pl.isUndefWeakTarget (.sym "signal" false) = false)
    (hDefSysconf : pl.isUndefWeakTarget (.sym "sysconf" false) = false)
    (hSignal : FnSpecAt runCfg (pl.symAddr "signal") ctx (lsSignalFnSpec P1 P2 calleeStackNeed tls))
    (hSysconf : FnSpecAt runCfg (pl.symAddr "sysconf") ctx (lsSysconfFnSpec pageSize P2 P3 calleeStackNeed tls))
    (hRsp : rb3.readReg64 .rsp = rsp)
    (hRbp : rb3.readReg64 .rbp = rbp)
    (hRbpAlign : rbp.toNat % 16 = 0)
    (hR12 : rb3.readReg64 .r12 = argc)
    (hR13 : rb3.readReg64 .r13 = 0#64)
    (hR15 : rb3.readReg64 .r15 = argv)
    (hDf : rb3.rflags.df = false)
    (hAlign : X86.rspAligned16 rsp)
    (hRspGe : 8 ≤ rsp.toNat)
    (hCap : calleeStackNeed + 8 ≤ cap') :
    let base := pl.atomAddr langStartInternalAtom.id
    X86.Reaches runCfg (base + 0x1f1#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb3 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
       X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0 ∗ P1)
      (fun pc' => ⌜pc' = base + 0x314#64⌝ ∗
        ∃ₛ rb4 : X86Regs,
          ⌜rb4.readReg64 .rsp = rsp ∧
           rb4.readReg64 .rbp = rbp ∧
           rb4.readReg64 .rbx = mainVtable ∧
           rb4.readReg64 .r12 = argc ∧
           rb4.readReg64 .r14 = mainData ∧
           rb4.readReg64 .r15 = argv ∧
           rb4.rflags.df = false⌝ ∗
          X86.regsOwn rb4 ∗ X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
          X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P3) := by
  intro base
  -- Extract jump table entry 0 from RODataAtomLoaded
  have hJtbl : ctx ⊢ ∃ₛ disp : BitVec 32,
      ⌜pl.atomAddr langStartSigpipeJtblAtom.id + disp.signExtend 64 = base + 0x29d#64⌝ ∗
      X86.ptsToU32 (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded disp :=
    X86.Entails.trans hRoJtbl (ls_rodata_jtbl_entry0 pl)
  refine X86.Reaches.mono_pre (P' := ∃ₛ disp : BitVec 32,
      ⌜pl.atomAddr langStartSigpipeJtblAtom.id + disp.signExtend 64 = base + 0x29d#64⌝ ∗
      (X86.codeAt base slice ∗ ctx ∗
       X86.ptsToU32 (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded disp ∗
       tlsRes tls ∗ x86V4Arch.ditInv default ∗ X86.regsOwn rb3 ∗ X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
       X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0 ∗ P1))
    (by
      let J := fun disp : BitVec 32 =>
        ⌜pl.atomAddr langStartSigpipeJtblAtom.id + disp.signExtend 64 = base + 0x29d#64⌝ ∗
        X86.ptsToU32 (pl.atomAddr langStartSigpipeJtblAtom.id) .discarded disp
      have hDup : ctx ⊢ ctx ∗ ∃ₛ disp : BitVec 32, J disp :=
        X86.Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (X86.sepConj_mono_right _ hJtbl)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDup)) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((∃ₛ disp : BitVec 32, J disp) ∗ _)) ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.sepExists_elim fun disp => by dsimp only [J]; exact X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ disp)) ?_
  refine X86.reaches_exists_elim fun jdisp => X86.reaches_pure_elim fun hJdispEq => ?_
  -- 0x1f1 (4B): cmp r13b, 3
  have h1f1 := step_cmp_reg8_imm (cfg := runCfg) (pc := base + 0x1f1#64) (imm := 3#64)
    (bs := [0x41#8, 0x80#8, 0xfd#8, 0x03#8]) (r := .r13b) (rb := rb3)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x1f1 4 _ (by decide) (by decide)) h1f1)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x1f1#64 + BitVec.ofNat 64 4 = base + 0x1f5#64 by bv_omega]
  have hR13b : rb3.readReg8 .r13b = 0#8 := by
    change (rb3.readReg64 .r13).truncate 8 = 0#8; rw [hR13]; rfl
  let rf1f5 := (computeSub .B8 ((rb3.readReg8 .r13b).zeroExtend 64) (3#64 &&& 0xff#64) false rb3.rflags.df).2
  let rb1f5 := rb3.setRFlags rf1f5
  -- 0x1f5 (6B): ja 0x4b4 (not taken since 0 ≤ 3)
  have h1f5 := step_jcc_rel (cfg := runCfg) (pc := base + 0x1f5#64) (cc := .a) (disp := 0x2b9#64)
    (bs := [0x0f#8, 0x87#8, 0xb9#8, 0x02#8, 0x00#8, 0x00#8]) (rb := rb1f5)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hNotJa : evalCond .a rb1f5.rflags = false := by
    simp only [evalCond, X86Regs.setRFlags, rb1f5, rf1f5, hR13b, computeSub, opSizeMask]; rfl
  refine ls_bind (step_with_code (ls_noReloc hreal 0x1f5 6 _ (by decide) (by decide)) h1f5)
    (by sep_perm) ?_
  rw [hNotJa, ite_eq_right (by decide)]; dsimp only [List.length]
  rw [show base + 0x1f5#64 + BitVec.ofNat 64 6 = base + 0x1fb#64 by bv_omega]
  -- 0x1fb (5B): mov esi, 1
  have h1fb := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x1fb#64) (imm := 1#64)
    (bs := [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rsi) (rb := rb1f5)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x1fb 5 _ (by decide) (by decide)) h1fb)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x1fb#64 + BitVec.ofNat 64 5 = base + 0x200#64 by bv_omega]
  let rb200 := rb1f5.writeReg64 .rsi 1#64
  -- 0x200 (4B): movzx eax, r13b
  have h200 := step_movzx_reg32_reg8 (cfg := runCfg) (pc := base + 0x200#64)
    (bs := [0x41#8, 0x0f#8, 0xb6#8, 0xc5#8]) (dst := .rax) (src := .r13b) (rb := rb200)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hR13b200 : rb200.readReg8 .r13b = 0#8 := by
    change (rb200.readReg64 .r13).truncate 8 = 0#8
    simp [rb200, rb1f5, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR13]
  rw [hR13b200] at h200
  refine ls_bind (step_with_code (ls_noReloc hreal 0x200 4 _ (by decide) (by decide)) h200)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x200#64 + BitVec.ofNat 64 4 = base + 0x204#64 by bv_omega]
  let rb204 := rb200.writeReg64 .rax ((0#8 : BitVec 8).zeroExtend 64)
  -- 0x204 (7B): lea rcx, [jtbl] (reloc at +0x207)
  obtain ⟨j0, j1, j2, j3, hAddr207, hCode204⟩ := ls_pc32_step_prep hreal
    { offset := 0x207, kind := .pc32, target := .atom langStartSigpipeJtblAtom.id 0, addend := -4 }
    0x204 7 [0x48#8, 0x8d#8, 0x0d#8] [] (pl.atomAddr langStartSigpipeJtblAtom.id)
  have h204 := step_lea_rip (cfg := runCfg) (pc := base + 0x204#64)
    (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x0d#8, j0, j1, j2, j3]) (dst := .rcx) (rb := rb204)
    (hNoExt _) (by simp) (by simp) (decode_lea_rcx_rip j0 j1 j2 j3)
  have hlen7j : ([0x48#8, 0x8d#8, 0x0d#8, j0, j1, j2, j3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7j, hAddr207] at h204
  refine ls_bind (step_with_code (by simpa using hCode204) h204) (by sep_perm) ?_
  rw [show base + 0x204#64 + BitVec.ofNat 64 7 = base + 0x20b#64 by bv_omega]
  let rb20b := rb204.writeReg64 .rcx (pl.atomAddr langStartSigpipeJtblAtom.id)
  -- 0x20b (4B): movsxd rax, DWORD [rcx + rax*4]
  have h20b := step_movsxd_reg64_mem32_sib4 (cfg := runCfg) (pc := base + 0x20b#64)
    (bs := [0x48#8, 0x63#8, 0x04#8, 0x81#8]) (dst := .rax) (base := .rcx) (idx := .rax)
    (rb := rb20b) (dq := .discarded) (v := jdisp) (hNoExt _) (by decide) (by decide) (by decide)
  have hRcx20b : rb20b.readReg64 .rcx = pl.atomAddr langStartSigpipeJtblAtom.id :=
    readReg64_writeReg64_self _ _ _
  have hRax20b : rb20b.readReg64 .rax = 0#64 := by
    simp [rb20b, rb204, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  rw [hRcx20b, hRax20b, show (0#64 : BitVec 64) <<< 2 = 0#64 from rfl, BitVec.add_zero] at h20b
  refine ls_bind (step_with_code (ls_noReloc hreal 0x20b 4 _ (by decide) (by decide)) h20b)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x20b#64 + BitVec.ofNat 64 4 = base + 0x20f#64 by bv_omega]
  let rb20f := rb20b.writeReg64 .rax (jdisp.signExtend 64)
  -- 0x20f (3B): add rax, rcx
  have h20f := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x20f#64)
    (bs := [0x48#8, 0x01#8, 0xc8#8]) (dst := .rax) (src := .rcx) (rb := rb20f)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x20f 3 _ (by decide) (by decide)) h20f)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x20f#64 + BitVec.ofNat 64 3 = base + 0x212#64 by bv_omega]
  let rf212 := (computeAdd .Q64 (rb20f.readReg64 .rax) (rb20f.readReg64 .rcx) false rb20f.rflags.df).2
  let rb212 := (rb20f.writeReg64 .rax (rb20f.readReg64 .rax + rb20f.readReg64 .rcx)).setRFlags rf212
  -- 0x212 (2B): jmp rax -> base + 0x29d
  have h212 := step_jmp_reg64 (cfg := runCfg) (pc := base + 0x212#64)
    (bs := [0xff#8, 0xe0#8]) (r := .rax) (rb := rb212) (hNoExt _) (by decide) (by decide) (by decide)
  have hRax212 : rb212.readReg64 .rax = base + 0x29d#64 := by
    have h1 : rb20f.readReg64 .rax = jdisp.signExtend 64 := readReg64_writeReg64_self _ _ _
    have h2 : rb20f.readReg64 .rcx = pl.atomAddr langStartSigpipeJtblAtom.id := by
      simp [rb20f, readReg64_writeReg64_of_ne, hRcx20b]
    rw [show rb212.readReg64 .rax = rb20f.readReg64 .rax + rb20f.readReg64 .rcx from rfl, h1, h2,
      BitVec.add_comm]
    exact hJdispEq
  rw [hRax212] at h212
  refine ls_bind (step_with_code (ls_noReloc hreal 0x212 2 _ (by decide) (by decide)) h212)
    (by sep_perm) ?_
  -- 0x29d (5B): mov edi, 0xd (last byte 0x2a1 overlaps GOT window of call signal at 0x2a4)
  have h29d := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x29d#64) (imm := 0xd#64)
    (bs := [0xbf#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb212)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show ((0xd#64 : BitVec 64).truncate 32).zeroExtend 64 = 0xd#64 from rfl] at h29d
  have hCode29d := ls_noReloc_before_got_call hreal 0x29d 5 [0xbf#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8]
    { offset := 0x2a4, kind := .gotpcrel, target := .sym "signal" false, addend := -4 }
  refine ls_bind (step_with_code hCode29d h29d) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x29d#64 + BitVec.ofNat 64 5 = base + 0x2a2#64 by bv_omega]
  let rb2a2 := rb212.writeReg64 .rdi 0xd#64
  -- 0x2a2 (6B): call [GOT(signal)] (reloc at +0x2a4)
  have hRsp2a2 : rb2a2.readReg64 .rsp = rsp := by
    simp [rb2a2, rb212, rb20f, rb20b, rb204, rb200, rb1f5, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRsp]
  have hDf2a2 : rb2a2.rflags.df = false := by
    change rf212.df = false; change rb20f.rflags.df = false; change rf1f5.df = false; exact hDf
  have hRdi2a2 : rb2a2.readReg64 .rdi = 0xd#64 := readReg64_writeReg64_self _ _ _
  have hRsi2a2 : rb2a2.readReg64 .rsi = 1#64 := by
    simp [rb2a2, rb212, rb20f, rb20b, rb204, rb200, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hCallSig := step_got_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    (r := { offset := 0x2a4, kind := .gotpcrel, target := .sym "signal" false, addend := -4 })
    (off := 0x2a2) (fnSpec := lsSignalFnSpec P1 P2 calleeStackNeed tls) (rb := rb2a2) (cap := cap')
    hNoExt hreal (by decide) rfl (notTlsPaired_of_bool (by decide)) (gotClear_of_bool (by decide))
    rfl (by decide) rfl hDefSignal (by decide) hGotSignal rsp_not_mem_sysv6_argLocs
    (by rw [hRsp2a2]; exact hAlign) (by rw [hRsp2a2]; exact hRspGe) hDf2a2 hCap
    (by simp [LinkPlacement.codeTargetBase, hDefSignal, LinkPlacement.targetBase]; exact hSignal)
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
      X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
      X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
      X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0)
    (by
      dsimp only [lsSignalFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp2a2]
      dsimp only [lsSignalFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rb2a2 ∗ X86.stackBytes rsp cap' ∗ P1) ∗
             (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
              X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
              X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
              X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0))) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      exact X86.pure_sepConj_intro_left (And.intro hRdi2a2 hRsi2a2) X86.Entails.rfl)
    hCallSig fun rb2a8 => ?_
  dsimp only [lsSignalFnSpec]
  rw [show base + BitVec.ofNat 64 (0x2a2 + 6) = base + 0x2a8#64 by bv_omega,
    hRsp2a2, Helpers.readCallConvRets_sysv6]
  dsimp only [lsSignalFnSpec]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb2a8.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb2a2.writeReg64 .rsp (rsp - 8#64)) rb2a8⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2a8, hPres2a8⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb2a8.readReg64 .rax ≠ 0xffffffffffffffff#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hSigOk => ?_
  have hDf2a8 : rb2a8.rflags.df = false := sysv_df_eq hPres2a8 hDf2a2
  have hRbp2a8 : rb2a8.readReg64 .rbp = rbp := by
    have := sysv_reg_eq hPres2a8 .rbp
    simpa [rb2a2, rb212, rb20f, rb20b, rb204, rb200, rb1f5, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRbp] using this
  have hR12_2a8 : rb2a8.readReg64 .r12 = argc := by
    have := sysv_reg_eq hPres2a8 .r12
    simpa [rb2a2, rb212, rb20f, rb20b, rb204, rb200, rb1f5, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hR12] using this
  have hR15_2a8 : rb2a8.readReg64 .r15 = argv := by
    have := sysv_reg_eq hPres2a8 .r15
    simpa [rb2a2, rb212, rb20f, rb20b, rb204, rb200, rb1f5, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hR15] using this
  -- 0x2a8 (4B): cmp rax, -1
  have h2a8 := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x2a8#64)
    (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb2a8)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2a8 4 _ (by decide) (by decide)) h2a8)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2a8#64 + BitVec.ofNat 64 4 = base + 0x2ac#64 by bv_omega]
  let rf2ac := (computeSub .Q64 (rb2a8.readReg64 .rax) 0xffffffffffffffff#64 false rb2a8.rflags.df).2
  let rb2ac := rb2a8.setRFlags rf2ac
  -- 0x2ac (4B): mov rbx, QWORD [rbp - 0x48]
  have h2ac := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x2ac#64)
    (disp := (-0x48 : BitVec 64)) (bs := [0x48#8, 0x8b#8, 0x5d#8, 0xb8#8])
    (dst := .rbx) (base := .rbp) (rb := rb2ac) (q := .full) (v := mainVtable)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show rb2ac.readReg64 .rbp = rbp from hRbp2a8,
    show rbp + (-0x48 : BitVec 64) = rbp - 0x48#64 by bv_omega] at h2ac
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2ac 4 _ (by decide) (by decide)) h2ac)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2ac#64 + BitVec.ofNat 64 4 = base + 0x2b0#64 by bv_omega]
  let rb2b0 := rb2ac.writeReg64 .rbx mainVtable
  -- 0x2b0 (4B): mov r14, QWORD [rbp - 0x40]
  have h2b0 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x2b0#64)
    (disp := (-0x40 : BitVec 64)) (bs := [0x4c#8, 0x8b#8, 0x75#8, 0xc0#8])
    (dst := .r14) (base := .rbp) (rb := rb2b0) (q := .full) (v := mainData)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hRbp2b0 : rb2b0.readReg64 .rbp = rbp := by simp [rb2b0, rb2ac, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbp2a8]
  rw [hRbp2b0, show rbp + (-0x40 : BitVec 64) = rbp - 0x40#64 by bv_omega] at h2b0
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2b0 4 _ (by decide) (by decide)) h2b0)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2b0#64 + BitVec.ofNat 64 4 = base + 0x2b4#64 by bv_omega]
  let rb2b4 := rb2b0.writeReg64 .r14 mainData
  -- 0x2b4 (6B): je 0x483 (not taken since signal ret ≠ -1)
  have h2b4 := step_jcc_rel (cfg := runCfg) (pc := base + 0x2b4#64) (cc := .e) (disp := 0x1c9#64)
    (bs := [0x0f#8, 0x84#8, 0xc9#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb2b4)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hNotSigErr : evalCond .e rb2b4.rflags = false := by
    simp only [evalCond, rb2b4, rb2b0, rb2ac, X86Regs.writeReg64, X86Regs.setRFlags, rf2ac,
      computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64_ls]
    rw [Bool.eq_false_iff]; intro hsub
    have h0 : rb2a8.readReg64 .rax - 0xffffffffffffffff#64 = 0#64 := by simpa [bv64_and_mask64_ls] using hsub
    have heq : rb2a8.readReg64 .rax = 0xffffffffffffffff#64 := by bv_omega
    exact hSigOk heq
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2b4 6 _ (by decide) (by decide)) h2b4)
    (by sep_perm) ?_
  rw [hNotSigErr, ite_eq_right (by decide)]; dsimp only [List.length]
  rw [show base + 0x2b4#64 + BitVec.ofNat 64 6 = base + 0x2ba#64 by bv_omega]
  -- 0x2ba (5B): mov edi, 0x1e (last byte 0x2be overlaps GOT window of call sysconf at 0x2c1)
  have h2ba := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x2ba#64) (imm := 0x1e#64)
    (bs := [0xbf#8, 0x1e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb2b4)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show ((0x1e#64 : BitVec 64).truncate 32).zeroExtend 64 = 0x1e#64 from rfl] at h2ba
  have hCode2ba := ls_noReloc_before_got_call hreal 0x2ba 5 [0xbf#8, 0x1e#8, 0x00#8, 0x00#8, 0x00#8]
    { offset := 0x2c1, kind := .gotpcrel, target := .sym "sysconf" false, addend := -4 }
  refine ls_bind (step_with_code hCode2ba h2ba) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2ba#64 + BitVec.ofNat 64 5 = base + 0x2bf#64 by bv_omega]
  let rb2bf := rb2b4.writeReg64 .rdi 0x1e#64
  -- 0x2bf (6B): call [GOT(sysconf)] (reloc at +0x2c1)
  have hRsp2bf : rb2bf.readReg64 .rsp = rsp := by
    simp [rb2bf, rb2b4, rb2b0, rb2ac, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp2a8]
  have hDf2bf : rb2bf.rflags.df = false := by
    change rb2b4.rflags.df = false; change rb2b0.rflags.df = false; change rf2ac.df = false; exact hDf2a8
  have hRdi2bf : rb2bf.readReg64 .rdi = 0x1e#64 := readReg64_writeReg64_self _ _ _
  have hCallSys := step_got_call_ls (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    (r := { offset := 0x2c1, kind := .gotpcrel, target := .sym "sysconf" false, addend := -4 })
    (off := 0x2bf) (fnSpec := lsSysconfFnSpec pageSize P2 P3 calleeStackNeed tls) (rb := rb2bf) (cap := cap')
    hNoExt hreal (by decide) rfl (notTlsPaired_of_bool (by decide)) (gotClear_of_bool (by decide))
    rfl (by decide) rfl hDefSysconf (by decide) hGotSysconf rsp_not_mem_sysv6_argLocs
    (by rw [hRsp2bf]; exact hAlign) (by rw [hRsp2bf]; exact hRspGe) hDf2bf hCap
    (by simp [LinkPlacement.codeTargetBase, hDefSysconf, LinkPlacement.targetBase]; exact hSysconf)
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
      X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
      X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
      X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0)
    (by
      dsimp only [lsSysconfFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp2bf]
      dsimp only [lsSysconfFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.regsOwn rb2bf ∗ X86.stackBytes rsp cap' ∗ P2) ∗
             (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
              X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
              X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
              X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
              X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0))) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      exact X86.pure_sepConj_intro_left hRdi2bf X86.Entails.rfl)
    hCallSys fun rb2c5 => ?_
  dsimp only [lsSysconfFnSpec]
  rw [show base + BitVec.ofNat 64 (0x2bf + 6) = base + 0x2c5#64 by bv_omega,
    hRsp2bf, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb2c5.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb2bf.writeReg64 .rsp (rsp - 8#64)) rb2c5⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2c5, hPres2c5⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb2c5.readReg64 .rax)] = [Val.int .w64 pageSize]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPageRet => ?_
  have hRax2c5 : rb2c5.readReg64 .rax = pageSize := by
    injection hPageRet with h1; injection h1
  have hDf2c5 : rb2c5.rflags.df = false := sysv_df_eq hPres2c5 hDf2bf
  have hRbp2c5 : rb2c5.readReg64 .rbp = rbp := by
    have := sysv_reg_eq hPres2c5 .rbp
    simpa [rb2bf, rb2b4, readReg64_writeReg64_of_ne, hRbp2b0] using this
  have hRbx2c5 : rb2c5.readReg64 .rbx = mainVtable := by
    have := sysv_reg_eq hPres2c5 .rbx
    simpa [rb2bf, rb2b4, rb2b0, readReg64_writeReg64_of_ne, readReg64_writeReg64_self] using this
  have hR12_2c5 : rb2c5.readReg64 .r12 = argc := by
    have := sysv_reg_eq hPres2c5 .r12
    simpa [rb2bf, rb2b4, rb2b0, rb2ac, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR12_2a8] using this
  have hR14_2c5 : rb2c5.readReg64 .r14 = mainData := by
    have := sysv_reg_eq hPres2c5 .r14
    simpa [rb2bf, rb2b4, readReg64_writeReg64_of_ne, readReg64_writeReg64_self] using this
  have hR15_2c5 : rb2c5.readReg64 .r15 = argv := by
    have := sysv_reg_eq hPres2c5 .r15
    simpa [rb2bf, rb2b4, rb2b0, rb2ac, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR15_2a8] using this
  -- 0x2c5 (7B): mov [PAGE_SIZE_0], rax (reloc at +0x2c8)
  obtain ⟨a0, a1, a2, a3, hAddr2c8, hCode2c5⟩ := ls_pc32_step_prep hreal
    { offset := 0x2c8, kind := .pc32, target := .atom lsPageSizeAtomId 0, addend := -4 }
    0x2c5 7 [0x48#8, 0x89#8, 0x05#8] [] (pl.atomAddr lsPageSizeAtomId)
  have h2c5 := step_mov_rip_mem64_reg64_ls (cfg := runCfg) (pc := base + 0x2c5#64)
    (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
    (bs := [0x48#8, 0x89#8, 0x05#8, a0, a1, a2, a3]) (src := .rax) (rb := rb2c5) (oldVal := pageSize0)
    (hNoExt _) (by simp) (by simp) (decode_mov_rip64_rax a0 a1 a2 a3)
  have hlen7a : ([0x48#8, 0x89#8, 0x05#8, a0, a1, a2, a3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7a, hAddr2c8, hRax2c5] at h2c5
  refine ls_bind (step_with_code (by simpa using hCode2c5) h2c5) (by sep_perm) ?_
  rw [show base + 0x2c5#64 + BitVec.ofNat 64 7 = base + 0x2cc#64 by bv_omega]
  -- 0x2cc (7B): mov rax, [PAGE_SIZE_0] (reloc at +0x2cf)
  obtain ⟨c0, c1, c2, c3, hAddr2cf, hCode2cc⟩ := ls_pc32_step_prep hreal
    { offset := 0x2cf, kind := .pc32, target := .atom lsPageSizeAtomId 0, addend := -4 }
    0x2cc 7 [0x48#8, 0x8b#8, 0x05#8] [] (pl.atomAddr lsPageSizeAtomId)
  have h2cc := step_mov_reg64_rip_mem64_ls (cfg := runCfg) (pc := base + 0x2cc#64)
    (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
    (bs := [0x48#8, 0x8b#8, 0x05#8, c0, c1, c2, c3]) (dst := .rax) (rb := rb2c5) (dq := .full) (v := pageSize)
    (hNoExt _) (by simp) (by simp) (decode_mov_rax_rip64 c0 c1 c2 c3)
  have hlen7c : ([0x48#8, 0x8b#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7c, hAddr2cf] at h2cc
  refine ls_bind (step_with_code (by simpa using hCode2cc) h2cc) (by sep_perm) ?_
  rw [show base + 0x2cc#64 + BitVec.ofNat 64 7 = base + 0x2d3#64 by bv_omega]
  let rb2d3 := rb2c5.writeReg64 .rax pageSize
  -- 0x2d3 (3B): xorps xmm0, xmm0
  have h2d3 := step_xorps_self (cfg := runCfg) (pc := base + 0x2d3#64)
    (bs := [0x0f#8, 0x57#8, 0xc0#8]) (x := .xmm0) (rb := rb2d3) (hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2d3 3 _ (by decide) (by decide)) h2d3)
    (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2d3#64 + BitVec.ofNat 64 3 = base + 0x2d6#64 by bv_omega]
  let rb2d6 := rb2d3.writeXmm .xmm0 0#128
  have hRbp2d6 : rb2d6.readReg64 .rbp = rbp := by
    simp [rb2d6, rb2d3, readReg64_writeXmm, readReg64_writeReg64_of_ne, hRbp2c5]
  have hXmm2d6 : rb2d6.readXmm .xmm0 = 0#128 := readXmm_writeXmm_self _ _ _
  -- Split the 152-byte buffer into 9x16 + 8, zero with 9 movaps + 1 mov qword, then bupd back to uninit 152
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp - 0xe0#64) 152 ∗ _))
      (X86.sepConj_mono_left _ (ls_uninit152_split_zero rbp))) ?_
  -- 0x2d6 (4B): movaps [rbp - 0x60], xmm0
  have h2d6 := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2d6#64)
    (disp := (-0x60 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x45#8, 0xa0#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0x60 : BitVec 64) = rbp - BitVec.ofNat 64 0x60 by bv_omega]; exact ls_align16_sub hRbpAlign 0x60 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0x60 : BitVec 64) = rbp - 0x60#64 by bv_omega] at h2d6
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2d6 4 _ (by decide) (by decide)) h2d6) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2d6#64 + BitVec.ofNat 64 4 = base + 0x2da#64 by bv_omega]
  -- 0x2da (4B): movaps [rbp - 0x70], xmm0
  have h2da := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2da#64)
    (disp := (-0x70 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x45#8, 0x90#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0x70 : BitVec 64) = rbp - BitVec.ofNat 64 0x70 by bv_omega]; exact ls_align16_sub hRbpAlign 0x70 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0x70 : BitVec 64) = rbp - 0x70#64 by bv_omega] at h2da
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2da 4 _ (by decide) (by decide)) h2da) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2da#64 + BitVec.ofNat 64 4 = base + 0x2de#64 by bv_omega]
  -- 0x2de (4B): movaps [rbp - 0x80], xmm0
  have h2de := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2de#64)
    (disp := (-0x80 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x45#8, 0x80#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0x80 : BitVec 64) = rbp - BitVec.ofNat 64 0x80 by bv_omega]; exact ls_align16_sub hRbpAlign 0x80 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0x80 : BitVec 64) = rbp - 0x80#64 by bv_omega] at h2de
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2de 4 _ (by decide) (by decide)) h2de) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2de#64 + BitVec.ofNat 64 4 = base + 0x2e2#64 by bv_omega]
  -- 0x2e2 (7B): movaps [rbp - 0x90], xmm0
  have h2e2 := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2e2#64)
    (disp := (-0x90 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x85#8, 0x70#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0x90 : BitVec 64) = rbp - BitVec.ofNat 64 0x90 by bv_omega]; exact ls_align16_sub hRbpAlign 0x90 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0x90 : BitVec 64) = rbp - 0x90#64 by bv_omega] at h2e2
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2e2 7 _ (by decide) (by decide)) h2e2) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2e2#64 + BitVec.ofNat 64 7 = base + 0x2e9#64 by bv_omega]
  -- 0x2e9 (7B): movaps [rbp - 0xa0], xmm0
  have h2e9 := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2e9#64)
    (disp := (-0xa0 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x85#8, 0x60#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0xa0 : BitVec 64) = rbp - BitVec.ofNat 64 0xa0 by bv_omega]; exact ls_align16_sub hRbpAlign 0xa0 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0xa0 : BitVec 64) = rbp - 0xa0#64 by bv_omega] at h2e9
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2e9 7 _ (by decide) (by decide)) h2e9) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2e9#64 + BitVec.ofNat 64 7 = base + 0x2f0#64 by bv_omega]
  -- 0x2f0 (7B): movaps [rbp - 0xb0], xmm0
  have h2f0 := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2f0#64)
    (disp := (-0xb0 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x85#8, 0x50#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0xb0 : BitVec 64) = rbp - BitVec.ofNat 64 0xb0 by bv_omega]; exact ls_align16_sub hRbpAlign 0xb0 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0xb0 : BitVec 64) = rbp - 0xb0#64 by bv_omega] at h2f0
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2f0 7 _ (by decide) (by decide)) h2f0) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2f0#64 + BitVec.ofNat 64 7 = base + 0x2f7#64 by bv_omega]
  -- 0x2f7 (7B): movaps [rbp - 0xc0], xmm0
  have h2f7 := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2f7#64)
    (disp := (-0xc0 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x85#8, 0x40#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0xc0 : BitVec 64) = rbp - BitVec.ofNat 64 0xc0 by bv_omega]; exact ls_align16_sub hRbpAlign 0xc0 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0xc0 : BitVec 64) = rbp - 0xc0#64 by bv_omega] at h2f7
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2f7 7 _ (by decide) (by decide)) h2f7) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2f7#64 + BitVec.ofNat 64 7 = base + 0x2fe#64 by bv_omega]
  -- 0x2fe (7B): movaps [rbp - 0xd0], xmm0
  have h2fe := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x2fe#64)
    (disp := (-0xd0 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x85#8, 0x30#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0xd0 : BitVec 64) = rbp - BitVec.ofNat 64 0xd0 by bv_omega]; exact ls_align16_sub hRbpAlign 0xd0 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0xd0 : BitVec 64) = rbp - 0xd0#64 by bv_omega] at h2fe
  refine ls_bind (step_with_code (ls_noReloc hreal 0x2fe 7 _ (by decide) (by decide)) h2fe) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x2fe#64 + BitVec.ofNat 64 7 = base + 0x305#64 by bv_omega]
  -- 0x305 (7B): movaps [rbp - 0xe0], xmm0
  have h305 := step_movaps_mem128_uninit (cfg := runCfg) (pc := base + 0x305#64)
    (disp := (-0xe0 : BitVec 64)) (bs := [0x0f#8, 0x29#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8])
    (base := .rbp) (src := .xmm0) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
    (by rw [hRbp2d6, show rbp + (-0xe0 : BitVec 64) = rbp - BitVec.ofNat 64 0xe0 by bv_omega]; exact ls_align16_sub hRbpAlign 0xe0 (by decide))
  rw [hRbp2d6, hXmm2d6, show rbp + (-0xe0 : BitVec 64) = rbp - 0xe0#64 by bv_omega] at h305
  refine ls_bind (step_with_code (ls_noReloc hreal 0x305 7 _ (by decide) (by decide)) h305) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x305#64 + BitVec.ofNat 64 7 = base + 0x30c#64 by bv_omega]
  -- 0x30c (8B): mov QWORD [rbp - 0x50], 0
  have h30c := step_mov_mem64_imm_uninit (cfg := runCfg) (pc := base + 0x30c#64)
    (disp := (-0x50 : BitVec 64)) (imm := 0#64)
    (bs := [0x48#8, 0xc7#8, 0x45#8, 0xb0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (base := .rbp) (rb := rb2d6) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRbp2d6, show rbp + (-0x50 : BitVec 64) = rbp - 0x50#64 by bv_omega] at h30c
  refine ls_bind (step_with_code (ls_noReloc hreal 0x30c 8 _ (by decide) (by decide)) h30c) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x30c#64 + BitVec.ofNat 64 8 = base + 0x314#64 by bv_omega]
  -- Convert zeroed 152-byte buffer back to ptsToUninit (rbp - 0xe0) 152
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((X86.ptsToU128 (rbp - 0xe0#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0xd0#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0xc0#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0xb0#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0xa0#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0x90#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0x80#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0x70#64) .full 0#128 ∗
          X86.ptsToU128 (rbp - 0x60#64) .full 0#128 ∗
          X86.ptsToU64 (rbp - 0x50#64) .full 0#64) ∗ _)) ?_
  refine ls_bupd_step (ls_zero152_to_uninit rbp) ?_
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg (base + 0x314#64) _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb2d6)
  refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
  refine ⟨by simp [rb2d6, rb2d3, readReg64_writeXmm, readReg64_writeReg64_of_ne, hRsp2c5],
    hRbp2d6,
    by simp [rb2d6, rb2d3, readReg64_writeXmm, readReg64_writeReg64_of_ne, hRbx2c5],
    by simp [rb2d6, rb2d3, readReg64_writeXmm, readReg64_writeReg64_of_ne, hR12_2c5],
    by simp [rb2d6, rb2d3, readReg64_writeXmm, readReg64_writeReg64_of_ne, hR14_2c5],
    by simp [rb2d6, rb2d3, readReg64_writeXmm, readReg64_writeReg64_of_ne, hR15_2c5],
    by change rb2d3.rflags.df = false; exact hDf2c5⟩


end VerifiedLibraries.RustStdX86
