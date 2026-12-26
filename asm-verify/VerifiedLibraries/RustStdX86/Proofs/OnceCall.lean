/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ABI.RodataRelocCore
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail

import ProofLib.X86.Lowering.CertReloc
import ProofLib.Core.Object.ElfSliceRelocCore
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv

/-!
# `Once::call` & `OnceLock::initialize` Machine Proofs (`VerifiedLibraries.RustStdX86.Proofs.OnceCall`)

Placement-generic symbolic execution of:
- `std::sys::sync::once::futex::Once::call` from `Once = 3#32` (`INCOMPLETE`) to `Once = 0#32`
  (`COMPLETE`) for both `ignore_poisoning = true` (`rsi = 1`, used by `OnceLock::initialize`)
  and `ignore_poisoning = false` (`rsi = 0`, used by `std::rt::cleanup`).
- `OnceLock::initialize` (shared 84-byte proof for `stdin::INSTANCE` and `STDOUT`, plus the
  88-byte `STDOUT` cleanup initializer), handling both cold (`Once = 3`) and warm (`Once = 0`).
- Turnkey cold-init end-to-end theorems `stdin_cold_end_to_end_fnSpecAt` and
  `stdout_cold_end_to_end_fnSpecAt` composing `OnceLeaves` + `OnceCall`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

private theorem onceCall_ignoreTrue_reaches {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (oncePtr dataPtr vtablePtr closureAddr : BitVec 64)
    (P Q : X86.SepProp) (closureStackNeed : Nat)
    (rb0 rbP12 : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (hreal : codeAtomRealizesSlice onceCallAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hAlign0 : X86.rspAligned16 (rb0.readReg64 .rsp + 8#64))
    (hRspGe : 104 + 8 ≤ (rb0.readReg64 .rsp).toNat)
    (hCapLe : cap ≤ (rb0.readReg64 .rsp).toNat)
    (hCap : closureStackNeed + 112 ≤ cap)
    (hDf0 : rb0.rflags.df = false)
    (hDfP12 : rbP12.rflags.df = false)
    (hRspP12 : rbP12.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hRbpP12 : rbP12.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hRbxP12 : rbP12.readReg64 .rbx = oncePtr)
    (hR12P12 : rbP12.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64)
    (hZfFalse : rbP12.rflags.zf = false)
    (hSysDef : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hErrDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hSysGot : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hVtable : ctx ⊢ X86.ptsToU64 (vtablePtr + 0x20#64) .discarded closureAddr)
    (hClosure : FnSpecAt runCfg closureAddr ctx
      { cc := sysv6Cc
        stackNeed := closureStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ _ => Q } }) :
    let base := pl.atomAddr onceCallAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp0 := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x25#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        X86.regsOwn rbP12 ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
        X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToUninit (rbp0 - 0x40#64) 4 ∗
        X86.ptsToUninit (rbp0 - 0x3c#64) 1 ∗
        X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToU32 oncePtr .full 3#32 ∗ P)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          X86.ptsToU32 oncePtr .full 0#32 ∗ Q) := by
  intro base rsp0 rbp0
  have hcode : ∀ off len sub,
      sliceHasNoReloc onceCallAtom.relocs off len = true →
      off + len ≤ onceCallAtom.bytes.length →
      (onceCallAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hno hoff heq => codeAt_atom_noReloc_eq hreal hno hoff heq
  -- Branch NOT taken -> 0x2b..0x61 -> 0xea -> 0xf0
  have hJ0 := step_jcc_rel (cfg := runCfg) (pc := base + 0x25#64) (disp := 0x110#64)
    (cc := .e) (rb := rbP12) (bs := [0x0f#8, 0x84#8, 0x10#8, 0x01#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hJ0; simp only [List.length] at hJ0; rw [show X86.evalCond .e rbP12.rflags = false from by simp [X86.evalCond, hZfFalse],
    ite_eq_right (by decide),
    show base + 0x25#64 + BitVec.ofNat 64 6 = base + 0x2b#64 by bv_omega] at hJ0
  refine step_bind (hcode 0x25 6 _ (by decide) (by decide) (by decide)) hJ0 (by sep_perm) ?_
  -- 0x2b: mov r14, [rip+got(syscall)], 0x32: mov r15, [rip+got(__errno_location)]
  have hG1 := step_got_mov (cfg := runCfg) (atom := onceCallAtom) (pl := pl) (slice := slice)
    (r := { offset := 0x2e, kind := .gotpcrel, target := .sym "syscall" false, addend := (-4) })
    (rex := 0x4c#8) (modrm := 0x35#8) (rb := rbP12) (dst := .r14)
    hNoExt hreal onceCall_relocs_sorted_eq onceCall_relocs_pairwise onceCall_relocs_noTls
    onceCall_relocs_gap3 onceCall_relocs_clearAll (by decide) rfl rfl hSysDef rfl
    (fun s3 s4 s5 s6 => by
      change X86.decode [0x4c#8, 0x8b#8, 0x35#8, s3, s4, s5, s6] = _; rfl)
    (fun s3 s4 s5 s6 => by
      change X86.decode [0x4c#8, 0x8d#8, 0x35#8, s3, s4, s5, s6] = _; rfl)
    (fun s3 s4 s5 s6 => by
      change X86.decode [0x49#8, 0xc7#8, 0xc6#8, s3, s4, s5, s6] = _; rfl)
    rfl (by decide) (by decide)
  dsimp only at hG1
  rw [show base + BitVec.ofNat 64 (0x2e - 3) = base + 0x2b#64 by bv_omega,
    show base + 0x2b#64 + 7#64 = base + 0x32#64 by bv_omega] at hG1
  have hCtxG1 : ctx ⊢ (ctx ∗ GotSlotFrozen pl (.sym "syscall" false)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hSysGot)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCtxG1) ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rbP12 ∗ GotSlotFrozen pl (.sym "syscall" false)) ∗ _)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hG1) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0x32#64⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hpc => ?_; subst hpc
  let rbT1 := rbP12.writeReg64 .r14 (pl.codeTargetBase (.sym "syscall" false))
  have hG2 := step_got_mov (cfg := runCfg) (atom := onceCallAtom) (pl := pl) (slice := slice)
    (r := { offset := 0x35, kind := .gotpcrel, target := .sym "__errno_location" false, addend := (-4) })
    (rex := 0x4c#8) (modrm := 0x3d#8) (rb := rbT1) (dst := .r15)
    hNoExt hreal onceCall_relocs_sorted_eq onceCall_relocs_pairwise onceCall_relocs_noTls
    onceCall_relocs_gap3 onceCall_relocs_clearAll (by decide) rfl rfl hErrDef rfl
    (fun s3 s4 s5 s6 => by
      change X86.decode [0x4c#8, 0x8b#8, 0x3d#8, s3, s4, s5, s6] = _; rfl)
    (fun s3 s4 s5 s6 => by
      change X86.decode [0x4c#8, 0x8d#8, 0x3d#8, s3, s4, s5, s6] = _; rfl)
    (fun s3 s4 s5 s6 => by
      change X86.decode [0x49#8, 0xc7#8, 0xc7#8, s3, s4, s5, s6] = _; rfl)
    rfl (by decide) (by decide)
  dsimp only at hG2
  rw [show base + BitVec.ofNat 64 (0x35 - 3) = base + 0x32#64 by bv_omega,
    show base + 0x32#64 + 7#64 = base + 0x39#64 by bv_omega] at hG2
  have hCtxG2 : ctx ⊢ (ctx ∗ GotSlotFrozen pl (.sym "__errno_location" false)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hErrGot)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hCtxG2) ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rbT1 ∗ GotSlotFrozen pl (.sym "__errno_location" false)) ∗ _)) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hG2) fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜pc' = base + 0x39#64⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hpc => ?_; subst hpc
  let rbT2 := rbT1.writeReg64 .r15 (pl.codeTargetBase (.sym "__errno_location" false))
  -- 0x39: jmp 0x43
  have hT3 := step_jmp_rel (cfg := runCfg) (pc := base + 0x39#64) (disp := 8#64)
    (rb := rbT2) (bs := [0xeb#8, 0x08#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT3; rw [show base + 0x39#64 + BitVec.ofNat 64 2 + 8#64 = base + 0x43#64 by bv_omega] at hT3
  refine step_bind (hcode 0x39 2 _ (by decide) (by decide) (by decide)) hT3 (by sep_perm) ?_
  -- 0x43: mov ecx, r12d (= 3)
  have hT4 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x43#64) (dst := .rcx) (src := .r12)
    (rb := rbT2) (bs := [0x44#8, 0x89#8, 0xe1#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hT4; rw [show rbT2.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64 by
      simp [rbT2, rbT1, hR12P12, readReg64_writeReg64_of_ne],
    show (((3#32 : BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64 = 3#64 by decide,
    show base + 0x43#64 + BitVec.ofNat 64 3 = base + 0x46#64 by bv_omega] at hT4
  refine step_bind (hcode 0x43 3 _ (by decide) (by decide) (by decide)) hT4 (by sep_perm) ?_
  let rbT3 := rbT2.writeReg64 .rcx 3#64
  -- 0x46: and ecx, 3 (= 3)
  have hT5 := step_and_reg32_imm (cfg := runCfg) (pc := base + 0x46#64) (imm := 3#64)
    (r := .rcx) (rb := rbT3) (bs := [0x83#8, 0xe1#8, 0x03#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT5
  rw [show base + 0x46#64 + BitVec.ofNat 64 3 = base + 0x49#64 by bv_omega] at hT5
  refine step_bind_exists_pure (hcode 0x46 3 _ (by decide) (by decide) (by decide))
    hT5 (by sep_perm) fun rbT4 hAgT4 => ?_
  -- 0x49: mov edx, r12d (= 3)
  have hT6 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x49#64) (dst := .rdx) (src := .r12)
    (rb := rbT4) (bs := [0x44#8, 0x89#8, 0xe2#8]) (hNoExt _) (by decide) (by decide) (by decide)
  have hR12T4 : rbT4.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64 := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAgT4).symm
    simpa [rbT3, rbT2, rbT1, hR12P12, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
  simp only [List.length] at hT6; rw [hR12T4,
    show (((3#32 : BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64 = 3#64 by decide,
    show base + 0x49#64 + BitVec.ofNat 64 3 = base + 0x4c#64 by bv_omega] at hT6
  refine step_bind (hcode 0x49 3 _ (by decide) (by decide) (by decide)) hT6 (by sep_perm) ?_
  let rbT5 := rbT4.writeReg64 .rdx 3#64
  -- 0x4c: and edx, 4 (= 0)
  have hT7 := step_and_reg32_imm (cfg := runCfg) (pc := base + 0x4c#64) (imm := 4#64)
    (r := .rdx) (rb := rbT5) (bs := [0x83#8, 0xe2#8, 0x04#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT7
  rw [show base + 0x4c#64 + BitVec.ofNat 64 3 = base + 0x4f#64 by bv_omega] at hT7
  refine step_bind_exists_pure (hcode 0x4c 3 _ (by decide) (by decide) (by decide))
    hT7 (by sep_perm) fun rbT6 hAgT6 => ?_
  -- 0x4f: lea eax, [rcx - 2] (= 1)
  have hRcxT6 : rbT6.readReg64 .rcx = 3#64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rcx.toNat) = false) hAgT6).symm
    have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rcx.toNat) = false) hAgT4).symm
    simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rcx),
      rbT5] at h1
    rw [h1, h2, readReg64_setRFlags, readReg64_writeReg64_self]
    simp [rbT3, readReg64_writeReg64_self]
  have hRdxT6 : rbT6.readReg64 .rdx = 0#64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rdx.toNat) = false) hAgT6).symm
    rw [h1, readReg64_setRFlags, readReg64_writeReg64_self]
    simp [rbT5, readReg64_writeReg64_self]
  have hT8 := step_lea_reg32_baseDisp_w5 (cfg := runCfg) (pc := base + 0x4f#64)
    (disp := (-2#64)) (dst := .rax) (base := .rcx) (rb := rbT6)
    (bs := [0x8d#8, 0x41#8, 0xfe#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT8
  rw [hRcxT6, show ((3#64 + (-2#64) : BitVec 64) &&& 0xffffffff#64) = 1#64 by decide,
    show base + 0x4f#64 + BitVec.ofNat 64 3 = base + 0x52#64 by bv_omega] at hT8
  refine step_bind (hcode 0x4f 3 _ (by decide) (by decide) (by decide)) hT8 (by sep_perm) ?_
  let rbT7 := rbT6.writeReg64 .rax 1#64
  -- 0x52: cmp eax, 2 (1 < 2 -> CF = true)
  have hT9 := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x52#64) (imm := 2#64)
    (r := .rax) (rb := rbT7) (bs := [0x83#8, 0xf8#8, 0x02#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT9; rw [show base + 0x52#64 + BitVec.ofNat 64 3 = base + 0x55#64 by bv_omega] at hT9
  refine step_bind (hcode 0x52 3 _ (by decide) (by decide) (by decide)) hT9 (by sep_perm) ?_
  let rbT8 := rbT7.setRFlags
    (computeSub .D32 ((rbT7.readReg64 .rax).truncate 32 |>.zeroExtend 64)
      (2#64 &&& 0xffffffff#64) false rbT7.rflags.df).2
  -- 0x55: jae 0x70 (not taken!)
  have hJae := step_jcc_rel (cfg := runCfg) (pc := base + 0x55#64) (disp := 0x19#64)
    (cc := .ae) (rb := rbT8) (bs := [0x73#8, 0x19#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hAeFalse : X86.evalCond .ae rbT8.rflags = false := by
    simp [rbT8, rbT7, X86.evalCond, X86Regs.setRFlags, readReg64_writeReg64_self,
      computeSub, opSizeMask]
  simp only [List.length] at hJae; rw [hAeFalse, ite_eq_right (by decide),
    show base + 0x55#64 + BitVec.ofNat 64 2 = base + 0x57#64 by bv_omega] at hJae
  refine step_bind (hcode 0x55 2 _ (by decide) (by decide) (by decide)) hJae (by sep_perm) ?_
  -- 0x57: or edx, 1 (= 1)
  have hT10 := step_or_reg32_imm_w5 (cfg := runCfg) (pc := base + 0x57#64) (imm := 1#64)
    (dst := .rdx) (rb := rbT8) (bs := [0x83#8, 0xca#8, 0x01#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT10
  rw [show base + 0x57#64 + BitVec.ofNat 64 3 = base + 0x5a#64 by bv_omega] at hT10
  refine step_bind_exists_pure (hcode 0x57 3 _ (by decide) (by decide) (by decide))
    hT10 (by sep_perm) fun rbT9 hAgT9 => ?_
  -- 0x5a: mov eax, r12d (= 3)
  have hR12T9 : rbT9.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAgT9).symm
    have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAgT6).symm
    simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .r12),
      rbT8, rbT7, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .r12)] at h1
    rw [h1, h2]
    simpa [rbT5, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hR12T4
  have hT11 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x5a#64) (dst := .rax) (src := .r12)
    (rb := rbT9) (bs := [0x44#8, 0x89#8, 0xe0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hT11; rw [hR12T9,
    show (((3#32 : BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64 = 3#64 by decide,
    show base + 0x5a#64 + BitVec.ofNat 64 3 = base + 0x5d#64 by bv_omega] at hT11
  refine step_bind (hcode 0x5a 3 _ (by decide) (by decide) (by decide)) hT11 (by sep_perm) ?_
  let rbT10 := rbT9.writeReg64 .rax 3#64
  -- 0x5d: lock cmpxchg DWORD [rbx], edx  (3 -> 1, ZF = true)
  have hRbxT10 : rbT10.readReg64 .rbx = oncePtr := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgT9).symm
    have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgT6).symm
    have h3 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgT4).symm
    simp only [rbT10, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbx), h1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rbx),
      rbT8, rbT7, h2, rbT5, h3, rbT3, rbT2, rbT1,
      readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rbx),
      readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rbx),
      readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rbx), hRbxP12]
  have hRdxT10 : (rbT10.readReg64 .rdx).truncate 32 = 1#32 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rdx.toNat) = false) hAgT9).symm
    rw [show rbT10.readReg64 .rdx = rbT9.readReg64 .rdx from
      readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rdx) _, h1,
      readReg64_setRFlags, readReg64_writeReg64_self]
    have hD8 : rbT8.readReg64 .rdx = 0#64 := by
      simpa [rbT8, rbT7, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hRdxT6
    rw [hD8]; decide
  have hCmpx := step_lock_cmpxchg_mem32_eq (cfg := runCfg) (pc := base + 0x5d#64) (disp := 0#64)
    (base := .rbx) (src := .rdx) (rb := rbT10) (oldVal := 3#32)
    (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x13#8]) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp [rbT10, readReg64_writeReg64_self])
  simp only [List.length] at hCmpx
  rw [hRbxT10, BitVec.add_zero, hRdxT10,
    show base + 0x5d#64 + BitVec.ofNat 64 4 = base + 0x61#64 by bv_omega] at hCmpx
  refine step_bind (hcode 0x5d 4 _ (by decide) (by decide) (by decide)) hCmpx (by sep_perm) ?_
  let rbT11 := rbT10.setRFlags
    (computeSub .D32 ((3#32 : BitVec 32).zeroExtend 64) ((3#32 : BitVec 32).zeroExtend 64) false rbT10.rflags.df).2
  -- 0x61: je 0xea (taken!)
  have hJe1 := step_jcc_rel (cfg := runCfg) (pc := base + 0x61#64) (disp := 0x83#64)
    (cc := .e) (rb := rbT11) (bs := [0x0f#8, 0x84#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hE1True : X86.evalCond .e rbT11.rflags = true := by
    simp [rbT11, X86.evalCond, X86Regs.setRFlags, computeSub, opSizeMask]
  simp only [List.length] at hJe1; rw [hE1True, ite_eq_left rfl,
    show base + 0x61#64 + BitVec.ofNat 64 6 + 0x83#64 = base + 0xea#64 by bv_omega] at hJe1
  refine step_bind (hcode 0x61 6 _ (by decide) (by decide) (by decide)) hJe1 (by sep_perm) ?_
  -- 0xea: cmp ecx, 2 (3 != 2 -> ZF = false)
  have hRcxT11 : rbT11.readReg64 .rcx = 3#64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rcx.toNat) = false) hAgT9).symm
    simpa [rbT11, rbT10, rbT8, rbT7, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRcxT6] using h1
  have hCmp2 := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0xea#64) (imm := 2#64)
    (r := .rcx) (rb := rbT11) (bs := [0x83#8, 0xf9#8, 0x02#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hCmp2; rw [show base + 0xea#64 + BitVec.ofNat 64 3 = base + 0xed#64 by bv_omega] at hCmp2
  refine step_bind (hcode 0xea 3 _ (by decide) (by decide) (by decide)) hCmp2 (by sep_perm) ?_
  let rbT12 := rbT11.setRFlags
    (computeSub .D32 ((rbT11.readReg64 .rcx).truncate 32 |>.zeroExtend 64)
      (2#64 &&& 0xffffffff#64) false rbT11.rflags.df).2
  -- 0xed: sete al (al := 0)
  have hSete := step_setcc_reg8 (cfg := runCfg) (pc := base + 0xed#64) (cc := .e) (dst := .al)
    (rb := rbT12) (bs := [0x0f#8, 0x94#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hSete; rw [show base + 0xed#64 + BitVec.ofNat 64 3 = base + 0xf0#64 by bv_omega] at hSete
  refine step_bind (hcode 0xed 3 _ (by decide) (by decide) (by decide)) hSete (by sep_perm) ?_
  let rbF0 := rbT12.writeReg8 .al (if X86.evalCond .e rbT12.rflags then 1#8 else 0#8)
  have hDfT9 : rbT9.rflags.df = false := by
    have h1 := (agreeExcept_preserves_df hAgT9).symm
    have h2 := (agreeExcept_preserves_df hAgT6).symm
    have h3 := (agreeExcept_preserves_df hAgT4).symm
    have hDfT4 : rbT4.rflags.df = false := by
      simpa [rbT3, rbT2, rbT1, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags, hDfP12] using h3
    have hDfT6 : rbT6.rflags.df = false := by
      simpa [rbT5, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags, hDfT4] using h2
    simpa [rbT8, rbT7, X86Regs.writeReg64, X86Regs.setRFlags, computeSub, computeLogicFlags, hDfT6] using h1
  have hAlF0 : rbF0.readReg8 .al = 0#8 := by
    have hE : X86.evalCond .e rbT12.rflags = false := by
      simp [rbT12, hRcxT11, X86.evalCond, X86Regs.setRFlags, computeSub, opSizeMask]
    have hRax : rbF0.readReg64 .rax = rbT12.readReg64 .rax &&& 0xffffffffffffff00#64 := by
      have h0 : (if X86.evalCond .e rbT12.rflags then (1#8 : BitVec 8) else 0#8) = 0#8 := by
        rw [hE]; rfl
      change (rbT12.writeReg8 .al (if X86.evalCond .e rbT12.rflags then 1#8 else 0#8)).readReg64 .rax = _
      rw [h0]
      change (rbT12.writeReg64 .rax ((rbT12.readReg64 .rax &&& 0xffffffffffffff00#64) ||| (0#8 : BitVec 8).zeroExtend 64)).readReg64 .rax = _
      rw [readReg64_writeReg64_self, show (0#8 : BitVec 8).zeroExtend 64 = 0#64 from rfl, BitVec.or_zero]
    have hTr : rbF0.readReg8 .al = (rbF0.readReg64 .rax).truncate 8 := rfl
    rw [hTr, hRax]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, hi]
  have hTail := onceCall_tail_reaches oncePtr dataPtr vtablePtr closureAddr P Q closureStackNeed
    rb0 rbF0 retAddr cap hreal hNoExt hAlign0 hRspGe hCapLe hCap
    (by simp [rbF0, rbT12, rbT11, rbT10, X86Regs.writeReg8, X86Regs.writeReg64, X86Regs.setRFlags,
          computeSub, hDfT9])
    hDf0
    (by
      have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgT9).symm
      have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgT6).symm
      have h3 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgT4).symm
      simp only [rbF0, X86Regs.writeReg8, Reg8.toReg64, X86Regs.readReg64]
      change rbT12.readReg64 .rsp = rb0.readReg64 .rsp - 104#64
      simp only [rbT12, rbT11, rbT10, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rsp), h1,
        readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rsp),
        rbT8, rbT7, h2, rbT5, h3, rbT3, rbT2, rbT1,
        readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rsp),
        readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rsp),
        readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rsp), hRspP12])
    (by
      have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgT9).symm
      have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgT6).symm
      have h3 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgT4).symm
      simp only [rbF0, X86Regs.writeReg8, Reg8.toReg64, X86Regs.readReg64]
      change rbT12.readReg64 .rbp = rb0.readReg64 .rsp - 8#64
      simp only [rbT12, rbT11, rbT10, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbp), h1,
        readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rbp),
        rbT8, rbT7, h2, rbT5, h3, rbT3, rbT2, rbT1,
        readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rbp),
        readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rbp),
        readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rbp), hRbpP12])
    (by
      simp only [rbF0, X86Regs.writeReg8, Reg8.toReg64, X86Regs.readReg64]
      change rbT12.readReg64 .rbx = oncePtr
      simp [rbT12, rbT11, readReg64_setRFlags, hRbxT10])
    hAlF0 hVtable hClosure
  exact X86.Reaches.mono_pre (by sep_perm) hTail

private theorem onceCall_ignoreFalse_reaches {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (oncePtr dataPtr vtablePtr closureAddr : BitVec 64)
    (P Q : X86.SepProp) (closureStackNeed : Nat)
    (rb0 rbP12 : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (hreal : codeAtomRealizesSlice onceCallAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hAlign0 : X86.rspAligned16 (rb0.readReg64 .rsp + 8#64))
    (hRspGe : 104 + 8 ≤ (rb0.readReg64 .rsp).toNat)
    (hCapLe : cap ≤ (rb0.readReg64 .rsp).toNat)
    (hCap : closureStackNeed + 112 ≤ cap)
    (hDf0 : rb0.rflags.df = false)
    (hDfP12 : rbP12.rflags.df = false)
    (hRspP12 : rbP12.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hRbpP12 : rbP12.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hRbxP12 : rbP12.readReg64 .rbx = oncePtr)
    (hR12P12 : rbP12.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64)
    (hZfTrue : rbP12.rflags.zf = true)
    (hNoIgnoreTbl : ctx ⊢ RODataAtomLoaded onceCallJumpTableAtom pl)
    (hVtable : ctx ⊢ X86.ptsToU64 (vtablePtr + 0x20#64) .discarded closureAddr)
    (hClosure : FnSpecAt runCfg closureAddr ctx
      { cc := sysv6Cc
        stackNeed := closureStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ _ => Q } }) :
    let base := pl.atomAddr onceCallAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp0 := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x25#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        X86.regsOwn rbP12 ∗
        X86.retSlot rsp0 retAddr ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
        X86.ptsToU64 (rbp0 - 0x50#64) .full vtablePtr ∗
        X86.ptsToU64 (rbp0 - 0x48#64) .full dataPtr ∗
        X86.ptsToUninit (rbp0 - 0x40#64) 4 ∗
        X86.ptsToUninit (rbp0 - 0x3c#64) 1 ∗
        X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToU32 oncePtr .full 3#32 ∗ P)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          X86.ptsToU32 oncePtr .full 0#32 ∗ Q) := by
  intro base rsp0 rbp0
  have hcode : ∀ off len sub,
      sliceHasNoReloc onceCallAtom.relocs off len = true →
      off + len ≤ onceCallAtom.bytes.length →
      (onceCallAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hno hoff heq => codeAt_atom_noReloc_eq hreal hno hoff heq
  -- Branch TAKEN -> 0x13b..0x155 -> 0x187..0x191 -> 0x242..0x249 -> 0xf0
  have hJ0 := step_jcc_rel (cfg := runCfg) (pc := base + 0x25#64) (disp := 0x110#64)
    (cc := .e) (rb := rbP12) (bs := [0x0f#8, 0x84#8, 0x10#8, 0x01#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hJ0; simp only [List.length] at hJ0; rw [show X86.evalCond .e rbP12.rflags = true from by simp [X86.evalCond, hZfTrue],
    ite_eq_left rfl,
    show base + 0x25#64 + BitVec.ofNat 64 6 + 0x110#64 = base + 0x13b#64 by bv_omega] at hJ0
  refine step_bind (hcode 0x25 6 _ (by decide) (by decide) (by decide)) hJ0 (by sep_perm) ?_
  -- 0x13b: mov eax, r12d (= 3)
  have hF1 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x13b#64) (dst := .rax) (src := .r12)
    (rb := rbP12) (bs := [0x44#8, 0x89#8, 0xe0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF1; rw [hR12P12,
    show (((3#32 : BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64 = 3#64 by decide,
    show base + 0x13b#64 + BitVec.ofNat 64 3 = base + 0x13e#64 by bv_omega] at hF1
  refine step_bind (hcode 0x13b 3 _ (by decide) (by decide) (by decide)) hF1 (by sep_perm) ?_
  let rbN1 := rbP12.writeReg64 .rax 3#64
  -- 0x13e: and eax, 3 (= 3)
  have hF2 := step_and_reg32_imm (cfg := runCfg) (pc := base + 0x13e#64) (imm := 3#64)
    (r := .rax) (rb := rbN1) (bs := [0x83#8, 0xe0#8, 0x03#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF2
  rw [show base + 0x13e#64 + BitVec.ofNat 64 3 = base + 0x141#64 by bv_omega] at hF2
  refine step_bind_exists_pure (hcode 0x13e 3 _ (by decide) (by decide) (by decide))
    hF2 (by sep_perm) fun rbN2 hAgN2 => ?_
  -- 0x141: mov ecx, r12d (= 3)
  have hR12N2 : rbN2.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64 := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAgN2).symm
    simpa [rbN1, hR12P12, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
  have hF3 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x141#64) (dst := .rcx) (src := .r12)
    (rb := rbN2) (bs := [0x44#8, 0x89#8, 0xe1#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF3; rw [hR12N2,
    show (((3#32 : BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64 = 3#64 by decide,
    show base + 0x141#64 + BitVec.ofNat 64 3 = base + 0x144#64 by bv_omega] at hF3
  refine step_bind (hcode 0x141 3 _ (by decide) (by decide) (by decide)) hF3 (by sep_perm) ?_
  let rbN3 := rbN2.writeReg64 .rcx 3#64
  -- 0x144: and ecx, 4 (= 0)
  have hF4 := step_and_reg32_imm (cfg := runCfg) (pc := base + 0x144#64) (imm := 4#64)
    (r := .rcx) (rb := rbN3) (bs := [0x83#8, 0xe1#8, 0x04#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF4
  rw [show base + 0x144#64 + BitVec.ofNat 64 3 = base + 0x147#64 by bv_omega] at hF4
  refine step_bind_exists_pure (hcode 0x144 3 _ (by decide) (by decide) (by decide))
    hF4 (by sep_perm) fun rbN4 hAgN4 => ?_
  -- 0x147: lea r15, [rip + pc32(onceCallJumpTableAtom)]
  have hPc := codeAt_pc32_bytes hreal
    (r := { offset := 0x14a, kind := .pc32, target := .atom onceCallJumpTableAtom.id 0, addend := (-4) })
    (by decide) (Or.inl rfl)
    (by intro r' hr'; have hnt := onceCall_relocs_noTls r' hr'; simp [hnt.1, hnt.2])
    (off := 0x147) (len := 7)
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by simp))
  dsimp only at hPc
  rcases hPc with ⟨hwLen, hAddrEq, hSliceSub⟩
  obtain ⟨w0, w1, w2, w3, hwEq⟩ := list_eq_four hwLen
  have hPreEq : (onceCallAtom.bytes.drop 0x147).take (0x14a - 0x147) = [0x4c#8, 0x8d#8, 0x3d#8] := by decide
  have hSufEq : (onceCallAtom.bytes.drop (0x14a + 4)).take (0x147 + 7 - (0x14a + 4)) = [] := by decide
  rw [hPreEq, hSufEq, hwEq] at hSliceSub
  rw [hwEq] at hAddrEq
  have hTblEq : base + 0x14e#64 + (w3 ++ w2 ++ w1 ++ w0 : BitVec 32).signExtend 64 =
      pl.atomAddr onceCallJumpTableAtom.id := by
    have h1 : pl.codeTargetBase (.atom onceCallJumpTableAtom.id 0) +
        BitVec.ofInt 64 (-4 + (↑(0x147 : Nat) + ↑(7 : Nat) - ↑(0x14a : Nat))) =
        pl.atomAddr onceCallJumpTableAtom.id := by
      have hi : ((-4 : Int) + (↑(0x147 : Nat) + ↑(7 : Nat) - ↑(0x14a : Nat))) = 0 := by omega
      rw [hi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change pl.atomAddr onceCallJumpTableAtom.id + 0#64 = _
      exact BitVec.add_zero _
    rw [bv32_append_eq_word32OfBytesLE]
    have hAddrEq' : base + 0x14e#64 +
        (X86.Obj.word32OfBytesLE [w0, w1, w2, w3] 0).signExtend 64 =
        pl.codeTargetBase (.atom onceCallJumpTableAtom.id 0) +
          BitVec.ofInt 64 (-4 + (↑(0x147 : Nat) + ↑(7 : Nat) - ↑(0x14a : Nat))) := by
      simpa [base, show base + BitVec.ofNat 64 (0x147 + 7) = base + 0x14e#64 by bv_omega] using hAddrEq
    exact hAddrEq'.trans h1
  have hF5 := step_lea_rip (cfg := runCfg) (pc := base + 0x147#64)
    (disp := (w3 ++ w2 ++ w1 ++ w0 : BitVec 32).signExtend 64) (dst := .r15) (rb := rbN4)
    (bs := [0x4c#8, 0x8d#8, 0x3d#8, w0, w1, w2, w3])
    (hNoExt _) (by simp) (by simp) (by
      change X86.decode [0x4c#8, 0x8d#8, 0x3d#8, w0, w1, w2, w3] = _; rfl)
  simp only [List.length] at hF5; rw [show base + 0x147#64 + BitVec.ofNat 64 7 = base + 0x14e#64 by bv_omega, hTblEq] at hF5
  refine step_bind (by simpa [base] using hSliceSub) hF5 (by sep_perm) ?_
  let rbN5 := rbN4.writeReg64 .r15 (pl.atomAddr onceCallJumpTableAtom.id)
  -- Extract jump table entry 3 from `RODataAtomLoaded onceCallJumpTableAtom pl`
  have hCtxTbl : ctx ⊢ (ctx ∗ RODataAtomLoaded onceCallJumpTableAtom pl) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hNoIgnoreTbl)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.Entails.trans hCtxTbl (X86.sepConj_mono_right ctx (onceCall_jumpTable_entry3 pl)))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ d : BitVec 32,
    ⌜pl.atomAddr onceCallJumpTableAtom.id + d.signExtend 64 = base + 0x187#64⌝ ∗
    X86.ptsToU32 (pl.atomAddr onceCallJumpTableAtom.id + 0xc#64) .discarded d) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun jtOff => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    (⌜pl.atomAddr onceCallJumpTableAtom.id + jtOff.signExtend 64 = base + 0x187#64⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hJtAddr => ?_
  -- 0x14e: movsxd rax, DWORD [r15 + rax*4]
  have hRaxN5 : rbN5.readReg64 .rax = 3#64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rax.toNat) = false) hAgN4).symm
    have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rax.toNat) = false) hAgN2).symm
    rw [show rbN5.readReg64 .rax = rbN4.readReg64 .rax from
      readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rax) _, h1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rax),
      readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rax), h2,
      readReg64_setRFlags, readReg64_writeReg64_self]
    simp [rbN1, readReg64_writeReg64_self]
  have hF6 := step_movsxd_reg64_mem32_sib4_w5 (cfg := runCfg) (pc := base + 0x14e#64)
    (dst := .rax) (base := .r15) (idx := .rax) (rb := rbN5) (dq := .discarded) (v := jtOff)
    (bs := [0x49#8, 0x63#8, 0x04#8, 0x87#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF6
  rw [show rbN5.readReg64 .r15 = pl.atomAddr onceCallJumpTableAtom.id by simp [rbN5, readReg64_writeReg64_self],
    hRaxN5, show (3#64 : BitVec 64) <<< 2 = 0xc#64 by decide,
    show base + 0x14e#64 + BitVec.ofNat 64 4 = base + 0x152#64 by bv_omega] at hF6
  refine step_bind (hcode 0x14e 4 _ (by decide) (by decide) (by decide)) hF6 (by sep_perm) ?_
  let rbN6 := rbN5.writeReg64 .rax (jtOff.signExtend 64)
  -- 0x152: add rax, r15  (= base + 0x187)
  have hF7 := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x152#64) (dst := .rax) (src := .r15)
    (rb := rbN6) (bs := [0x4c#8, 0x01#8, 0xf8#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hF7; rw [show rbN6.readReg64 .rax = jtOff.signExtend 64 by simp [rbN6, readReg64_writeReg64_self],
    show rbN6.readReg64 .r15 = pl.atomAddr onceCallJumpTableAtom.id by
      simp [rbN6, rbN5, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    show jtOff.signExtend 64 + pl.atomAddr onceCallJumpTableAtom.id = base + 0x187#64 by
      rw [BitVec.add_comm]; exact hJtAddr,
    show base + 0x152#64 + BitVec.ofNat 64 3 = base + 0x155#64 by bv_omega] at hF7
  refine step_bind (hcode 0x152 3 _ (by decide) (by decide) (by decide)) hF7 (by sep_perm) ?_
  let rbN7 := (rbN6.writeReg64 .rax (base + 0x187#64)).setRFlags
    (computeAdd .Q64 (jtOff.signExtend 64) (pl.atomAddr onceCallJumpTableAtom.id) false rbN6.rflags.df).2
  -- 0x155: jmp rax  (-> base + 0x187)
  have hF8 := step_jmp_reg64 (cfg := runCfg) (pc := base + 0x155#64) (r := .rax) (rb := rbN7)
    (bs := [0xff#8, 0xe0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show rbN7.readReg64 .rax = base + 0x187#64 by
    simp [rbN7, readReg64_setRFlags, readReg64_writeReg64_self]] at hF8
  refine step_bind (hcode 0x155 2 _ (by decide) (by decide) (by decide)) hF8 (by sep_perm) ?_
  -- 0x187: or ecx, 1 (= 1)
  have hRcxN7 : rbN7.readReg64 .rcx = 0#64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rcx.toNat) = false) hAgN4).symm
    rw [show rbN7.readReg64 .rcx = rbN4.readReg64 .rcx by
      simp [rbN7, rbN6, rbN5, readReg64_setRFlags, readReg64_writeReg64_of_ne],
      h1, readReg64_setRFlags, readReg64_writeReg64_self]
    simp [rbN3, readReg64_writeReg64_self]
  have hF9 := step_or_reg32_imm_w5 (cfg := runCfg) (pc := base + 0x187#64) (imm := 1#64)
    (dst := .rcx) (rb := rbN7) (bs := [0x83#8, 0xc9#8, 0x01#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF9
  rw [show base + 0x187#64 + BitVec.ofNat 64 3 = base + 0x18a#64 by bv_omega] at hF9
  refine step_bind_exists_pure (hcode 0x187 3 _ (by decide) (by decide) (by decide))
    hF9 (by sep_perm) fun rbN8 hAgN8 => ?_
  -- 0x18a: mov eax, r12d (= 3)
  have hR12N8 : rbN8.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAgN8).symm
    have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAgN4).symm
    simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .r12),
      rbN7, rbN6, rbN5, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .r12),
      readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .r12)] at h1
    rw [h1, h2]
    simpa [rbN3, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hR12N2
  have hF10 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x18a#64) (dst := .rax) (src := .r12)
    (rb := rbN8) (bs := [0x44#8, 0x89#8, 0xe0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hF10; rw [hR12N8,
    show (((3#32 : BitVec 32).zeroExtend 64).truncate 32).zeroExtend 64 = 3#64 by decide,
    show base + 0x18a#64 + BitVec.ofNat 64 3 = base + 0x18d#64 by bv_omega] at hF10
  refine step_bind (hcode 0x18a 3 _ (by decide) (by decide) (by decide)) hF10 (by sep_perm) ?_
  let rbN9 := rbN8.writeReg64 .rax 3#64
  -- 0x18d: lock cmpxchg DWORD [rbx], ecx  (3 -> 1, ZF = true)
  have hRbxN9 : rbN9.readReg64 .rbx = oncePtr := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgN8).symm
    have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgN4).symm
    have h3 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgN2).symm
    simp only [rbN9, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbx), h1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rbx),
      rbN7, rbN6, rbN5, readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rbx),
      h2, rbN3, h3, rbN1, hRbxP12]
  have hRcxN9 : (rbN9.readReg64 .rcx).truncate 32 = 1#32 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rcx.toNat) = false) hAgN8).symm
    rw [show rbN9.readReg64 .rcx = rbN8.readReg64 .rcx from
      readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rcx) _, h1,
      readReg64_setRFlags, readReg64_writeReg64_self, hRcxN7]
    decide
  have hCmpx2 := step_lock_cmpxchg_mem32_eq (cfg := runCfg) (pc := base + 0x18d#64) (disp := 0#64)
    (base := .rbx) (src := .rcx) (rb := rbN9) (oldVal := 3#32)
    (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x0b#8]) (hNoExt _) (by decide) (by decide) (by decide)
    (by simp [rbN9, readReg64_writeReg64_self])
  simp only [List.length] at hCmpx2
  rw [hRbxN9, BitVec.add_zero, hRcxN9,
    show base + 0x18d#64 + BitVec.ofNat 64 4 = base + 0x191#64 by bv_omega] at hCmpx2
  refine step_bind (hcode 0x18d 4 _ (by decide) (by decide) (by decide)) hCmpx2 (by sep_perm) ?_
  let rbN10 := rbN9.setRFlags
    (computeSub .D32 ((3#32 : BitVec 32).zeroExtend 64) ((3#32 : BitVec 32).zeroExtend 64) false rbN9.rflags.df).2
  -- 0x191: je 0x242 (taken!)
  have hJe2 := step_jcc_rel (cfg := runCfg) (pc := base + 0x191#64) (disp := 0xab#64)
    (cc := .e) (rb := rbN10) (bs := [0x0f#8, 0x84#8, 0xab#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hE2True : X86.evalCond .e rbN10.rflags = true := by
    simp [rbN10, X86.evalCond, X86Regs.setRFlags, computeSub, opSizeMask]
  simp only [List.length] at hJe2; rw [hE2True, ite_eq_left rfl,
    show base + 0x191#64 + BitVec.ofNat 64 6 + 0xab#64 = base + 0x242#64 by bv_omega] at hJe2
  refine step_bind (hcode 0x191 6 _ (by decide) (by decide) (by decide)) hJe2 (by sep_perm) ?_
  -- 0x242: xor eax, eax
  have hXor := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x242#64) (r := .rax)
    (rb := rbN10) (bs := [0x31#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hXor; rw [show base + 0x242#64 + BitVec.ofNat 64 2 = base + 0x244#64 by bv_omega] at hXor
  refine step_bind_exists_pure (hcode 0x242 2 _ (by decide) (by decide) (by decide))
    hXor (by sep_perm) fun rbN11 hAgN11 => ?_
  -- 0x244: jmp 0xf0
  have hJmpF0 := step_jmp_rel (cfg := runCfg) (pc := base + 0x244#64) (disp := (-0x159#64))
    (rb := rbN11) (bs := [0xe9#8, 0xa7#8, 0xfe#8, 0xff#8, 0xff#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hJmpF0; rw [show base + 0x244#64 + BitVec.ofNat 64 5 + (-0x159#64) = base + 0xf0#64 by bv_omega] at hJmpF0
  refine step_bind (hcode 0x244 5 _ (by decide) (by decide) (by decide)) hJmpF0 (by sep_perm) ?_
  have hDfN8 : rbN8.rflags.df = false := by
    have h1 := (agreeExcept_preserves_df hAgN8).symm
    have h2 := (agreeExcept_preserves_df hAgN4).symm
    have h3 := (agreeExcept_preserves_df hAgN2).symm
    have hDfN2 : rbN2.rflags.df = false := by
      simpa [rbN1, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags, hDfP12] using h3
    have hDfN4 : rbN4.rflags.df = false := by
      simpa [rbN3, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags, hDfN2] using h2
    simpa [rbN7, rbN6, rbN5, X86Regs.writeReg64, X86Regs.setRFlags,
      computeAdd, computeLogicFlags, hDfN4] using h1
  have hDfN11 : rbN11.rflags.df = false := by
    have h1 := (agreeExcept_preserves_df hAgN11).symm
    simpa [rbN10, rbN9, X86Regs.writeReg64, X86Regs.setRFlags, computeSub, computeLogicFlags, hDfN8] using h1
  have hAlN11 : rbN11.readReg8 .al = 0#8 := by
    have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rax.toNat) = false) hAgN11).symm
    have hRax0 : rbN11.readReg64 .rax = 0#64 := by
      rw [h1, readReg64_setRFlags, readReg64_writeReg64_self]
    unfold X86Regs.readReg8 Reg8.toReg64
    change (rbN11.readReg64 .rax).truncate 8 = 0#8
    rw [hRax0]; rfl
  have hTail := onceCall_tail_reaches oncePtr dataPtr vtablePtr closureAddr P Q closureStackNeed
    rb0 rbN11 retAddr cap hreal hNoExt hAlign0 hRspGe hCapLe hCap hDfN11 hDf0
    (by
      have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgN11).symm
      have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgN8).symm
      have h3 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgN4).symm
      have h4 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAgN2).symm
      simp only [h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rsp),
        rbN10, rbN9, h2, readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rsp),
        rbN7, rbN6, rbN5, readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rsp),
        h3, rbN3, h4, rbN1, hRspP12])
    (by
      have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgN11).symm
      have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgN8).symm
      have h3 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgN4).symm
      have h4 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAgN2).symm
      simp only [h1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbp),
        rbN10, rbN9, h2, readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rbp),
        rbN7, rbN6, rbN5, readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rbp),
        h3, rbN3, h4, rbN1, hRbpP12])
    (by
      have h1 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAgN11).symm
      simpa [rbN10, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbxN9] using h1)
    hAlN11 hVtable hClosure
  exact X86.Reaches.mono_pre (by sep_perm) hTail


/-- Placement-generic proof of `std::sys::sync::once::futex::Once::call` from `Once = 3#32`
    (`INCOMPLETE`) to `Once = 0#32` (`COMPLETE`) for BOTH `ignorePoisoning = true` and
    `ignorePoisoning = false`, with tight parametric stack `closureStackNeed + 112`. -/
public theorem onceCall_cold_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (oncePtr dataPtr vtablePtr closureAddr : BitVec 64)
    (ignorePoisoning : Bool) (P Q : X86.SepProp) (closureStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hVtable : ctx ⊢ X86.ptsToU64 (vtablePtr + 0x20#64) .discarded closureAddr)
    (hIgnoreGot : ignorePoisoning = true →
      pl.isUndefWeakTarget (.sym "syscall" false) = false ∧
      pl.isUndefWeakTarget (.sym "__errno_location" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "syscall" false)) ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false)))
    (hNoIgnoreTbl : ignorePoisoning = false →
      ctx ⊢ RODataAtomLoaded onceCallJumpTableAtom pl)
    (hClosure : FnSpecAt runCfg closureAddr ctx
      { cc := sysv6Cc
        stackNeed := closureStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ _ => Q } }) :
    FnSpecAt runCfg (pl.atomAddr onceCallAtom.id) ctx
      (onceCallColdFnSpec oncePtr dataPtr vtablePtr ignorePoisoning P Q
        (closureStackNeed + 112) tls) := by
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [onceCallColdFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    (⌜rb0.readReg64 .rdi = oncePtr ∧
      (if ignorePoisoning then (rb0.readReg64 .rsi).truncate 32 ≠ 0#32
       else (rb0.readReg64 .rsi).truncate 32 = 0#32) ∧
      rb0.readReg64 .rdx = dataPtr ∧ rb0.readReg64 .rcx = vtablePtr⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun ⟨hRdi0, hRsi0, hRdx0, hRcx0⟩ => ?_
  -- Extract CodeAtomLoaded slice
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hCode))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded onceCallAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr onceCallAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let rbp0 := rsp0 - 8#64
  have hcode : ∀ off len sub,
      sliceHasNoReloc onceCallAtom.relocs off len = true →
      off + len ≤ onceCallAtom.bytes.length →
      (onceCallAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hno hoff heq => codeAt_atom_noReloc_eq hreal hno hoff heq
  -- Extract stackBytes bounds and split 104-byte frame
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
  -- Wait: use stackBytes_split directly (which also gives `104 ≤ rsp0.toNat` via `stackBytes_bounds`!)
  -- First grab `cap ≤ rsp0.toNat`
  have hStkSplit : X86.stackBytes rsp0 cap ⊢
      ⌜cap ≤ rsp0.toNat⌝ ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗
      X86.ptsToUninit (rbp0 - 0x50#64) 8 ∗
      X86.ptsToUninit (rbp0 - 0x48#64) 8 ∗
      X86.ptsToUninit (rbp0 - 0x40#64) 4 ∗
      X86.ptsToUninit (rbp0 - 0x3c#64) 1 ∗
      X86.ptsToUninit (rbp0 - 0x3b#64) 19 ∗
      X86.stackBytes (rsp0 - 104#64) (cap - 104) := by
    have hB := X86.extract_pers (stackBytes_cap_le_rsp rsp0 cap)
    have hSp := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 104) (by omega)
    refine X86.Entails.trans hB (X86.pure_sepConj_elim_left fun ⟨hLe, _⟩ => ?_)
    refine X86.pure_sepConj_intro_left hLe ?_
    refine X86.Entails.trans hSp ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 104#64) 104 ∗ _)) ?_
    have h1 := uninit_split (a := rsp0 - 104#64) (n := 16) (m := 88) (by decide)
    have h2 := uninit_split (a := rbp0 - 0x50#64) (n := 8) (m := 80) (by decide)
    have h3 := uninit_split (a := rbp0 - 0x48#64) (n := 8) (m := 72) (by decide)
    have h4 := uninit_split (a := rbp0 - 0x40#64) (n := 4) (m := 68) (by decide)
    have h5 := uninit_split (a := rbp0 - 0x3c#64) (n := 1) (m := 67) (by decide)
    have h6 := uninit_split (a := rbp0 - 0x3b#64) (n := 19) (m := 48) (by decide)
    have h7 := uninit_split (a := rsp0 - 48#64) (n := 8) (m := 40) (by decide)
    have h8 := uninit_split (a := rsp0 - 40#64) (n := 8) (m := 32) (by decide)
    have h9 := uninit_split (a := rsp0 - 32#64) (n := 8) (m := 24) (by decide)
    have h10 := uninit_split (a := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
    have h11 := uninit_split (a := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
    rw [show rsp0 - 104#64 + BitVec.ofNat 64 16 = rbp0 - 0x50#64 by dsimp only [rbp0]; bv_omega,
      show rsp0 - 104#64 = rbp0 - 0x60#64 by dsimp only [rbp0]; bv_omega] at h1
    rw [show rbp0 - 0x50#64 + BitVec.ofNat 64 8 = rbp0 - 0x48#64 by bv_omega] at h2
    rw [show rbp0 - 0x48#64 + BitVec.ofNat 64 8 = rbp0 - 0x40#64 by bv_omega] at h3
    rw [show rbp0 - 0x40#64 + BitVec.ofNat 64 4 = rbp0 - 0x3c#64 by bv_omega] at h4
    rw [show rbp0 - 0x3c#64 + BitVec.ofNat 64 1 = rbp0 - 0x3b#64 by bv_omega] at h5
    rw [show rbp0 - 0x3b#64 + BitVec.ofNat 64 19 = rsp0 - 48#64 by dsimp only [rbp0]; bv_omega] at h6
    rw [show rsp0 - 48#64 + BitVec.ofNat 64 8 = rsp0 - 40#64 by bv_omega] at h7
    rw [show rsp0 - 40#64 + BitVec.ofNat 64 8 = rsp0 - 32#64 by bv_omega] at h8
    rw [show rsp0 - 32#64 + BitVec.ofNat 64 8 = rsp0 - 24#64 by bv_omega] at h9
    rw [show rsp0 - 24#64 + BitVec.ofNat 64 8 = rsp0 - 16#64 by bv_omega] at h10
    rw [show rsp0 - 16#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 by bv_omega] at h11
    have h1' : X86.ptsToUninit (rsp0 - 104#64) 104 ⊢
        (X86.ptsToUninit (rbp0 - 0x60#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x50#64) 88) := by
      simpa [show rsp0 - 104#64 = rbp0 - 0x60#64 by dsimp only [rbp0]; bv_omega] using h1
    refine X86.Entails.trans (X86.sepConj_mono_left _ h1') ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x50#64) 88 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h2) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x48#64) 80 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h3) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x40#64) 72 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h4) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x3c#64) 68 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h5) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x3b#64) 67 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h6) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 48#64) 48 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h7) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 40#64) 40 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h8) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 32#64) 32 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h9) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 24#64) 24 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h10) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 16#64) 16 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h11) ?_
    sep_perm
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStkSplit) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜cap ≤ rsp0.toNat⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hCapLe => ?_
  -- Prologue 0x0..0x25: push rbp; mov rbp, rsp; push r15..r12, rbx; sub rsp, 0x38
  have hP0 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (src := .rbp) (rb := rb0)
    (bs := [0x55#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP0; rw [show base + BitVec.ofNat 64 1 = base + 1#64 by bv_omega] at hP0
  refine step_bind (by simpa using hcode 0 1 _ (by decide) (by decide) (by decide)) hP0 (by sep_perm) ?_
  let rbP1 := rb0.writeReg64 .rsp rbp0
  have hP1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (dst := .rbp) (src := .rsp)
    (rb := rbP1) (bs := [0x48#8, 0x89#8, 0xe5#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hP1; rw [show rbP1.readReg64 .rsp = rbp0 by simp [rbP1, readReg64_writeReg64_self],
    show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by bv_omega] at hP1
  refine step_bind (hcode 1 3 _ (by decide) (by decide) (by decide)) hP1 (by sep_perm) ?_
  let rbP2 := rbP1.writeReg64 .rbp rbp0
  have hP2 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (src := .r15) (rb := rbP2)
    (bs := [0x41#8, 0x57#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP2; simp only [List.length] at hP2; rw [show rbP2.readReg64 .rsp = rbp0 by simp [rbP2, rbP1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    show rbp0 - 8#64 = rsp0 - 16#64 by dsimp only [rbp0]; bv_omega,
    show rbP2.readReg64 .r15 = rb0.readReg64 .r15 by simp [rbP2, rbP1, readReg64_writeReg64_of_ne],
    show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by bv_omega] at hP2
  refine step_bind (hcode 4 2 _ (by decide) (by decide) (by decide)) hP2 (by sep_perm) ?_
  let rbP3 := rbP2.writeReg64 .rsp (rsp0 - 16#64)
  have hP3 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (src := .r14) (rb := rbP3)
    (bs := [0x41#8, 0x56#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP3; simp only [List.length] at hP3; rw [show rbP3.readReg64 .rsp = rsp0 - 16#64 by simp [rbP3, readReg64_writeReg64_self],
    show rsp0 - 16#64 - 8#64 = rsp0 - 24#64 by bv_omega,
    show rbP3.readReg64 .r14 = rb0.readReg64 .r14 by simp [rbP3, rbP2, rbP1, readReg64_writeReg64_of_ne],
    show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by bv_omega] at hP3
  refine step_bind (hcode 6 2 _ (by decide) (by decide) (by decide)) hP3 (by sep_perm) ?_
  let rbP4 := rbP3.writeReg64 .rsp (rsp0 - 24#64)
  have hP4 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (src := .r13) (rb := rbP4)
    (bs := [0x41#8, 0x55#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP4; simp only [List.length] at hP4; rw [show rbP4.readReg64 .rsp = rsp0 - 24#64 by simp [rbP4, readReg64_writeReg64_self],
    show rsp0 - 24#64 - 8#64 = rsp0 - 32#64 by bv_omega,
    show rbP4.readReg64 .r13 = rb0.readReg64 .r13 by simp [rbP4, rbP3, rbP2, rbP1, readReg64_writeReg64_of_ne],
    show base + 8#64 + BitVec.ofNat 64 2 = base + 0xa#64 by bv_omega] at hP4
  refine step_bind (hcode 8 2 _ (by decide) (by decide) (by decide)) hP4 (by sep_perm) ?_
  let rbP5 := rbP4.writeReg64 .rsp (rsp0 - 32#64)
  have hP5 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (src := .r12) (rb := rbP5)
    (bs := [0x41#8, 0x54#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP5; simp only [List.length] at hP5; rw [show rbP5.readReg64 .rsp = rsp0 - 32#64 by simp [rbP5, readReg64_writeReg64_self],
    show rsp0 - 32#64 - 8#64 = rsp0 - 40#64 by bv_omega,
    show rbP5.readReg64 .r12 = rb0.readReg64 .r12 by simp [rbP5, rbP4, rbP3, rbP2, rbP1, readReg64_writeReg64_of_ne],
    show base + 0xa#64 + BitVec.ofNat 64 2 = base + 0xc#64 by bv_omega] at hP5
  refine step_bind (hcode 0xa 2 _ (by decide) (by decide) (by decide)) hP5 (by sep_perm) ?_
  let rbP6 := rbP5.writeReg64 .rsp (rsp0 - 40#64)
  have hP6 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64) (src := .rbx) (rb := rbP6)
    (bs := [0x53#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP6; simp only [List.length] at hP6; rw [show rbP6.readReg64 .rsp = rsp0 - 40#64 by simp [rbP6, readReg64_writeReg64_self],
    show rsp0 - 40#64 - 8#64 = rsp0 - 48#64 by bv_omega,
    show rbP6.readReg64 .rbx = rb0.readReg64 .rbx by simp [rbP6, rbP5, rbP4, rbP3, rbP2, rbP1, readReg64_writeReg64_of_ne],
    show base + 0xc#64 + BitVec.ofNat 64 1 = base + 0xd#64 by bv_omega] at hP6
  refine step_bind (hcode 0xc 1 _ (by decide) (by decide) (by decide)) hP6 (by sep_perm) ?_
  let rbP7 := rbP6.writeReg64 .rsp (rsp0 - 48#64)
  have hP7 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xd#64) (imm := 0x38#64)
    (r := .rsp) (rb := rbP7) (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP7
  rw [show rbP7.readReg64 .rsp = rsp0 - 48#64 by simp [rbP7, readReg64_writeReg64_self],
    show rsp0 - 48#64 - 0x38#64 = rsp0 - 104#64 by bv_omega,
    show base + 0xd#64 + BitVec.ofNat 64 4 = base + 0x11#64 by bv_omega] at hP7
  refine step_bind (hcode 0xd 4 _ (by decide) (by decide) (by decide)) hP7 (by sep_perm) ?_
  let rbP8 := (rbP7.writeReg64 .rsp (rsp0 - 104#64)).setRFlags
    (computeSub .Q64 (rsp0 - 48#64) 0x38#64 false rbP7.rflags.df).2
  -- 0x11: mov rbx, rdi
  have hP8 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x11#64) (dst := .rbx) (src := .rdi)
    (rb := rbP8) (bs := [0x48#8, 0x89#8, 0xfb#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hP8; rw [show rbP8.readReg64 .rdi = oncePtr by
      simp [rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, rbP1, readReg64_setRFlags,
        readReg64_writeReg64_of_ne, hRdi0],
    show base + 0x11#64 + BitVec.ofNat 64 3 = base + 0x14#64 by bv_omega] at hP8
  refine step_bind (hcode 0x11 3 _ (by decide) (by decide) (by decide)) hP8 (by sep_perm) ?_
  let rbP9 := rbP8.writeReg64 .rbx oncePtr
  -- 0x14: mov r12d, DWORD [rdi]  (= 3#32)
  have hP9 := step_mov_reg32_mem32_w5 (cfg := runCfg) (pc := base + 0x14#64) (disp := 0#64)
    (dst := .r12) (base := .rdi) (rb := rbP9) (dq := .full) (v := 3#32)
    (bs := [0x44#8, 0x8b#8, 0x27#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP9
  rw [show rbP9.readReg64 .rdi = oncePtr by
      simp [rbP9, rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, rbP1, readReg64_setRFlags,
        readReg64_writeReg64_of_ne, hRdi0],
    BitVec.add_zero, show base + 0x14#64 + BitVec.ofNat 64 3 = base + 0x17#64 by bv_omega] at hP9
  refine step_bind (hcode 0x14 3 _ (by decide) (by decide) (by decide)) hP9 (by sep_perm) ?_
  let rbP10 := rbP9.writeReg64 .r12 ((3#32 : BitVec 32).zeroExtend 64)
  -- 0x17: lea r13, [rbp-0x38]
  have hP10 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x17#64) (disp := (-0x38#64))
    (dst := .r13) (base := .rbp) (rb := rbP10) (bs := [0x4c#8, 0x8d#8, 0x6d#8, 0xc8#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hRbpP10 : rbP10.readReg64 .rbp = rbp0 := by
    simp [rbP10, rbP9, rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  simp only [List.length] at hP10; rw [hRbpP10, show base + 0x17#64 + BitVec.ofNat 64 4 = base + 0x1b#64 by bv_omega] at hP10
  refine step_bind (hcode 0x17 4 _ (by decide) (by decide) (by decide)) hP10 (by sep_perm) ?_
  let rbP11 := rbP10.writeReg64 .r13 (rbp0 + (-0x38#64))
  -- 0x1b: test esi, esi
  have hP11 := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 0x1b#64) (r1 := .rsi) (r2 := .rsi)
    (rb := rbP11) (bs := [0x85#8, 0xf6#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP11
  rw [show base + 0x1b#64 + BitVec.ofNat 64 2 = base + 0x1d#64 by bv_omega] at hP11
  refine step_bind_exists_pure (hcode 0x1b 2 _ (by decide) (by decide) (by decide))
    hP11 (by sep_perm) fun rbP12 hAg12 => ?_
  -- 0x1d: mov [rbp-0x50], rcx
  have hRbpP12 : rbP12.readReg64 .rbp = rbp0 := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAg12).symm
    rw [h, readReg64_setRFlags]
    simp [rbP11, hRbpP10, readReg64_writeReg64_of_ne]
  have hRcxP12 : rbP12.readReg64 .rcx = vtablePtr := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rcx.toNat) = false) hAg12).symm
    rw [h, readReg64_setRFlags]
    simp [rbP11, rbP10, rbP9, rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, rbP1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne, hRcx0]
  have hRdxP12 : rbP12.readReg64 .rdx = dataPtr := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rdx.toNat) = false) hAg12).symm
    rw [h, readReg64_setRFlags]
    simp [rbP11, rbP10, rbP9, rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, rbP1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdx0]
  have hR12P12 : rbP12.readReg64 .r12 = (3#32 : BitVec 32).zeroExtend 64 := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAg12).symm
    rw [h, readReg64_setRFlags]
    simp [rbP11, rbP10, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRbxP12 : rbP12.readReg64 .rbx = oncePtr := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAg12).symm
    rw [h, readReg64_setRFlags]
    simp [rbP11, rbP10, rbP9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRspP12 : rbP12.readReg64 .rsp = rsp0 - 104#64 := by
    have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAg12).symm
    rw [h, readReg64_setRFlags]
    simp [rbP11, rbP10, rbP9, rbP8, readReg64_setRFlags, readReg64_writeReg64_of_ne,
      readReg64_writeReg64_self]
  have hDfP12 : rbP12.rflags.df = false := by
    have h := (agreeExcept_preserves_df hAg12).symm
    simpa [rbP11, rbP10, rbP9, rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, rbP1,
      X86Regs.writeReg64, X86Regs.setRFlags, computeSub, computeLogicFlags, hDf0] using h
  have hP12 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x1d#64)
    (disp := (-0x50#64)) (base := .rbp) (src := .rcx) (rb := rbP12)
    (bs := [0x48#8, 0x89#8, 0x4d#8, 0xb0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP12
  rw [hRbpP12, hRcxP12, show rbp0 + (-0x50#64) = rbp0 - 0x50#64 by bv_omega,
    show base + 0x1d#64 + BitVec.ofNat 64 4 = base + 0x21#64 by bv_omega] at hP12
  refine step_bind (hcode 0x1d 4 _ (by decide) (by decide) (by decide)) hP12 (by sep_perm) ?_
  -- 0x21: mov [rbp-0x48], rdx
  have hP13 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x21#64)
    (disp := (-0x48#64)) (base := .rbp) (src := .rdx) (rb := rbP12)
    (bs := [0x48#8, 0x89#8, 0x55#8, 0xb8#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP13
  rw [hRbpP12, hRdxP12, show rbp0 + (-0x48#64) = rbp0 - 0x48#64 by bv_omega,
    show base + 0x21#64 + BitVec.ofNat 64 4 = base + 0x25#64 by bv_omega] at hP13
  refine step_bind (hcode 0x21 4 _ (by decide) (by decide) (by decide)) hP13 (by sep_perm) ?_
  -- 0x25: je 0x13b
  have hRsi11 : rbP11.readReg64 .rsi = rb0.readReg64 .rsi := by
    simp [rbP11, rbP10, rbP9, rbP8, rbP7, rbP6, rbP5, rbP4, rbP3, rbP2, rbP1,
      readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hZf12 : rbP12.rflags.zf = decide (((rb0.readReg64 .rsi).truncate 32) = 0#32) := by
    have hZ := (agreeExcept_preserves_zf (by decide : ({ af := true } : RFlagsMask).zf = false) hAg12).symm
    rw [hZ, X86Regs.setRFlags, hRsi11]
    simp only [computeLogicFlags, opSizeMask, BitVec.and_self]
    rw [bv32_zext64_and_mask ((rb0.readReg64 .rsi).truncate 32)]
    by_cases h0 : (rb0.readReg64 .rsi).truncate 32 = 0#32
    · rw [h0]; decide
    · have hNe : (((rb0.readReg64 .rsi).truncate 32).zeroExtend 64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply h0; bv_omega
      simp [h0, hNe]
  have hAlign16 : X86.rspAligned16 (rb0.readReg64 .rsp + 8#64) := by
    unfold X86.rspAligned16
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
    have h8 : (rb0.readReg64 .rsp).toNat % 16 = 8 := hAlign0
    omega
  change cap ≤ (rb0.readReg64 .rsp).toNat at hCapLe
  cases ignorePoisoning with
  | true =>
    simp only [↓reduceIte] at hRsi0
    have hZfFalse : rbP12.rflags.zf = false := by simp [hZf12, hRsi0]
    rcases hIgnoreGot rfl with ⟨hSysDef, hErrDef, hSysGot, hErrGot⟩
    exact X86.Reaches.mono_pre (by sep_perm)
      (onceCall_ignoreTrue_reaches oncePtr dataPtr vtablePtr closureAddr P Q closureStackNeed
        rb0 rbP12 retAddr cap hreal hNoExt hAlign16
        (by omega) hCapLe hCap hDf0 hDfP12
        hRspP12 hRbpP12 hRbxP12 hR12P12 hZfFalse hSysDef hErrDef hSysGot hErrGot hVtable hClosure)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRsi0
    have hZfTrue : rbP12.rflags.zf = true := by simp [hZf12, hRsi0]
    exact X86.Reaches.mono_pre (by sep_perm)
      (onceCall_ignoreFalse_reaches oncePtr dataPtr vtablePtr closureAddr P Q closureStackNeed
        rb0 rbP12 retAddr cap hreal hNoExt hAlign16
        (by omega) hCapLe hCap hDf0 hDfP12
        hRspP12 hRbpP12 hRbxP12 hR12P12 hZfTrue (hNoIgnoreTbl rfl) hVtable hClosure)

end VerifiedLibraries.RustStdX86
