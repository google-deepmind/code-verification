/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Generated.CxxAbiX86Atoms
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Static-Local Guards, `__cxa_atexit`, & Abort Wrappers (`VerifiedLibraries.CxxAbiX86.Proofs.GuardsAndAbort`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for the 6 non-allocator runtime functions in
`VerifiedLibraries.CxxAbiX86`: `__cxa_guard_acquire`, `__cxa_guard_release`, `__cxa_guard_abort`,
`__cxa_atexit`, `__cxa_pure_virtual`, and `std::__1::__libcpp_verbose_abort`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbiX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Canonical `FnSpec` Contracts -/

/-- Contract for `__cxa_guard_acquire(uint64_t *guard)`: reads `*guard`'s low byte `flag` without
    mutation and returns `1` if `flag == 0`, else `0`. -/
@[expose] def cxaGuardAcquireSpec (guardPtr : BitVec 64) (dq : Dfrac) (flag : BitVec 8) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 a0 :: _ => ⌜a0 = guardPtr⌝ ∗ X86.ptsTo guardPtr dq [flag]
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (if flag = 0#8 then 1#64 else 0#64)]⌝ ∗ X86.ptsTo guardPtr dq [flag] }

/-- Contract for `__cxa_guard_release(uint64_t *guard)`: sets the low byte of `*guard` to `1`. -/
@[expose] def cxaGuardReleaseSpec (guardPtr : BitVec 64) (oldFlag : BitVec 8) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 a0 :: _ => ⌜a0 = guardPtr⌝ ∗ X86.ptsTo guardPtr .full [oldFlag]
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsTo guardPtr .full [1#8] }

/-- Contract for `__cxa_guard_abort(uint64_t *guard)`: pure no-op under `-fno-exceptions`. -/
@[expose] def cxaGuardAbortSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec := { cc := ccSysv6, pre := fun _ => X86.emp, post := fun _ _ => X86.emp }

/-- Contract for `__cxa_atexit(func, arg, dso_handle)`: freestanding no-op returning `0`. -/
@[expose] def cxaAtexitSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec := { cc := ccSysv6, pre := fun _ => X86.emp, post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- Contract for non-returning abort wrappers (`__cxa_pure_virtual`, `__libcpp_verbose_abort`). -/
@[expose] def cxxAbortCallSpec (abortPre : X86.SepProp) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec := { cc := ccSysv6, pre := fun _ => abortPre, post := fun _ _ => ⌜False⌝ }

/-! ## 2. Leaf Proofs (`__cxa_guard_*` & `__cxa_atexit`) -/

/-- `__cxa_guard_abort`: `ret`. -/
theorem cxa_guard_abort_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr cxa_guard_abortAtom.id)
      (CodeAtomLoaded cxa_guard_abortAtom pl) cxaGuardAbortSpec := by
  intro rb retAddr cap _ _ _
  dsimp only [cxaGuardAbortSpec]
  have hext : cfg.prog.externAt? (pl.atomAddr cxa_guard_abortAtom.id) = none := by rw [hprog]; rfl
  have hc : CodeAtomLoaded cxa_guard_abortAtom pl ⊢ X86.codeAt (pl.atomAddr cxa_guard_abortAtom.id) [0xc3#8] :=
    codeAtomLoaded_bytes_noReloc rfl
  refine finish_ret_step (C := CodeAtomLoaded cxa_guard_abortAtom pl) (PostRes := X86.emp)
    hext hc rfl (sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl)
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((CodeAtomLoaded cxa_guard_abortAtom pl ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (tlsRes none ∗ x86V4Arch.ditInv .erased))) (X86.sepConj_elim_left _ _)) X86.Entails.rfl

/-- `__cxa_atexit`: `xor %eax, %eax; ret`. -/
theorem cxa_atexit_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr cxa_atexitAtom.id)
      (CodeAtomLoaded cxa_atexitAtom pl) cxaAtexitSpec := by
  intro rb retAddr cap _ _ _
  dsimp only [cxaAtexitSpec]
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr cxa_atexitAtom.id
  have hcodeAll : CodeAtomLoaded cxa_atexitAtom pl ⊢ X86.codeAt base cxa_atexitAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base cxa_atexitAtom.bytes ⊢ X86.codeAt base [0x31#8, 0xc0#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := cxa_atexitAtom.bytes)
      (off := 0) (len := 2) (by decide) (by decide) (by decide)
  have hc2 : X86.codeAt base cxa_atexitAtom.bytes ⊢ X86.codeAt (base + 2#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := cxa_atexitAtom.bytes)
      (off := 2) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  refine step_bind hc0 (step_xor_eax_eax (cfg := cfg) (pc := base) (rb := rb) (hext _)) (by sep_perm) ?_
  rw [X86.sepConj_comm (X86.codeAt base cxa_atexitAtom.bytes), X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_; rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag => ?_
  obtain ⟨hregs1, _, _, hdf1, _, _⟩ := agreeExcept_af_preserves hag
  refine finish_ret_step (C := X86.codeAt base cxa_atexitAtom.bytes) (PostRes := X86.emp)
    (hext _) hc2 (by simp [X86Regs.readReg64, hregs1, X86Regs.writeReg64, RegFile.get, RegFile.set])
    (by refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [X86Regs.readReg64, X86Regs.writeReg64, hregs1, hdf1, RegFile.get, RegFile.set, computeLogicFlags])
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base cxa_atexitAtom.bytes ∗ X86.regsOwn rb1 ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (X86.codeAt base cxa_atexitAtom.bytes ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)))
      (X86.sepConj_elim_left _ _))
    (X86.pure_intro (by
      simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, X86Regs.readReg64,
        X86Regs.writeReg64, hregs1, RegFile.get, RegFile.set]))

/-- `__cxa_guard_release`: `movb $1, (%rdi); ret`. -/
theorem cxa_guard_release_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (guardPtr : BitVec 64) (oldFlag : BitVec 8) :
    FnSpecAt cfg (pl.atomAddr cxa_guard_releaseAtom.id)
      (CodeAtomLoaded cxa_guard_releaseAtom pl) (cxaGuardReleaseSpec guardPtr oldFlag) := by
  intro rb retAddr cap _ _ _
  dsimp only [cxaGuardReleaseSpec]; rw [show readCallConvArgs sysv6Cc rb = _ from readCallConvArgs_sysv6 rb]; dsimp only
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr cxa_guard_releaseAtom.id
  have hcodeAll : CodeAtomLoaded cxa_guard_releaseAtom pl ⊢ X86.codeAt base cxa_guard_releaseAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base cxa_guard_releaseAtom.bytes ⊢ X86.codeAt base [0xc6#8, 0x07#8, 0x01#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := cxa_guard_releaseAtom.bytes)
      (off := 0) (len := 3) (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base cxa_guard_releaseAtom.bytes ⊢ X86.codeAt (base + 3#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := cxa_guard_releaseAtom.bytes)
      (off := 3) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hcodeAll)
    (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = guardPtr⌝ ∗ _))) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  have hst := step_mov_mem8_rdi_imm1 (cfg := cfg) (pc := base) (rb := rb) (bOld := oldFlag) (hext _)
  rw [hrdi] at hst
  refine step_bind hc0 hst (by sep_perm) ?_
  refine finish_ret_step (C := X86.codeAt base cxa_guard_releaseAtom.bytes)
    (PostRes := X86.ptsTo guardPtr .full [1#8]) (hext _) hc3 rfl
    (sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl)
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base cxa_guard_releaseAtom.bytes ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo guardPtr .full [1#8]) ∗
        (X86.codeAt base cxa_guard_releaseAtom.bytes ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)))
      (X86.sepConj_elim_left _ _)) X86.Entails.rfl

/-- `__cxa_guard_acquire`: `xor %eax, %eax; cmpb $0, (%rdi); sete %al; ret`. -/
theorem cxa_guard_acquire_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (guardPtr : BitVec 64) (dq : Dfrac) (flag : BitVec 8) :
    FnSpecAt cfg (pl.atomAddr cxa_guard_acquireAtom.id)
      (CodeAtomLoaded cxa_guard_acquireAtom pl) (cxaGuardAcquireSpec guardPtr dq flag) := by
  intro rb retAddr cap _ _ _
  dsimp only [cxaGuardAcquireSpec]; rw [show readCallConvArgs sysv6Cc rb = _ from readCallConvArgs_sysv6 rb]; dsimp only
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr cxa_guard_acquireAtom.id
  have hcodeAll : CodeAtomLoaded cxa_guard_acquireAtom pl ⊢ X86.codeAt base cxa_guard_acquireAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base cxa_guard_acquireAtom.bytes ⊢ X86.codeAt base [0x31#8, 0xc0#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := cxa_guard_acquireAtom.bytes)
      (off := 0) (len := 2) (by decide) (by decide) (by decide)
  have hc2 : X86.codeAt base cxa_guard_acquireAtom.bytes ⊢ X86.codeAt (base + 2#64) [0x80#8, 0x3f#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := cxa_guard_acquireAtom.bytes) (off := 2) (len := 3) (by decide) (by decide) (by decide)
  have hc5 : X86.codeAt base cxa_guard_acquireAtom.bytes ⊢ X86.codeAt (base + 5#64) [0x0f#8, 0x94#8, 0xc0#8] :=
    codeAt_subslice_eq (base := base) (bs := cxa_guard_acquireAtom.bytes) (off := 5) (len := 3) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base cxa_guard_acquireAtom.bytes ⊢ X86.codeAt (base + 8#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := cxa_guard_acquireAtom.bytes) (off := 8) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hcodeAll)
    (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = guardPtr⌝ ∗ _))) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine step_bind hc0 (step_xor_eax_eax (cfg := cfg) (pc := base) (rb := rb) (hext _)) (by sep_perm) ?_
  rw [X86.sepConj_comm (X86.codeAt base cxa_guard_acquireAtom.bytes), X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb1 => ?_; rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag => ?_
  obtain ⟨hregs1, _, _, hdf1, _, _⟩ := agreeExcept_af_preserves hag
  have hrdi1 : rb1.readReg64 .rdi = guardPtr := by
    rw [← hrdi]; simp [X86Regs.readReg64, hregs1, X86Regs.writeReg64, RegFile.get, RegFile.set]
  let rb2 : X86Regs := { rb1 with rflags := (computeSub .B8 (flag.zeroExtend 64) 0#64 false rb1.rflags.df).2 }
  have hcmp : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x80#8, 0x3f#8, 0x00#8] ∗ X86.regsOwn rb1 ∗ X86.ptsTo guardPtr dq [flag])
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsTo guardPtr dq [flag]) := by
    have h := step_cmp_mem8_rdi_imm0 (cfg := cfg) (pc := base + 2#64) (rb := rb1) (q := dq) (b := flag) (hext _)
    rw [hrdi1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc2 hcmp (by sep_perm) ?_
  let rb3 := rb2.writeReg8 .al (if rb2.rflags.zf then 1#8 else 0#8)
  have hset : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x0f#8, 0x94#8, 0xc0#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb3) := by
    simpa [rb3, bv64_add_ofNat] using step_sete_al (cfg := cfg) (pc := base + 5#64) (rb := rb2) (hext _)
  refine step_bind hc5 hset (by sep_perm) ?_
  have hzf : rb2.rflags.zf = decide (flag = 0#8) := by
    have h1 := (by decide : ∀ b : BitVec 8, (b.zeroExtend 64 &&& 255#64) = b.zeroExtend 64) flag
    have h2 := (by decide : ∀ b : BitVec 8, (b.zeroExtend 64 == 0#64) = decide (b = 0#8)) flag
    simpa [rb2, computeSub, opSizeMask, h1] using h2
  have hrets : readCallConvRets sysv6Cc (rb3.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) =
      [.int .w64 (if flag = 0#8 then 1#64 else 0#64)] := by
    have hrax2 : rb2.regs.rax = 0#64 := by simp [rb2, hregs1, X86Regs.writeReg64, RegFile.set]
    have hrax4 : (rb3.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rax =
        if flag = 0#8 then 1#64 else 0#64 := by
      simp only [rb3, hzf, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg8,
        Reg8.toReg64, Reg8.isHigh, RegFile.get, RegFile.set, hrax2]
      by_cases hf : flag = 0#8 <;> simp [hf]
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, hrax4]
  refine finish_ret_step (C := X86.codeAt base cxa_guard_acquireAtom.bytes)
    (PostRes := X86.ptsTo guardPtr dq [flag]) (hext _) hc8
    (by simp [rb3, rb2, X86Regs.readReg64, X86Regs.writeReg8, X86Regs.writeReg64, hregs1, Reg8.toReg64, RegFile.get, RegFile.set])
    (by refine sysvPreserved_of_same_calleeSaved rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [rb3, rb2, X86Regs.readReg64, X86Regs.writeReg8, X86Regs.writeReg64, hregs1, hdf1,
            Reg8.toReg64, RegFile.get, RegFile.set, computeSub, computeLogicFlags])
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base cxa_guard_acquireAtom.bytes ∗ X86.regsOwn rb3 ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo guardPtr dq [flag]) ∗
        (X86.codeAt base cxa_guard_acquireAtom.bytes ∗ X86.codeAt base cxa_guard_acquireAtom.bytes ∗
          X86.codeAt base cxa_guard_acquireAtom.bytes ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)))
      (X86.sepConj_elim_left _ _))
    (X86.pure_sepConj_intro_left hrets X86.Entails.rfl)

/-! ## 3. Non-Returning Abort Wrappers (`__cxa_pure_virtual`, `__libcpp_verbose_abort`) -/

/-- Generic proof for 6-byte `push %rax; call abort` non-returning wrappers. -/
theorem abort_wrapper_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0x50#8, 0xe8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hrel : atom.relocs = [{ offset := 2, kind := .plt32, target := .sym "abort" false, addend := -4 }])
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "abort") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [cxxAbortCallSpec] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id; let rsp := rb.readReg64 .rsp
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x50#8] := by
    simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq (off := 0) (len := 1) hreal
      (by rw [hrel]; simp [sliceHasNoReloc, relocSpanStart, relocSpanEnd, relocWidth, X86.Obj.RelocKind.isGotPcRel])
      (by rw [hbytes]; decide) (by rw [hbytes]; decide)
  obtain ⟨b0, b1, b2, b3, hc1, htgt⟩ := extract_plt32_5 (op := 0xe8#8) (off := 1) (sym := "abort") hreal
    (by rw [hrel]; simp [sliceHasNoReloc, relocSpanStart, relocSpanEnd, relocWidth, X86.Obj.RelocKind.isGotPcRel])
    (by rw [hbytes]; decide) (by rw [hbytes]; decide) (by rw [hrel]; simp)
    (by intro r1 hr1; rw [hrel] at hr1; simp at hr1; subst hr1; simp)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  refine split_stackBytes_pre (by omega) h264 ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind hc0 (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x50#8]) (src := .rax)
    (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hsp1 : rb1.readReg64 .rsp = rsp - 8#64 := rfl
  have hAlign1 : X86.rspAligned16 (rb1.readReg64 .rsp) := by
    rw [hsp1]; exact X86.rspAlignedEntry_sub_frame hsp (frame := 8) (by decide) (by omega)
  have hrsp1Ge : 8 ≤ (rb1.readReg64 .rsp).toNat := by
    rw [hsp1]; have := rsp.isLt; rw [BitVec.toNat_sub]; simp; omega
  have hcall := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 1#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (ctx := ctx) (fnSpec := abortSpec) (rb := rb1) (cap := cap - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    (by rw [hcc]; exact rsp_not_in_sysv6Cc_argLocs) hAlign1 hrsp1Ge hdf (by omega)
    (by rw [show BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt]; exact habort)
  rw [hlm, htls, hsp1] at hcall
  refine X86.Reaches.conseq ?_ (fun _ => ?_)
    (X86.Reaches.frame (X86.retSlot rsp retAddr ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax)) hcall)
  · refine X86.Entails.trans (X86.sepConj_mono_left _ hc1) ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((abortPre ∗ (X86.codeAt (base + 1#64) [0xe8#8, b0, b1, b2, b3] ∗ ctx ∗ tlsRes none ∗
          x86V4Arch.ditInv .erased ∗ X86.regsOwn rb1 ∗ X86.stackBytes (rsp - 8#64) (cap - 8) ∗
          (X86.retSlot rsp retAddr ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax)))) ∗
          X86.codeAt base slice)) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (hpre (readCallConvArgs abortSpec.cc rb1))) (by sep_perm))
  · rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun _ => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (abortSpec.spec.post (readCallConvArgs abortSpec.cc rb1) (readCallConvRets abortSpec.cc rb') ∗ _)) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ (hpost _ _)) (X86.pure_sepConj_elim_left False.elim)

/-- `__cxa_pure_virtual`: `push %rax; call abort`. -/
theorem cxa_pure_virtual_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded cxa_pure_virtualAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "abort") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr cxa_pure_virtualAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  abort_wrapper_fnSpecAt hprog rfl rfl hcode hcc hlm htls habort hpre hpost

/-- `std::__1::__libcpp_verbose_abort`: `push %rax; call abort`. -/
theorem libcpp_verbose_abort_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "abort") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    FnSpecAt cfg (pl.atomAddr std_1_libcpp_verbose_abortAtom.id) ctx
      (cxxAbortCallSpec abortPre (abortSpec.stackNeed + 16)) :=
  abort_wrapper_fnSpecAt hprog rfl rfl hcode hcc hlm htls habort hpre hpost

end VerifiedLibraries.CxxAbiX86

end
