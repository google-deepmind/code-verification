/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.Vtable
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.ElemRep
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` Control-Block & Alignment Runtime Proofs (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.SharedCount`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for 9 `memory.cpp` control-block atoms on x86-64
(the remaining `release_shared` atoms live in `Runtime.SharedRelease`, and `std::align` lives in
`Runtime.Align`):
1. `~__shared_count()` D2/D1 & `~__shared_weak_count()` D2/D1 (`std_1_shared_count_shared_countAtom`)
2. Unreachable deleting destructors D0 (`memory_std_1_shared_count_shared_countAtom`,
   `std_1_shared_weak_count_shared_weak_countAtom`, `ud2`)
3. `__shared_count::__add_shared()`, `__shared_weak_count::__add_shared()`, `__add_weak()`
4. `__shared_weak_count::__get_deleter()`
5. `__shared_weak_count::lock()` (expired `shared = -1` → `0` and live `shared ≠ -1` → `ctrl`)
6. `__shared_weak_count::__release_weak()` (vtable slot 4 tail-call `__on_zero_shared_weak`)
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

private theorem finish_ret_drop_p {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
    {C Pre PostRes Drop : X86.SepProp} {postFun : X86Regs → X86.SepProp} {rb rbPre : X86Regs}
    [X86.SepPersistent C]
    (hext : cfg.prog.externAt? pc = none) (hcRet : C ⊢ X86.codeAt pc [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpre : Pre ⊢ ((C ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) ∗ Drop))
    (hpost : PostRes ⊢ postFun (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))) :
    X86.Reaches cfg pc Pre
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ postFun rb') :=
  finish_ret_step hext hcRet hrsp hpres (X86.Entails.trans hpre (X86.sepConj_elim_left _ _)) hpost

private theorem sysvPreserved_ret {rb rbPre : X86Regs}
    (hdf : rbPre.rflags.df = rb.rflags.df)
    (hrbx : rbPre.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbPre.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbPre.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbPre.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbPre.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbPre.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) :=
  sysvPreserved_of_same_calleeSaved (readReg64_writeReg64_eq _ _ _) hdf
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbx)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbp)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr12)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr13)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr14)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr15)

private theorem readRets_writeRsp {rbPre : X86Regs} {newRsp v : BitVec 64}
    (hrax : rbPre.readReg64 .rax = v) :
    readCallConvRets sysv6Cc (rbPre.writeReg64 .rsp newRsp) = [.int .w64 v] := by
  change [Val.int .w64 ((rbPre.writeReg64 .rsp newRsp).readReg64 .rax)] = [Val.int .w64 v]
  rw [readReg64_writeReg64_ne _ (by decide), hrax]

/-! ## 1. Destructors (`D2`/`D1` `retq`, `D0` `ud2`) -/

@[expose] def sharedCountDtorSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec := { cc := ccSysv6, pre := fun _ => X86.emp, post := fun _ _ => X86.emp }

theorem shared_count_dtor_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_count_shared_countAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_count_shared_countAtom.id) ctx sharedCountDtorSpec := by
  intro rb retAddr cap _ _ _
  have hext : cfg.prog.externAt? (pl.atomAddr std_1_shared_count_shared_countAtom.id) = none := by
    rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt (pl.atomAddr std_1_shared_count_shared_countAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr std_1_shared_count_shared_countAtom.id + 0#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 1) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  dsimp only [sharedCountDtorSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  refine finish_ret_step hext hc0 rfl ?_ (by sep_perm) X86.Entails.rfl
  exact sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl

@[expose] def sharedCountUnreachableD0Spec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec := { cc := ccSysv6, pre := fun _ => X86.emp, post := fun _ _ => ⌜False⌝ }

private theorem ud2_d0_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hfault : cfg.onFault "#UD: undefined instruction (ud2)")
    (hbytes : atom.bytes = [0x0f#8, 0x0b#8]) (hrel : atom.relocs = [])
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx sharedCountUnreachableD0Spec := by
  intro rb retAddr cap _ _ _
  have hext : cfg.prog.externAt? (pl.atomAddr atom.id) = none := by rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + 0#64) [0x0f#8, 0x0b#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 2) hreal (by rw [hrel]; decide)
      (by rw [hbytes]; decide) (by rw [hbytes]; decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt (pl.atomAddr atom.id) [0x0f#8, 0x0b#8] ∗ X86.regsOwn rb)
    (X86.Entails.trans (X86.sepConj_mono_left _ hc0)
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr atom.id) [0x0f#8, 0x0b#8] ∗ X86.regsOwn rb) ∗ _))
        (X86.sepConj_elim_left _ _))) ?_
  exact X86.Reaches.mono_post (fun _ => X86.pure_elim False.elim)
    (step_ud2_fault (rb := rb) (post := fun _ => ⌜False⌝) hext hfault)

theorem shared_count_d0_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (hprog : cfg.prog = X86.Program.pureMem)
    (hfault : cfg.onFault "#UD: undefined instruction (ud2)")
    (hcode : ctx ⊢ CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl) :
    FnSpecAt cfg (pl.atomAddr memory_std_1_shared_count_shared_countAtom.id) ctx
      sharedCountUnreachableD0Spec :=
  ud2_d0_fnSpecAt hprog hfault rfl rfl hcode

theorem shared_weak_count_d0_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (hprog : cfg.prog = X86.Program.pureMem)
    (hfault : cfg.onFault "#UD: undefined instruction (ud2)")
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id) ctx
      sharedCountUnreachableD0Spec :=
  ud2_d0_fnSpecAt hprog hfault rfl rfl hcode

/-! ## 2. Refcount Increments & `__get_deleter` -/

@[expose] def refCountIncSpec (ctrlPtr disp count : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args => ⌜args.head? = some (.int .w64 ctrlPtr)⌝ ∗ X86.ptsToU64 (ctrlPtr + disp) .full count
      post := fun _ _ => X86.ptsToU64 (ctrlPtr + disp) .full (count + 1#64) }

private theorem refCount_inc_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} (ctrlPtr disp count : BitVec 64) (dispByte : BitVec 8)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0xf0#8, 0x48#8, 0x83#8, 0x47#8, dispByte, 0x01#8, 0xc3#8])
    (hrel : atom.relocs = [])
    (hdec : X86.decode [0xf0#8, 0x48#8, 0x83#8, 0x47#8, dispByte, 0x01#8] =
      some (.lockAlu .add .Q64 { base := some .rdi, disp := disp } (.imm 1#64), 6))
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (refCountIncSpec ctrlPtr disp count) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [refCountIncSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 ctrlPtr)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = ctrlPtr := by injection harg with h; injection h
  have hc0 : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + 0#64) [0xf0#8, 0x48#8, 0x83#8, 0x47#8, dispByte, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 6) hreal (by rw [hrel]; decide)
      (by rw [hbytes]; simp) (by rw [hbytes]; simp)
  have hc6 : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + 6#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 6) (len := 1) hreal (by rw [hrel]; decide)
      (by rw [hbytes]; simp) (by rw [hbytes]; simp)
  rw [BitVec.add_zero] at hc0
  have hs0 := step_lock_add_mem64_imm (cfg := cfg) (pc := pl.atomAddr atom.id) (disp := disp)
    (v := count) (imm := 1#64) (bs := [0xf0#8, 0x48#8, 0x83#8, 0x47#8, dispByte, 0x01#8])
    (base := .rdi) (rb := rb) (hext _) (by simp) (by simp) hdec
  dsimp only at hs0
  rw [hrdi, add64_compute_val] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  refine finish_ret_drop_p
    (rbPre := { rb with rflags := (computeAdd .Q64 count 1#64 false rb.rflags.df).2 })
    (PostRes := X86.ptsToU64 (ctrlPtr + disp) .full (count + 1#64))
    (hext _) hc6 rfl ?_ (by sep_perm) X86.Entails.rfl
  exact sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl

theorem shared_count_add_shared_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (ctrlPtr count : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_count_add_sharedAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_count_add_sharedAtom.id) ctx
      (refCountIncSpec ctrlPtr 8#64 count) :=
  refCount_inc_fnSpecAt ctrlPtr 8#64 count 0x08#8 hprog rfl rfl (by decide) hcode

theorem shared_weak_count_add_shared_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (ctrlPtr count : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id) ctx
      (refCountIncSpec ctrlPtr 8#64 count) :=
  refCount_inc_fnSpecAt ctrlPtr 8#64 count 0x08#8 hprog rfl rfl (by decide) hcode

theorem shared_weak_count_add_weak_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (ctrlPtr count : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id) ctx
      (refCountIncSpec ctrlPtr 16#64 count) :=
  refCount_inc_fnSpecAt ctrlPtr 16#64 count 0x10#8 hprog rfl rfl (by decide) hcode

@[expose] def sharedWeakCountGetDeleterSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

theorem shared_weak_count_get_deleter_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id) ctx
      sharedWeakCountGetDeleterSpec := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  dsimp only [sharedWeakCountGetDeleterSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  let base := pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 2) (len := 1) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine step_seq_af hc0 (step_xor_eax_eax (cfg := cfg) (pc := base) (rb := rb) (hext _))
    (by sep_perm) fun rb1 hag => ?_
  obtain ⟨hregs, _, _, hdf1, _, _, _, _⟩ := agreeExcept_af_all hag
  have hreg1 : ∀ r, rb1.readReg64 r = (rb.writeReg64 .rax 0#64).readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs
  have hrax1 : rb1.readReg64 .rax = 0#64 := hreg1 .rax
  refine finish_ret_drop_p (rbPre := rb1) (PostRes := X86.emp) (hext _) hc2 (hreg1 .rsp) ?_
    (by sep_perm) ?_
  · exact sysvPreserved_ret hdf1
      (hreg1 .rbx) (hreg1 .rbp) (hreg1 .r12) (hreg1 .r13) (hreg1 .r14) (hreg1 .r15)
  · exact X86.pure_intro (readRets_writeRsp hrax1)

/-! ## 3. `__shared_weak_count::lock` -/

@[expose] def sharedWeakCountLockSpec (ctrlPtr sharedOwners : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 ctrlPtr)⌝ ∗ X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners
      post := fun _ rets =>
        if sharedOwners = 0xffffffffffffffff#64 then
          ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64
        else
          ⌜rets = [.int .w64 ctrlPtr]⌝ ∗ X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners + 1#64) }

theorem shared_weak_count_lock_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (ctrlPtr sharedOwners : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_lockAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_lockAtom.id) ctx
      (sharedWeakCountLockSpec ctrlPtr sharedOwners) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_shared_weak_count_lockAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [sharedWeakCountLockSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 ctrlPtr)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = ctrlPtr := by injection harg with h; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x8b#8, 0x47#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64)
      [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq (off := 4) (len := 10) hreal (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x66#8, 0x90#8] :=
    codeAt_atom_noReloc_eq (off := 14) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x83#8, 0xf8#8, 0xff#8] :=
    codeAt_atom_noReloc_eq (off := 16) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x74#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 20) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners))
    (by sep_perm) ?_
  -- 0x00: mov rax, [rdi + 8]
  have hs0 := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 8#64) (v := sharedOwners)
    (bs := [0x48#8, 0x8b#8, 0x47#8, 0x08#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax sharedOwners
  -- 0x04: nopw (10B), 0x0e: nop (2B)
  refine step_seq hc4 (step_nop (cfg := cfg) (pc := base + 4#64)
    (bs := [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (rb := rb1) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine step_seq hc14 (step_nop (cfg := cfg) (pc := base + 14#64)
    (bs := [0x66#8, 0x90#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x10: cmp rax, -1
  have hs16 := step_cmp_reg64_imm (cfg := cfg) (pc := base + 16#64) (imm := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  dsimp only at hs16
  rw [show rb1.readReg64 .rax = sharedOwners from rfl] at hs16
  refine step_seq hc16 hs16 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := { rb1 with rflags := (computeSub .Q64 sharedOwners 0xffffffffffffffff#64 false rb1.rflags.df).2 }
  -- 0x14: je +0x10 (to 0x26)
  have hs20 := step_jcc_rel (cfg := cfg) (pc := base + 20#64) (disp := 16#64)
    (bs := [0x74#8, 0x10#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [show evalCond .e rb2.rflags = decide (sharedOwners = 0xffffffffffffffff#64) from
    evalCond_e_sub64 sharedOwners 0xffffffffffffffff#64 rb1.rflags.df] at hs20
  refine step_seq hc20 hs20 (by sep_perm) ?_
  by_cases hexp : sharedOwners = 0xffffffffffffffff#64
  · -- Expired: 0x26 `xor edi, edi; mov rax, rdi; ret`
    subst hexp
    simp only [decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x31#8, 0xff#8] :=
      codeAt_atom_noReloc_eq (off := 38) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc40 : X86.codeAt base slice ⊢ X86.codeAt (base + 40#64) [0x48#8, 0x89#8, 0xf8#8] :=
      codeAt_atom_noReloc_eq (off := 40) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 43) (len := 1) hreal (by decide) (by decide) (by decide)
    refine step_seq_af hc38 (step_xor_reg32_self (cfg := cfg) (pc := base + 38#64)
      (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
      (by sep_perm) fun rb3 hag => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs3, _, _, hdf3, _, _, _, _⟩ := agreeExcept_af_all hag
    have hreg3 : ∀ r, rb3.readReg64 r = (rb2.writeReg64 .rdi 0#64).readReg64 r :=
      fun r => congrArg (fun f => f.get r) hregs3
    have hs40 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 40#64)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [hreg3 .rdi] at hs40
    refine step_seq hc40 hs40 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine finish_ret_drop_p (rbPre := rb3.writeReg64 .rax 0#64)
      (PostRes := X86.ptsToU64 (ctrlPtr + 8#64) .full 0xffffffffffffffff#64)
      (hext _) hc43 (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .rsp) ?_ (by sep_perm) ?_
    · exact sysvPreserved_ret (by
          rw [rflags_writeReg64, hdf3]; dsimp only [rb2, rb1]
          rw [computeLogicFlags_df, computeSub_df]; rfl)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .rbx)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .rbp)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .r12)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .r13)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .r14)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg3 .r15)
    · exact X86.pure_sepConj_intro_left (readRets_writeRsp (readReg64_writeReg64_eq _ _ _)) X86.Entails.rfl
  · -- Live: 0x16 `lea rcx, [rax+1]; lock cmpxchg [rdi+8], rcx; jne 0x10; mov rax, rdi; ret`
    simp only [hexp, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0x48#8, 0x8d#8, 0x48#8, 0x01#8] :=
      codeAt_atom_noReloc_eq (off := 22) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x4f#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 26) (len := 6) hreal (by decide) (by decide) (by decide)
    have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0x75#8, 0xee#8] :=
      codeAt_atom_noReloc_eq (off := 32) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x48#8, 0x89#8, 0xf8#8] :=
      codeAt_atom_noReloc_eq (off := 34) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 37#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 37) (len := 1) hreal (by decide) (by decide) (by decide)
    -- 0x16: lea rcx, [rax + 1]
    have hs22 := step_lea_baseDisp (cfg := cfg) (pc := base + 22#64) (disp := 1#64)
      (bs := [0x48#8, 0x8d#8, 0x48#8, 0x01#8]) (dst := .rcx) (base := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rax = sharedOwners from rfl] at hs22
    refine step_seq hc22 hs22 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rcx (sharedOwners + 1#64)
    -- 0x1a: lock cmpxchg [rdi + 8], rcx
    have hs26 := step_lock_cmpxchg_mem64_reg64_eq (cfg := cfg) (pc := base + 26#64) (disp := 8#64)
      (v := sharedOwners) (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x4f#8, 0x08#8])
      (base := .rdi) (src := .rcx) (rb := rb3) (hext _) (by decide) (by decide) (by decide) rfl
    dsimp only at hs26
    rw [show rb3.readReg64 .rdi = ctrlPtr from hrdi,
        show rb3.readReg64 .rcx = sharedOwners + 1#64 from rfl] at hs26
    refine step_seq hc26 hs26 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb4 := { rb3 with rflags := (computeSub .Q64 sharedOwners sharedOwners false rb3.rflags.df).2 }
    -- 0x20: jne -18 (not taken since ZF = 1!)
    have hs32 := step_jcc_rel (cfg := cfg) (pc := base + 32#64) (disp := 0xffffffffffffffee#64)
      (bs := [0x75#8, 0xee#8]) (cc := .ne) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .ne rb4.rflags = false from by
      rw [evalCond_ne_sub64 sharedOwners sharedOwners rb3.rflags.df]; simp] at hs32
    refine step_seq hc32 hs32 (by sep_perm) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    -- 0x22: mov rax, rdi; ret
    have hs34 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 34#64)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb4.readReg64 .rdi = ctrlPtr from hrdi] at hs34
    refine step_seq hc34 hs34 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine finish_ret_drop_p (rbPre := rb4.writeReg64 .rax ctrlPtr)
      (PostRes := X86.ptsToU64 (ctrlPtr + 8#64) .full (sharedOwners + 1#64))
      (hext _) hc37 rfl ?_ (by sep_perm) ?_
    · exact sysvPreserved_ret rfl rfl rfl rfl rfl rfl rfl
    · exact X86.pure_sepConj_intro_left (readRets_writeRsp (readReg64_writeReg64_eq _ _ _)) X86.Entails.rfl

/-! ## 4. `__shared_weak_count::__release_weak` -/

/-- Spec for a zero-return virtual callback `void f(void* this)` invoked via vtable slot. -/
@[expose] def virtualVoidCallbackSpec (thisPtr : BitVec 64) (preRes postRes : X86.SepProp)
    (cbStack : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := cbStack
  spec :=
    { cc := ccSysv6
      pre := fun args => ⌜args.head? = some (.int .w64 thisPtr)⌝ ∗ preRes
      post := fun _ _ => postRes }

@[expose] def sharedWeakCountReleaseWeakSpec (ctrlPtr vptr weakOwners : BitVec 64)
    (cbExtra cbPost : X86.SepProp) (cbStack : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := if weakOwners = 0#64 then cbStack else 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 ctrlPtr)⌝ ∗
        X86.ptsToU64 ctrlPtr .full vptr ∗
        X86.ptsToU64 (ctrlPtr + 16#64) .full weakOwners ∗ cbExtra
      post := fun _ _ =>
        if weakOwners = 0#64 then cbPost
        else
          X86.ptsToU64 ctrlPtr .full vptr ∗
          X86.ptsToU64 (ctrlPtr + 16#64) .full (weakOwners - 1#64) ∗ cbExtra }

theorem shared_weak_count_release_weak_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (ctrlPtr vptr fnPtr weakOwners : BitVec 64) (qvt : Dfrac)
    (cbExtra cbPost : X86.SepProp) (cbStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl)
    (hvt : ctx ⊢ X86.ptsToU64 (vptr + 32#64) qvt fnPtr)
    (hcb : weakOwners = 0#64 →
      FnSpecAt cfg fnPtr ctx
        (virtualVoidCallbackSpec ctrlPtr
          (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full 0#64 ∗ cbExtra)
          cbPost cbStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_shared_weak_count_release_weakAtom.id) ctx
      (sharedWeakCountReleaseWeakSpec ctrlPtr vptr weakOwners cbExtra cbPost cbStack) := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_shared_weak_count_release_weakAtom.id
  have hdup : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ ctx :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hdup) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [sharedWeakCountReleaseWeakSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 ctrlPtr)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = ctrlPtr := by injection harg with h; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x8b#8, 0x47#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x85#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq (off := 4) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x74#8, 0x13#8] :=
    codeAt_atom_noReloc_eq (off := 7) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsToU64 ctrlPtr .full vptr ∗
      X86.ptsToU64 (ctrlPtr + 16#64) .full weakOwners ∗ cbExtra))
    (by sep_perm) ?_
  -- 0x0: mov rax, [rdi + 16]
  have hs0 := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 16#64) (v := weakOwners)
    (bs := [0x48#8, 0x8b#8, 0x47#8, 0x10#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax weakOwners
  -- 0x4: test rax, rax
  refine step_seq_af hc4 (step_test_reg64_self (cfg := cfg) (pc := base + 4#64) (r := .rax)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs2
  have hzf2' : evalCond .e rb2.rflags = decide (weakOwners = 0#64) := by
    change rb2.rflags.zf = decide (weakOwners = 0#64)
    rw [hzf2]; exact evalCond_e_logic64 weakOwners rb1.rflags.df
  -- 0x7: je +19 (to 0x1c)
  have hs7 := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 19#64)
    (bs := [0x74#8, 0x13#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [hzf2'] at hs7
  refine step_seq hc7 hs7 (by sep_perm) ?_
  by_cases hzero : weakOwners = 0#64
  · -- Zero path: 0x1c `mov rax, [rdi]; jmp [rax + 32]` (tail-call `__on_zero_shared_weak`)
    subst hzero
    simp only [decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0x8b#8, 0x07#8] :=
      codeAt_atom_noReloc_eq (off := 28) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 31#64) [0xff#8, 0x60#8, 0x20#8] :=
      codeAt_atom_noReloc_eq (off := 31) (len := 3) hreal (by decide) (by decide) (by decide)
    have hrdi2 : rb2.readReg64 .rdi = ctrlPtr := by rw [hreg2 .rdi]; exact hrdi
    have hs28 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 28#64) (disp := 0#64) (v := vptr)
      (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb2) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdi2, BitVec.add_zero] at hs28
    refine step_seq hc28 hs28 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax vptr
    have hdupVt : ctx ⊢ X86.ptsToU64 (vptr + 32#64) qvt fnPtr ∗ ctx :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hvt)
    have hs31 := step_jmpInd_mem64 (cfg := cfg) (pc := base + 31#64) (disp := 32#64) (tgt := fnPtr)
      (bs := [0xff#8, 0x60#8, 0x20#8]) (base := .rax) (rb := rb3) (q := qvt)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rax = vptr from rfl] at hs31
    refine step_seq hc31 hs31
      (X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ hdupVt) (by sep_perm))) ?_
    have hrsp3 : rb3.readReg64 .rsp = rb.readReg64 .rsp := hreg2 .rsp
    have hsp3 : rspAlignedEntry (rb3.readReg64 .rsp) := by rw [hrsp3]; exact hsp
    have hdf3 : rb3.rflags.df = false := by change rb2.rflags.df = false; rw [hdf2]; exact hdf
    have hcap' : cbStack ≤ cap := by simpa [sharedWeakCountReleaseWeakSpec] using hcap
    have hcall := hcb rfl rb3 retAddr cap hsp3 hdf3 hcap'
    dsimp only [virtualVoidCallbackSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcall
    have hargs3 : (readCallConvArgs sysv6Cc rb3).head? = some (.int .w64 ctrlPtr) := by
      change some (Val.int .w64 (rb3.readReg64 .rdi)) = some (Val.int .w64 ctrlPtr)
      rw [show rb3.readReg64 .rdi = rb2.readReg64 .rdi from rfl, hrdi2]
    rw [hargs3, hrsp3] at hcall
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hcall
    · refine X86.Entails.trans (X86.sepConj_elim_right (X86.codeAt base slice) _) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((ctx ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsToU64 ctrlPtr .full vptr ∗ X86.ptsToU64 (ctrlPtr + 16#64) .full 0#64 ∗ cbExtra)) ∗
          X86.ptsToU64 (vptr + 32#64) qvt fnPtr)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
    · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
      refine X86.pure_sepConj_elim_left fun hpresOut => X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
      have hrspOut := hpresOut.rsp_eq
      rw [hrsp3] at hrspOut
      obtain ⟨hOutRbx, hOutRbp, hOutR12, hOutR13, hOutR14, hOutR15⟩ := hpresOut.sysv_gprs lookup_ccSysv6
      exact sysvPreserved_of_same_calleeSaved hrspOut
        (by rw [hpresOut.df_eq, hdf3, hdf])
        (by rw [hOutRbx]; exact hreg2 .rbx)
        (by rw [hOutRbp]; exact hreg2 .rbp)
        (by rw [hOutR12]; exact hreg2 .r12)
        (by rw [hOutR13]; exact hreg2 .r13)
        (by rw [hOutR14]; exact hreg2 .r14)
        (by rw [hOutR15]; exact hreg2 .r15)
  · -- Non-zero path: 0x09 `mov rax, -1; lock xadd [rdi+16], rax; test rax, rax; je 0x1c; ret`
    simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] :=
      codeAt_atom_noReloc_eq (off := 9) (len := 7) hreal (by decide) (by decide) (by decide)
    have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x47#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 16) (len := 6) hreal (by decide) (by decide) (by decide)
    have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0x48#8, 0x85#8, 0xc0#8] :=
      codeAt_atom_noReloc_eq (off := 22) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 25#64) [0x74#8, 0x01#8] :=
      codeAt_atom_noReloc_eq (off := 25) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 27) (len := 1) hreal (by decide) (by decide) (by decide)
    -- 0x09: mov rax, -1
    refine step_seq hc9 (step_mov_reg64_imm (cfg := cfg) (pc := base + 9#64)
      (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
      (dst := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax 0xffffffffffffffff#64
    -- 0x10: lock xadd [rdi + 16], rax
    have hs16 := step_lock_xadd_mem64_reg64 (cfg := cfg) (pc := base + 16#64) (disp := 16#64)
      (v := weakOwners) (bs := [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x47#8, 0x10#8])
      (base := .rdi) (src := .rax) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    dsimp only at hs16
    have hrdi3 : rb3.readReg64 .rdi = ctrlPtr := by rw [show rb3.readReg64 .rdi = rb2.readReg64 .rdi from rfl, hreg2 .rdi]; exact hrdi
    have haddM1 : weakOwners + 0xffffffffffffffff#64 = weakOwners - 1#64 := by bv_omega
    rw [hrdi3, show rb3.readReg64 .rax = 0xffffffffffffffff#64 from rfl, add64_compute_val, haddM1] at hs16
    refine step_seq hc16 hs16 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb4 := { rb3.writeReg64 .rax weakOwners with
      rflags := (computeAdd .Q64 weakOwners 0xffffffffffffffff#64 false rb3.rflags.df).2 }
    -- 0x16: test rax, rax
    refine step_seq_af hc22 (step_test_reg64_self (cfg := cfg) (pc := base + 22#64) (r := .rax)
      (bs := [0x48#8, 0x85#8, 0xc0#8]) (rb := rb4) (hext _) (by decide) (by decide) (by decide))
      (by sep_perm) fun rb5 hag5 => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs5, _, _, hdf5, hzf5, _, _, _⟩ := agreeExcept_af_all hag5
    have hreg5 : ∀ r, rb5.readReg64 r = rb4.readReg64 r :=
      fun r => congrArg (fun f => f.get r) hregs5
    have hzf5' : evalCond .e rb5.rflags = false := by
      change rb5.rflags.zf = false
      rw [hzf5]
      have hrax4 : rb4.readReg64 .rax = weakOwners := rfl
      rw [hrax4]
      have h := evalCond_e_logic64 weakOwners rb4.rflags.df
      change (computeLogicFlags .Q64 weakOwners rb4.rflags.df).1.zf = false
      have hbeq : (weakOwners == 0#64) = false := beq_false_of_ne hzero
      rw [← hbeq]
      exact h
    -- 0x19: je +1 (not taken!)
    have hs25 := step_jcc_rel (cfg := cfg) (pc := base + 25#64) (disp := 1#64)
      (bs := [0x74#8, 0x01#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    rw [hzf5'] at hs25
    refine step_seq hc25 hs25 (by sep_perm) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    -- 0x1b: ret
    refine finish_ret_drop_p (rbPre := rb5)
      (PostRes := X86.ptsToU64 ctrlPtr .full vptr ∗
        X86.ptsToU64 (ctrlPtr + 16#64) .full (weakOwners - 1#64) ∗ cbExtra)
      (hext _) hc27 (by rw [hreg5 .rsp]; exact hreg2 .rsp) ?_ (by sep_perm) X86.Entails.rfl
    have hdf5' : rb5.rflags.df = rb.rflags.df := by
      rw [hdf5, computeLogicFlags_df]
      dsimp only [rb4, rb3]
      rw [computeAdd_df, rflags_writeReg64, hdf2, computeLogicFlags_df, rflags_writeReg64]
    exact sysvPreserved_ret hdf5'
      (by rw [hreg5 .rbx]; exact hreg2 .rbx)
      (by rw [hreg5 .rbp]; exact hreg2 .rbp)
      (by rw [hreg5 .r12]; exact hreg2 .r12)
      (by rw [hreg5 .r13]; exact hreg2 .r13)
      (by rw [hreg5 .r14]; exact hreg2 .r14)
      (by rw [hreg5 .r15]; exact hreg2 .r15)


end VerifiedLibraries.LibcxxX86

end
