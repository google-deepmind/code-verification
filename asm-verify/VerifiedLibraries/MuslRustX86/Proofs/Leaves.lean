/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl Leaf Runtime Atoms (`VerifiedLibraries.MuslRustX86.Proofs.Leaves`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for the non-VM leaf runtime atoms:
1. One-byte `retq` no-op stubs (`_init(W)`, `__init_ssp(W)`, `_fini(W)`/`__funcs_on_exit(W)`/`__stdio_exit(W)`,
   `__vm_wait` across `mmap`/`mremap`/`munmap`);
2. `__errno_location` / `___errno_location` (`errno_locationAtom`);
3. `__syscall_ret` (`syscall_retAtom`, both success-only and full success+error paths);
4. `__set_thread_area` (`set_thread_areaAtom`, `arch_prctl(ARCH_SET_FS)`);
5. Single-threaded `__lock`, `__unlock`, `__ofl_lock`, `__ofl_unlock`, and `close_file(NULL)`;
6. `libc_exit_fini` and `libc_start_init` (empty `.fini_array`/`.init_array`, handling all
   static-linker `GOTPCREL` forms).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 0. Shared `FnSpecAt` Postcondition Combinators -/

theorem readCallConvArgs_sysv6 (rb : X86Regs) :
    readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

theorem readCallConvRets_sysv6 (rb : X86Regs) :
    readCallConvRets sysv6Cc rb = [.int .w64 (rb.readReg64 .rax)] := rfl

theorem finish_fnSpec_post {rb rb' : X86Regs} {pc' retAddr : BitVec 64} {cap : Nat}
    {PostFn : X86Regs → X86.SepProp} {Drop P : X86.SepProp}
    (hpres : SysvPreserved sysv6Cc rb rb')
    (hsplit : P ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rb') ∗ Drop) :
    P ⊢ (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostFn rbOut) := by
  refine X86.Entails.trans hsplit ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hpres)

private theorem rflags_writeReg64_lv (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags_lv (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem computeAdd_df_lv (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by simp [computeAdd]

/-! ## 1. One-Byte No-Op Stubs (`retq`) -/

/-- Generic `FnSpecAt` proof for any 1-byte `retq` (`0xc3`) no-op stub atom. -/
theorem dummy1_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} (atom : CodeAtom)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0xc3#8]) (hrel : atom.relocs = []) (sn : Nat) :
    FnSpecAt cfg (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) (dummyFnSpec sn) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id
  let rsp := rb.readReg64 .rsp
  dsimp only [dummyFnSpec]
  have hcode : CodeAtomLoaded atom pl ⊢ X86.codeAt base [0xc3#8] := by
    rw [← hbytes]; exact codeAtomLoaded_bytes_noReloc hrel
  let rb1 := rb.writeReg64 .rsp (rsp + 8#64)
  have hret := step_ret (cfg := cfg) (pc := base) (retAddr := retAddr) (rb := rb) (q := .full) (hext _)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.emp)
      (step_with_code (X86.Entails.refl _) hret))
  have hpres : SysvPreserved sysv6Cc rb rb1 := by
    refine sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl
  exact finish_fnSpec_post hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn rb1 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (X86.codeAt base [0xc3#8] ∗ tlsRes none ∗ x86V4Arch.ditInv .erased))

theorem init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr libc_start_main_initAtomId)
      (CodeAtomLoaded libc_start_main_initAtom pl) (dummyFnSpec sn) :=
  dummy1_fnSpecAt libc_start_main_initAtom hprog rfl rfl sn

theorem init_ssp_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr init_sspAtomId)
      (CodeAtomLoaded init_sspAtom pl) (dummyFnSpec sn) :=
  dummy1_fnSpecAt init_sspAtom hprog rfl rfl sn

theorem funcs_on_exit_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr funcs_on_exitAtomId)
      (CodeAtomLoaded funcs_on_exitAtom pl) (dummyFnSpec sn) :=
  dummy1_fnSpecAt funcs_on_exitAtom hprog rfl rfl sn

theorem vm_wait_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr vm_waitAtomId)
      (CodeAtomLoaded vm_waitAtom pl) (dummyFnSpec sn) :=
  dummy1_fnSpecAt vm_waitAtom hprog rfl rfl sn

theorem mremap_vm_wait_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr mremap_vm_waitAtomId)
      (CodeAtomLoaded mremap_vm_waitAtom pl) (dummyFnSpec sn) :=
  dummy1_fnSpecAt mremap_vm_waitAtom hprog rfl rfl sn

theorem munmap_vm_wait_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr munmap_vm_waitAtomId)
      (CodeAtomLoaded munmap_vm_waitAtom pl) (dummyFnSpec sn) :=
  dummy1_fnSpecAt munmap_vm_waitAtom hprog rfl rfl sn

/-- Generic `FnSpecAt` proof for a contiguous `crti.o` + `crtn.o` 3-byte `_init`/`_fini` pair:
    `crti` (`50`: `push %rax`) immediately followed at `+1` by `crtn` (`58 c3`: `pop %rax; ret`). -/
theorem crti_crtn_pair_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (crtiAtom crtnAtom : CodeAtom)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hCrtiBytes : crtiAtom.bytes = [0x50#8]) (hCrtiRel : crtiAtom.relocs = [])
    (hCrtnBytes : crtnAtom.bytes = [0x58#8, 0xc3#8]) (hCrtnRel : crtnAtom.relocs = [])
    (hadj : pl.atomAddr crtnAtom.id = pl.atomAddr crtiAtom.id + 1#64)
    (sn : Nat := 8) (hsn : 8 ≤ sn := by omega) :
    FnSpecAt cfg (pl.atomAddr crtiAtom.id)
      (CodeAtomLoaded crtiAtom pl ∗ CodeAtomLoaded crtnAtom pl)
      (dummyFnSpec sn) := by
  intro rb retAddr cap _ _ hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr crtiAtom.id
  let rsp := rb.readReg64 .rsp
  dsimp only [dummyFnSpec] at hcap ⊢
  have hcodeI : CodeAtomLoaded crtiAtom pl ⊢ X86.codeAt base [0x50#8] := by
    rw [← hCrtiBytes]; exact codeAtomLoaded_bytes_noReloc hCrtiRel
  have hcodeN : CodeAtomLoaded crtnAtom pl ⊢ X86.codeAt (base + 1#64) [0x58#8, 0xc3#8] := by
    rw [← hadj, ← hCrtnBytes]; exact codeAtomLoaded_bytes_noReloc hCrtnRel
  have hcPop : X86.codeAt (base + 1#64) [0x58#8, 0xc3#8] ⊢ X86.codeAt (base + 1#64) [0x58#8] := by
    have h := codeAt_subslice_eq (base := base + 1#64) (bs := [0x58#8, 0xc3#8])
      (off := 0) (len := 1) (sub := [0x58#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hcRet : X86.codeAt (base + 1#64) [0x58#8, 0xc3#8] ⊢ X86.codeAt (base + 2#64) [0xc3#8] := by
    have h := codeAt_subslice_eq (base := base + 1#64) (bs := [0x58#8, 0xc3#8])
      (off := 1) (len := 1) (sub := [0xc3#8]) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at h; exact h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
        _ ⊢ (CodeAtomLoaded crtiAtom pl ∗ CodeAtomLoaded crtnAtom pl ∗ _))
      (X86.sepConj_mono hcodeI (X86.sepConj_mono_left _ hcodeN))) ?_
  -- 0: push %rax
  let rsp1 := rsp - 8#64
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind (X86.Entails.refl _)
    (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb)
      (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  -- 1: pop %rax
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb2 := (rb1.writeReg64 .rsp rsp).writeReg64 .rax (rb.readReg64 .rax)
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x58#8] ∗ X86.regsOwn rb1 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .rax))
      (fun pc' => ⌜pc' = base + 2#64⌝ ∗ X86.regsOwn rb2 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .rax)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 1#64) (bs := [0x58#8]) (dst := .rax)
      (rb := rb1) (q := .full) (v := rb.readReg64 .rax) (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rsp = rsp1 := readReg64_writeReg64_self rb .rsp rsp1
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr1, hrsp10, bv64_add_ofNat] at h; exact h
  refine step_bind hcPop hs1 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rax) (cap := cap) (by omega) h264
    (by sep_perm) ?_
  -- 2: ret
  let rb3 := rb2.writeReg64 .rsp (rsp + 8#64)
  have hret : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0xc3#8] ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 2#64) (retAddr := retAddr) (rb := rb2)
      (q := .full) (hext _)
    have hr2 : rb2.readReg64 .rsp = rsp := by
      simp only [rb2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    dsimp only [X86.retSlot] at h ⊢; rw [hr2] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.codeAt base [0x50#8] ∗ X86.stackBytes rsp cap ∗ tlsRes none ∗
        x86V4Arch.ditInv .erased ∗ X86.emp)
      (step_with_code hcRet hret))
  have hpres : SysvPreserved sysv6Cc rb rb3 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [rb3, rb2, rb1, rsp, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
        rflags_writeReg64_lv, ne_eq, reduceCtorEq, not_false_eq_true]
  exact finish_fnSpec_post hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (X86.codeAt (base + 1#64) [0x58#8, 0xc3#8] ∗ X86.codeAt base [0x50#8] ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased))

/-- Real `crti.o` + `crtn.o` `_init` (`push %rax; pop %rax; ret`, 3 bytes). -/
theorem crti_init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hadj : pl.atomAddr crtn_init_s3AtomId = pl.atomAddr crti_init_s3AtomId + 1#64)
    (sn : Nat := 8) (hsn : 8 ≤ sn := by omega) :
    FnSpecAt cfg (pl.atomAddr crti_init_s3AtomId)
      (CodeAtomLoaded crti_init_s3Atom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl)
      (dummyFnSpec sn) :=
  crti_crtn_pair_fnSpecAt crti_init_s3Atom crtn_init_s3Atom hprog rfl rfl rfl rfl hadj sn hsn

/-- Real `crti.o` + `crtn.o` `_fini` (`push %rax; pop %rax; ret`, 3 bytes). -/
theorem crti_fini_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hadj : pl.atomAddr crtn_fini_s4AtomId = pl.atomAddr crti_fini_s4AtomId + 1#64)
    (sn : Nat := 8) (hsn : 8 ≤ sn := by omega) :
    FnSpecAt cfg (pl.atomAddr crti_fini_s4AtomId)
      (CodeAtomLoaded crti_fini_s4Atom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl)
      (dummyFnSpec sn) :=
  crti_crtn_pair_fnSpecAt crti_fini_s4Atom crtn_fini_s4Atom hprog rfl rfl rfl rfl hadj sn hsn

/-! ## 2. `__errno_location` (`errno_locationAtom`) -/

/-- `__errno_location()` reads `fs:[0]` (= `tp`) and returns `tp + 0x34` in `rax`. -/
theorem errno_location_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr errno_locationAtomId)
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationFnSpec tp) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr errno_locationAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [errnoLocationFnSpec, TlsSelfPtr, tlsRes]
  have hcodeAll : CodeAtomLoaded errno_locationAtom pl ⊢ X86.codeAt base errno_locationAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base errno_locationAtom.bytes ⊢
      X86.codeAt base [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes)
      (off := 0) (len := 9) (by decide) (by decide) (by decide)
  have hc9 : X86.codeAt base errno_locationAtom.bytes ⊢
      X86.codeAt (base + 9#64) [0x48#8, 0x83#8, 0xc0#8, 0x34#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes)
      (off := 9) (len := 4) (by decide) (by decide) (by decide)
  have hc13 : X86.codeAt base errno_locationAtom.bytes ⊢ X86.codeAt (base + 13#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := errno_locationAtom.bytes)
      (off := 13) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  -- 0: mov rax, fs:[0]
  let rb1 := rb.writeReg64 .rax tp
  refine step_bind hc0 (step_mov_rax_fs0 (cfg := cfg) (pc := base) (fsVal := tp) (v := tp)
    (rb := rb) (dqFs := .discarded) (q := .discarded) (hext _)) (by sep_perm) ?_
  -- 9: add rax, 0x34
  let rf2 := (computeAdd .Q64 tp 0x34#64 false rb.rflags.df).2
  let rb2 := (rb1.writeReg64 .rax (tp + 0x34#64)).setRFlags rf2
  have hs1 : X86.Reaches cfg (base + 9#64)
      (X86.codeAt (base + 9#64) [0x48#8, 0x83#8, 0xc0#8, 0x34#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb2) := by
    have hr1 : rb1.readReg64 .rax = tp := rfl
    have hdf1 : rb1.rflags.df = rb.rflags.df := rfl
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 9#64) (imm := 0x34#64)
      (bs := [0x48#8, 0x83#8, 0xc0#8, 0x34#8]) (r := .rax) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    rw [hr1, hdf1] at h; simpa [rb2, rf2, bv64_add_ofNat] using h
  refine step_bind hc9 hs1 (by sep_perm) ?_
  -- 13: ret
  let rb3 := rb2.writeReg64 .rsp (rsp + 8#64)
  have hs2 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0xc3#8] ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr) := by
    have hr2 : rb2.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 13#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
    rw [hr2] at h; simpa [rb3, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ X86.fsBaseOwnAt .discarded tp ∗
        x86V4Arch.ditInv .erased ∗ X86.ptsToU64 tp .discarded tp)
      (step_with_code hc13 hs2))
  have hpres : SysvPreserved sysv6Cc rb rb3 := by
    refine sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl
  have hrets : readCallConvRets sysv6Cc rb3 = [.int .w64 (tp + 0x34#64)] := rfl
  refine finish_fnSpec_post
    (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (tp + 0x34#64)]⌝ ∗ X86.ptsToU64 tp .discarded tp)
    (Drop := X86.codeAt base errno_locationAtom.bytes ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased)
    hpres ?_
  rw [hrets]
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.emp ∗ X86.ptsToU64 tp .discarded tp) ∗
        (X86.codeAt base errno_locationAtom.bytes ∗ X86.fsBaseOwnAt .discarded tp ∗ x86V4Arch.ditInv .erased))) ?_
  refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_intro rfl))))))

/-! ## 3. `__syscall_ret` (`syscall_retAtom`: Success & Full Error Paths) -/

/-- `__syscall_ret(r)` on the success path (`r < -4095`): returns `r` without touching TLS or stack. -/
theorem syscall_ret_ok_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {r : BitVec 64}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr syscall_retAtomId)
      (CodeAtomLoaded syscall_retAtom pl) (syscallRetOkFnSpec r) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr syscall_retAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [syscallRetOkFnSpec]
  rw [readCallConvArgs_sysv6]
  dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = r ∧ r < syscallErrThreshold⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hlt⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded syscall_retAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢
      X86.codeAt base [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 7)
      (sub := [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x77#8, 0x04#8] :=
    codeAt_atom_noReloc_eq hreal (off := 7) (len := 2) (by decide) (by decide) (by decide)
  have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x48#8, 0x89#8, 0xf8#8] :=
    codeAt_atom_noReloc_eq hreal (off := 9) (len := 3) (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 12#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 12) (len := 1) (by decide) (by decide) (by decide)
  -- 0: cmp rdi, -0x1000
  let rf1 := (computeSub .Q64 r 0xfffffffffffff000#64 false rb.rflags.df).2
  let rb1 := rb.setRFlags rf1
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base) (imm := 0xfffffffffffff000#64)
      (bs := [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8]) (r := .rdi) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdi] at h; simpa [rb1, rf1] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 7: ja +4 (not taken since r < -4095)
  have hja : evalCond .a rb1.rflags = false := by
    change evalCond .a (computeSub .Q64 r 0xfffffffffffff000#64 false rb.rflags.df).2 = false
    rw [evalCond_ja_subFlags]
    have hnot : ¬ (0xfffffffffffff000#64 < r) := by
      rw [BitVec.lt_def]
      have hlt' : r.toNat < (0xfffffffffffff001#64).toNat := BitVec.lt_def.mp hlt
      simp only [BitVec.toNat_ofNat] at hlt' ⊢
      omega
    simp [hnot]
  have hs1 : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0x77#8, 0x04#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 9#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 4#64)
      (bs := [0x77#8, 0x04#8]) (cc := .a) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    simpa [hja, bv64_add_ofNat] using h
  refine step_bind hc7 hs1 (by sep_perm) ?_
  -- 9: mov rax, rdi
  let rb2 := rb1.writeReg64 .rax r
  refine step_bind hc9 (step_mov64_eq (cfg := cfg) (pc := base + 9#64) (pcNext := base + 12#64)
    (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrdi rfl) (by sep_perm) ?_
  -- 12: ret
  let rb3 := rb2.writeReg64 .rsp (rsp + 8#64)
  have hs3 : X86.Reaches cfg (base + 12#64)
      (X86.codeAt (base + 12#64) [0xc3#8] ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr) := by
    have hr2 : rb2.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 12#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
    rw [hr2] at h; simpa [rb3, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hc12 hs3))
  have hpres : SysvPreserved sysv6Cc rb rb3 := by
    refine sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl
  have hrets : readCallConvRets sysv6Cc rb3 = [.int .w64 r] := rfl
  refine finish_fnSpec_post
    (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 r]⌝)
    (Drop := X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
    hpres ?_
  rw [hrets]
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗
        (X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased))) ?_
  refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.pure_intro rfl)))))

/-- Full `__syscall_ret(r)` contract covering both success (`r < -4095`) and error (`-4095 ≤ r`). -/
theorem syscall_ret_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {tp r : BitVec 64}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hErrnoAddr : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false) :
    FnSpecAt cfg (pl.atomAddr syscall_retAtomId)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (syscallRetFnSpec tp r) := by
  by_cases hlt : r < syscallErrThreshold
  · -- Success path: frame `ErrnoOwn tp` around `syscall_ret_ok_fnSpecAt`.
    intro rb retAddr cap halign hdf _
    have hOk := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := r) hprog
      rb retAddr cap halign hdf (Nat.zero_le _)
    dsimp only [syscallRetFnSpec, syscallRetOkFnSpec] at hOk ⊢
    rw [readCallConvArgs_sysv6] at hOk ⊢
    dsimp only [] at hOk ⊢
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = r⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hrdi => ?_
    have hF := X86.Reaches.frame
      (CodeAtomLoaded errno_locationAtom pl ∗ X86.fsBaseOwnAt .discarded tp ∗ ErrnoOwn tp) hOk
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hF
    · dsimp only [tlsRes]
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.emp ∗ (CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            x86V4Arch.ditInv .erased ∗
            (CodeAtomLoaded errno_locationAtom pl ∗ X86.fsBaseOwnAt .discarded tp ∗ ErrnoOwn tp)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.pure_intro (And.intro hrdi hlt))) ?_
      sep_perm
    · simp only [hlt, ite_true]
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜pc' = retAddr⌝ ∗
            ((∃ₛ rb', ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 r]⌝) ∗
             (CodeAtomLoaded errno_locationAtom pl ∗ X86.fsBaseOwnAt .discarded tp ∗ ErrnoOwn tp)))) ?_
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 r]⌝ ∗ ErrnoOwn tp) ∗
            (CodeAtomLoaded errno_locationAtom pl ∗ X86.fsBaseOwnAt .discarded tp))) ?_
      exact X86.sepConj_elim_left _ _
  · -- Error path (`r ≥ -4095`): save `rdi`, call `___errno_location`, store `-edi` at `[rax]`, return `-1`.
    intro rb retAddr cap halign hdf hcap
    have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
    let base := pl.atomAddr syscall_retAtomId
    let rsp := rb.readReg64 .rsp
    dsimp only [syscallRetFnSpec] at hcap ⊢
    rw [readCallConvArgs_sysv6]
    dsimp only []
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = r⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hrdi => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
    refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded syscall_retAtom pl ∗ _)) ?_
    refine reaches_of_codeAtomLoaded fun slice hreal => ?_
    have hb := codeAtomRealizesSlice_bounds hreal
    have h48 : slice.length = 48 := hb.1
    have hTgtErrno : (base + BitVec.ofNat 64 27) + (X86.Obj.word32OfBytesLE slice 23).signExtend 64 =
        pl.atomAddr errno_locationAtomId := by
      have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
        (r := { offset := 0x17, kind := .plt32, target := .sym "___errno_location" false, addend := -4 })
        (by simp [syscall_retAtom]) (Or.inr rfl)
        (fun r1 hr1 => by simp [syscall_retAtom] at hr1; subst hr1; decide)
        hErrnoDef 27
      dsimp only at h
      refine h.trans ?_
      change pl.symAddr "___errno_location" + 0#64 = _
      rw [BitVec.add_zero, hErrnoAddr]
    obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 23) (by omega)
    have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8] := by
      have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 7)
        (sub := [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8]) (by decide) (by decide) (by decide)
      rw [BitVec.add_zero] at h; exact h
    have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x77#8, 0x04#8] :=
      codeAt_atom_noReloc_eq hreal (off := 7) (len := 2) (by decide) (by decide) (by decide)
    have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xec#8, 0x18#8] :=
      codeAt_atom_noReloc_eq hreal (off := 13) (len := 4) (by decide) (by decide) (by decide)
    have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0x48#8, 0x89#8, 0x7c#8, 0x24#8, 0x08#8] :=
      codeAt_atom_noReloc_eq hreal (off := 17) (len := 5) (by decide) (by decide) (by decide)
    have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0xe8#8, a0, a1, a2, a3] := by
      have h := codeAt_atom_subslice hreal (off := 22) (len := 5) (by decide)
      have hsplit : (slice.drop 22).take 5 = (slice.drop 22).take 1 ++ (slice.drop 23).take 4 := list_take_split slice 22 1 4
      have hop : (slice.drop 22).take 1 = [0xe8#8] := by
        simpa [syscall_retAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 22) (len := 1) (by decide)
      rw [hsplit, hop, hABs] at h; exact h
    have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0x48#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8] :=
      codeAt_atom_noReloc_eq hreal (off := 27) (len := 5) (by decide) (by decide) (by decide)
    have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0xf7#8, 0xdf#8] :=
      codeAt_atom_noReloc_eq hreal (off := 32) (len := 2) (by decide) (by decide) (by decide)
    have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x89#8, 0x38#8] :=
      codeAt_atom_noReloc_eq hreal (off := 34) (len := 2) (by decide) (by decide) (by decide)
    have hc36 : X86.codeAt base slice ⊢ X86.codeAt (base + 36#64) [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] :=
      codeAt_atom_noReloc_eq hreal (off := 36) (len := 7) (by decide) (by decide) (by decide)
    have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] :=
      codeAt_atom_noReloc_eq hreal (off := 43) (len := 4) (by decide) (by decide) (by decide)
    have hc47 : X86.codeAt base slice ⊢ X86.codeAt (base + 47#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq hreal (off := 47) (len := 1) (by decide) (by decide) (by decide)
    let rsp1 := rsp - 8#64
    let rsp2 := rsp - 16#64
    let rsp3 := rsp - 24#64
    let rsp4 := rsp - 32#64
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
    refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
    refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
    refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
    refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
    have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
    have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
    have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
    rw [hr2, hr3, hr4]
    -- 0: cmp rdi, -0x1000
    let rf1 := (computeSub .Q64 r 0xfffffffffffff000#64 false rb.rflags.df).2
    let rb1 := rb.setRFlags rf1
    have hs0 : X86.Reaches cfg base
        (X86.codeAt base [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8] ∗ X86.regsOwn rb)
        (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb1) := by
      have h := step_cmp_reg64_imm (cfg := cfg) (pc := base) (imm := 0xfffffffffffff000#64)
        (bs := [0x48#8, 0x81#8, 0xff#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8]) (r := .rdi) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      rw [hrdi] at h; simpa [rb1, rf1] using h
    refine step_bind hc0 hs0 (by sep_perm) ?_
    -- 7: ja +4 (taken)
    have hja : evalCond .a rb1.rflags = true := by
      change evalCond .a (computeSub .Q64 r 0xfffffffffffff000#64 false rb.rflags.df).2 = true
      rw [evalCond_ja_subFlags]
      have hgt : 0xfffffffffffff000#64 < r := by
        rw [BitVec.lt_def]
        have hge : (0xfffffffffffff001#64).toNat ≤ r.toNat := Nat.le_of_not_lt (fun h => hlt (BitVec.lt_def.mpr h))
        simp only [BitVec.toNat_ofNat] at hge ⊢
        omega
      simp [hgt]
    have hs1 : X86.Reaches cfg (base + 7#64)
        (X86.codeAt (base + 7#64) [0x77#8, 0x04#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb1) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 4#64)
        (bs := [0x77#8, 0x04#8]) (cc := .a) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
      simpa [hja, bv64_add_ofNat] using h
    refine step_bind hc7 hs1 (by sep_perm) ?_
    -- 13: sub rsp, 0x18
    let rf2 := (computeSub .Q64 rsp 0x18#64 false rb.rflags.df).2
    let rb2 := (rb1.writeReg64 .rsp rsp3).setRFlags rf2
    have hs2 : X86.Reaches cfg (base + 13#64)
        (X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xec#8, 0x18#8] ∗ X86.regsOwn rb1)
        (fun pc' => ⌜pc' = base + 17#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 13#64) (imm := 0x18#64)
        (bs := [0x48#8, 0x83#8, 0xec#8, 0x18#8]) (r := .rsp) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      have hr1 : rb1.readReg64 .rsp = rsp := rfl
      have hdf1 : rb1.rflags.df = rb.rflags.df := rfl
      rw [hr1, hdf1] at h; simpa [rb2, rf2, rsp3, rsp, bv64_add_ofNat] using h
    refine step_bind hc13 hs2 (by sep_perm) ?_
    -- 17: mov [rsp+8], rdi
    have hrsp38 : rsp3 + 8#64 = rsp2 := by
      apply BitVec.eq_of_toNat_eq; simp only [rsp3, rsp2, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hs3 : X86.Reaches cfg (base + 17#64)
        (X86.codeAt (base + 17#64) [0x48#8, 0x89#8, 0x7c#8, 0x24#8, 0x08#8] ∗
          X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
        (fun pc' => ⌜pc' = base + 22#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 rsp2 .full r) := by
      have h := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := base + 17#64) (disp := 8#64)
        (bs := [0x48#8, 0x89#8, 0x7c#8, 0x24#8, 0x08#8]) (base := .rsp) (src := .rdi) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb2.readReg64 .rsp + 8#64 = rsp2 := hrsp38
      have hv : rb2.readReg64 .rdi = r := hrdi
      dsimp only at h; rw [ha, hv] at h; simpa [bv64_add_ofNat] using h
    refine step_bind hc17 hs3 (by sep_perm) ?_
    -- 22: call ___errno_location
    let rb3 := rb2.writeReg64 .rsp rsp4
    have hCall : X86.Reaches cfg (base + 22#64)
        (X86.codeAt (base + 22#64) [0xe8#8, a0, a1, a2, a3] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp4 8)
        (fun pc' => ⌜pc' = pl.atomAddr errno_locationAtomId⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp4 (base + 27#64)) := by
      have h := step_call_rel (cfg := cfg) (pc := base + 22#64)
        (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
        (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
      dsimp only [List.length_cons, List.length_nil] at h
      have hsp : rb2.readReg64 .rsp - 8#64 = rsp4 := hr4
      rw [hsp, hAW, bv64_add_ofNat, hTgtErrno] at h
      simpa [rb3, X86.retSlot] using h
    refine step_bind hc22 hCall (by sep_perm) ?_
    have hAlign4 : X86.rspAlignedEntry rsp4 := by
      unfold X86.rspAlignedEntry at halign ⊢
      change rsp.toNat % 16 = 8 at halign
      have hsub : rsp4.toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le (by omega)
      omega
    have hErrnoRun := errno_location_fnSpecAt (cfg := cfg) (pl := pl) (tp := tp) hprog
      rb3 (base + 27#64) (cap - 8 - 8 - 8 - 8) hAlign4 (by exact hdf) (Nat.zero_le _)
    have hrsp3_eq : rb3.readReg64 .rsp = rsp4 := rfl
    rw [hrsp3_eq] at hErrnoRun
    dsimp only [errnoLocationFnSpec, ErrnoOwn, ErrnoSlot, tlsRes] at hErrnoRun ⊢
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ errVal : BitVec 32, X86.ptsToU32 (tp + 0x34#64) .full errVal) ∗ _)) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun errVal => ?_
    refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.ptsToUninit rsp1 8 ∗
        X86.ptsToU64 rsp2 .full r ∗ X86.ptsToUninit rsp3 8 ∗ X86.ptsToU32 (tp + 0x34#64) .full errVal) hErrnoRun)) ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ rb4 : X86Regs, ⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ X86.regsOwn rb4 ∗
          X86.retSlot rsp4 (base + 27#64) ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
          ⌜readCallConvRets sysv6Cc rb4 = [.int .w64 (tp + 0x34#64)]⌝ ∗ TlsSelfPtr tp) ∗ _)) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rb4 => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ ⌜readCallConvRets sysv6Cc rb4 = [.int .w64 (tp + 0x34#64)]⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hpres4 => X86.reaches_pure_elim fun hret4 => ?_
    have hrsp4_back : rb4.readReg64 .rsp = rsp3 := by
      have h := hpres4.1; change rb4.readReg64 .rsp = rsp4 + 8#64 at h
      rw [h]; apply BitVec.eq_of_toNat_eq
      simp only [rsp4, rsp3, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hrax4 : rb4.readReg64 .rax = tp + 0x34#64 := by
      rw [readCallConvRets_sysv6] at hret4; injection hret4 with h0; injection h0
    refine reclaim_pushed_slot (rsp := rsp3) (v := base + 27#64) (cap := cap - 8 - 8 - 8)
      (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr4]; sep_perm) ?_
    -- 27: mov rdi, [rsp+8]
    let rb5 := rb4.writeReg64 .rdi r
    have hs5 : X86.Reaches cfg (base + 27#64)
        (X86.codeAt (base + 27#64) [0x48#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8] ∗
          X86.regsOwn rb4 ∗ X86.ptsToU64 rsp2 .full r)
        (fun pc' => ⌜pc' = base + 32#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 rsp2 .full r) := by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 27#64) (disp := 8#64)
        (bs := [0x48#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8]) (dst := .rdi) (base := .rsp) (rb := rb4)
        (q := .full) (v := r) (hext _) (by decide) (by decide) (by decide)
      have ha : rb4.readReg64 .rsp + 8#64 = rsp2 := by rw [hrsp4_back]; exact hrsp38
      dsimp only at h; rw [ha] at h; simpa [rb5, bv64_add_ofNat] using h
    refine step_bind hc27 hs5 (by sep_perm) ?_
    -- 32: neg edi
    let negR32 : BitVec 32 := 0#32 - r.truncate 32
    let rf6 := (computeSub .D32 0#64 ((r.truncate 32).zeroExtend 64) false rb5.rflags.df).2
    let rb6 := (rb5.writeReg64 .rdi (negR32.zeroExtend 64)).setRFlags rf6
    have hs6 : X86.Reaches cfg (base + 32#64)
        (X86.codeAt (base + 32#64) [0xf7#8, 0xdf#8] ∗ X86.regsOwn rb5)
        (fun pc' => ⌜pc' = base + 34#64⌝ ∗ X86.regsOwn rb6) := by
      have hr5 : rb5.readReg64 .rdi = r := rfl
      have h := step_neg_reg32 (cfg := cfg) (pc := base + 32#64) (bs := [0xf7#8, 0xdf#8])
        (r := .rdi) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hr5] at h; simpa [rb6, rf6, negR32, bv64_add_ofNat] using h
    refine step_bind hc32 hs6 (by sep_perm) ?_
    -- 34: mov [rax], edi
    have hs7 : X86.Reaches cfg (base + 34#64)
        (X86.codeAt (base + 34#64) [0x89#8, 0x38#8] ∗ X86.regsOwn rb6 ∗ X86.ptsToU32 (tp + 0x34#64) .full errVal)
        (fun pc' => ⌜pc' = base + 36#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU32 (tp + 0x34#64) .full negR32) := by
      have h := step_mov_mem32_reg32_ptsTo (cfg := cfg) (pc := base + 34#64) (disp := 0#64)
        (bs := [0x89#8, 0x38#8]) (base := .rax) (src := .rdi) (rb := rb6) (vOld := errVal)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb6.readReg64 .rax + 0#64 = tp + 0x34#64 := by
        rw [BitVec.add_zero]; exact hrax4
      have hv : (rb6.readReg64 .rdi).truncate 32 = negR32 := truncate32_zeroExtend64 negR32
      dsimp only at h; rw [ha, hv] at h; simpa [bv64_add_ofNat] using h
    refine step_bind hc34 hs7 (by sep_perm) ?_
    -- 36: mov rax, -1
    let rb7 := rb6.writeReg64 .rax 0xffffffffffffffff#64
    have hs8 : X86.Reaches cfg (base + 36#64)
        (X86.codeAt (base + 36#64) [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] ∗ X86.regsOwn rb6)
        (fun pc' => ⌜pc' = base + 43#64⌝ ∗ X86.regsOwn rb7) := by
      have h := step_mov_reg64_imm (cfg := cfg) (pc := base + 36#64) (imm := 0xffffffffffffffff#64)
        (bs := [0x48#8, 0xc7#8, 0xc0#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (dst := .rax) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb7, bv64_add_ofNat] using h
    refine step_bind hc36 hs8 (by sep_perm) ?_
    -- 43: add rsp, 0x18
    let rf8 := (computeAdd .Q64 rsp3 0x18#64 false rb7.rflags.df).2
    let rb8 := (rb7.writeReg64 .rsp rsp).setRFlags rf8
    have hrspBack : rsp3 + 0x18#64 = rsp := by
      apply BitVec.eq_of_toNat_eq; simp only [rsp3, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hs9 : X86.Reaches cfg (base + 43#64)
        (X86.codeAt (base + 43#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] ∗ X86.regsOwn rb7)
        (fun pc' => ⌜pc' = base + 47#64⌝ ∗ X86.regsOwn rb8) := by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + 43#64) (imm := 0x18#64)
        (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (r := .rsp) (rb := rb7)
        (hext _) (by decide) (by decide) (by decide)
      have hr7 : rb7.readReg64 .rsp = rsp3 := hrsp4_back
      dsimp only at h; rw [hr7, hrspBack] at h; simpa [rb8, rf8, bv64_add_ofNat] using h
    refine step_bind hc43 hs9 (by sep_perm) ?_
    refine join_uninit_slot (rsp := rsp2) (cap := cap - 8 - 8) (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
    refine reclaim_pushed_slot (rsp := rsp1) (v := r) (cap := cap - 8) (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
    refine join_uninit_slot (rsp := rsp) (cap := cap) (by omega) h264 (by sep_perm) ?_
    -- 47: ret
    let rb9 := rb8.writeReg64 .rsp (rsp + 8#64)
    have hs10 : X86.Reaches cfg (base + 47#64)
        (X86.codeAt (base + 47#64) [0xc3#8] ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp retAddr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb9 ∗ X86.retSlot rsp retAddr) := by
      have hr8 : rb8.readReg64 .rsp = rsp := rfl
      have h := step_ret (cfg := cfg) (pc := base + 47#64) (retAddr := retAddr) (rb := rb8) (q := .full) (hext _)
      rw [hr8] at h; simpa [rb9, X86.retSlot] using h
    refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (X86.stackBytes rsp cap ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full negR32)
        (step_with_code hc47 hs10))
    have hcal : ∀ rCal ∈ x86PreservedLocs, x86LocEnv rb4 rCal = x86LocEnv rb rCal := by
      intro loc hmem
      have h4 := hpres4.2.2 loc (by simpa [sysv6Cc, mkX86Cc] using hmem)
      rw [h4]
      simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hpres9 : SysvPreserved sysv6Cc rb rb9 := by
      refine sysvPreserved_of_same_calleeSaved rfl hpres4.2.1 ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hcal (.gpr .rbx) (by simp [x86PreservedLocs]); injection h
      · have h := hcal (.gpr .rbp) (by simp [x86PreservedLocs]); injection h
      · have h := hcal (.gpr .r12) (by simp [x86PreservedLocs]); injection h
      · have h := hcal (.gpr .r13) (by simp [x86PreservedLocs]); injection h
      · have h := hcal (.gpr .r14) (by simp [x86PreservedLocs]); injection h
      · have h := hcal (.gpr .r15) (by simp [x86PreservedLocs]); injection h
    have hrets9 : readCallConvRets sysv6Cc rb9 = [.int .w64 0xffffffffffffffff#64] := rfl
    simp only [hlt, ite_false]
    refine finish_fnSpec_post
      (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0xffffffffffffffff#64]⌝ ∗
        TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full negR32)
      (Drop := X86.codeAt base slice)
      hpres9 ?_
    rw [hrets9]
    refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb9 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.emp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full negR32) ∗
          X86.codeAt base slice)) ?_
    refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_intro rfl))))))

/-! ## 4. `__set_thread_area` (`set_thread_areaAtom`) -/

/-- `__set_thread_area(tp)` executes `arch_prctl(ARCH_SET_FS, tp)` and returns `0`. -/
theorem set_thread_area_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {oldFs tp : BitVec 64}
    (hva : tp.toNat < X86.X86_USER_VA_LIMIT.toNat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr set_thread_areaAtomId)
      (CodeAtomLoaded set_thread_areaAtom pl) (setThreadAreaFnSpec oldFs tp) := by
  intro rb retAddr cap _ _ _
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr set_thread_areaAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [setThreadAreaFnSpec]
  rw [readCallConvArgs_sysv6]
  dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = tp⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  have hcodeAll : CodeAtomLoaded set_thread_areaAtom pl ⊢ X86.codeAt base set_thread_areaAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xfe#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes)
      (off := 0) (len := 3) (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt (base + 3#64) [0xbf#8, 0x02#8, 0x10#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes)
      (off := 3) (len := 5) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt (base + 8#64) [0xb8#8, 0x9e#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes)
      (off := 8) (len := 5) (by decide) (by decide) (by decide)
  have hc13 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt (base + 13#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes)
      (off := 13) (len := 2) (by decide) (by decide) (by decide)
  have hc15 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt (base + 15#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes)
      (off := 15) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded set_thread_areaAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  -- 0: mov rsi, rdi
  let rb1 := rb.writeReg64 .rsi tp
  refine step_bind hc0 (step_mov64_eq (cfg := cfg) (pc := base) (pcNext := base + 3#64)
    (bs := [0x48#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .rdi) (rb := rb) (rb' := rb1)
    (hext _) (by decide) (by decide) (by decide) rfl hrdi rfl) (by sep_perm) ?_
  -- 3: mov edi, 0x1002
  let rb2 := rb1.writeReg64 .rdi 0x1002#64
  have hs1 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0xbf#8, 0x02#8, 0x10#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 3#64) (imm := 0x1002#64)
      (bs := [0xbf#8, 0x02#8, 0x10#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc3 hs1 (by sep_perm) ?_
  -- 8: mov eax, 0x9e (__NR_arch_prctl)
  let rb3 := rb2.writeReg64 .rax 0x9e#64
  have hs2 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0xb8#8, 0x9e#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 8#64) (imm := 0x9e#64)
      (bs := [0xb8#8, 0x9e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc8 hs2 (by sep_perm) ?_
  -- 13: syscall (arch_prctl ARCH_SET_FS)
  have hsys : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rb3 ∗ X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.Reaches.afterSyscallRegsOwn rb3 0#64 ∗ X86.fsBaseOwn tp) := by
    have h := X86.Reaches.step_syscall_arch_prctl_set_fs (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := base + 13#64) (rb := rb3) (oldFs := oldFs)
      rfl rfl hva
    have hsi : rb3.regs.get .rsi = tp := rfl
    rw [hsi] at h; simpa [cfg, pureMemCfg, bv64_add_ofNat] using h
  refine step_bind hc13 hsys (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb4 := X86.Reaches.afterSyscallRegs rb3 rcx' r11' 0#64
  -- 15: ret
  let rb5 := rb4.writeReg64 .rsp (rsp + 8#64)
  have hs4 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0xc3#8] ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp retAddr) := by
    have hr4 : rb4.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 15#64) (retAddr := retAddr) (rb := rb4) (q := .full) (hext _)
    rw [hr4] at h; simpa [rb5, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.fsBaseOwn tp)
      (step_with_code hc15 hs4))
  have hpres : SysvPreserved sysv6Cc rb rb5 := by
    refine sysvPreserved_of_same_calleeSaved rfl rfl rfl rfl rfl rfl rfl rfl
  have hrets : readCallConvRets sysv6Cc rb5 = [.int .w64 0#64] := rfl
  refine finish_fnSpec_post
    (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp)
    (Drop := X86.codeAt base set_thread_areaAtom.bytes ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
    hpres ?_
  rw [hrets]
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb5 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.emp ∗ X86.fsBaseOwn tp) ∗
        (X86.codeAt base set_thread_areaAtom.bytes ∗ tlsRes none ∗ x86V4Arch.ditInv .erased))) ?_
  refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_intro rfl))))))

/-! ## 5. Single-Threaded `__lock`, `__unlock`, `__ofl_lock`, `__ofl_unlock`, `close_file(NULL)` -/

/-- `__lock(l)` returns immediately when `__libc.need_locks == 0` (at `__libc + 3`). -/
theorem lock_noop_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false) :
    FnSpecAt cfg (pl.atomAddr lockAtomId)
      (CodeAtomLoaded lockAtom pl) (lockNoopFnSpec (pl.symAddr "__libc")) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr lockAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [lockNoopFnSpec]
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 194 := hb.1
  have hTgtLibc : (base + BitVec.ofNat 64 7) + (X86.Obj.word32OfBytesLE slice 3).signExtend 64 =
      pl.symAddr "__libc" + 3#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x3, kind := .pc32, target := .sym "__libc" false, addend := -1 })
      (by simp [lockAtom]) (Or.inl rfl)
      (fun r1 hr1 => by simp [lockAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hLibcDef 7
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "__libc" + 3#64 = _
    rfl
  obtain ⟨b0, b1, b2, b3, hBs, hW⟩ := slice_word32_take4 (slice := slice) (off := 3) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x0f#8, 0xbe#8, 0x0d#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 0) (len := 7) (by decide +kernel)
    have hsplit : (slice.drop 0).take 7 = (slice.drop 0).take 3 ++ (slice.drop 3).take 4 := list_take_split slice 0 3 4
    have hop : (slice.drop 0).take 3 = [0x0f#8, 0xbe#8, 0x0d#8] := by
      simpa [lockAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0) (len := 3) (by decide +kernel)
    rw [hsplit, hop, hBs, BitVec.add_zero] at h; exact h
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x85#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq hreal (off := 7) (len := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x0f#8, 0x84#8, 0xb2#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 9) (len := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc193 : X86.codeAt base slice ⊢ X86.codeAt (base + 193#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 193) (len := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  -- 0: movsbl __libc+3(%rip), %ecx  → ecx = 0
  let rb1 := rb.writeReg64 .rcx 0#64
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x0f#8, 0xbe#8, 0x0d#8, b0, b1, b2, b3] ∗ X86.regsOwn rb ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb1 ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
    have h := step_movsbl_rip (cfg := cfg) (pc := base)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0x0f#8, 0xbe#8, 0x0d#8, b0, b1, b2, b3]) (dst := .rcx) (rb := rb)
      (q := .discarded) (b := 0#8) (hext _) (by simp) (by simp) (decode_movsbl_ecx_rip b0 b1 b2 b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hW, hTgtLibc] at h; simpa [rb1] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 7: testl %ecx, %ecx
  refine step_bind_exists_pure hc7 (step_test_reg32_self (cfg := cfg) (pc := base + 7#64)
    (bs := [0x85#8, 0xc9#8]) (r := .rcx) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  -- 9: je 0xc1
  have hje : evalCond .e rb2.rflags = true := by
    dsimp only [evalCond]; rw [agreeExcept_af_zf hag2]
    have hrcx : rb1.readReg64 .rcx = 0#64 := rfl
    rw [hrcx]; rfl
  have hs2 : X86.Reaches cfg (base + 9#64)
      (X86.codeAt (base + 9#64) [0x0f#8, 0x84#8, 0xb2#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 193#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 9#64) (disp := 0xb2#64)
      (bs := [0x0f#8, 0x84#8, 0xb2#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    simpa [hje, bv64_add_ofNat] using h
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc9 hs2 (by sep_perm) ?_
  -- 193: ret
  let rb3 := rb2.writeReg64 .rsp (rsp + 8#64)
  have hs3 : X86.Reaches cfg (base + 193#64)
      (X86.codeAt (base + 193#64) [0xc3#8] ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr) := by
    have hr2 : rb2.readReg64 .rsp = rsp := by rw [agreeExcept_af_regs hag2]; rfl
    have h := step_ret (cfg := cfg) (pc := base + 193#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
    rw [hr2] at h; simpa [rb3, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
      (step_with_code hc193 hs3))
  have hpres : SysvPreserved sysv6Cc rb rb3 := by
    refine sysvPreserved_of_same_calleeSaved rfl ((agreeExcept_af_df hag2).trans rfl) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide), agreeExcept_af_regs hag2]; rfl)
  exact finish_fnSpec_post
    (PostFn := fun _ => X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (Drop := X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
    hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm)

/-- `__unlock(l)` returns immediately when `*(int32_t*)l ≥ 0` (`v.msb = false`). -/
theorem unlock_noop_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {l : BitVec 64} {q : Dfrac} {v : BitVec 32}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr unlockAtomId)
      (CodeAtomLoaded unlockAtom pl) (unlockNoopFnSpec l q v) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr unlockAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [unlockNoopFnSpec]
  rw [readCallConvArgs_sysv6]
  dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = l ∧ v.msb = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hmsb⟩ => ?_
  have hcodeAll : CodeAtomLoaded unlockAtom pl ⊢ X86.codeAt base unlockAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base unlockAtom.bytes ⊢ X86.codeAt base [0x8b#8, 0x07#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := unlockAtom.bytes)
      (off := 0) (len := 2) (by decide) (by decide) (by decide)
  have hc2 : X86.codeAt base unlockAtom.bytes ⊢ X86.codeAt (base + 2#64) [0x85#8, 0xc0#8] :=
    codeAt_subslice_eq (base := base) (bs := unlockAtom.bytes)
      (off := 2) (len := 2) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base unlockAtom.bytes ⊢ X86.codeAt (base + 4#64) [0x78#8, 0x01#8] :=
    codeAt_subslice_eq (base := base) (bs := unlockAtom.bytes)
      (off := 4) (len := 2) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base unlockAtom.bytes ⊢ X86.codeAt (base + 6#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := unlockAtom.bytes)
      (off := 6) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded unlockAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  -- 0: movl (%rdi), %eax
  let rb1 := rb.writeReg64 .rax (v.zeroExtend 64)
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x8b#8, 0x07#8] ∗ X86.regsOwn rb ∗ X86.ptsToU32 l q v)
      (fun pc' => ⌜pc' = base + 2#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU32 l q v) := by
    have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base) (disp := 0#64)
      (bs := [0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := q) (v := v)
      (hext _) (by decide) (by decide) (by decide)
    have ha : rb.readReg64 .rdi + 0#64 = l := by rw [BitVec.add_zero]; exact hrdi
    dsimp only at h; rw [ha] at h; simpa [rb1] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 2: testl %eax, %eax
  refine step_bind_exists_pure hc2 (step_test_reg32_self (cfg := cfg) (pc := base + 2#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  -- 4: js +1 (not taken)
  have hjs : evalCond .s rb2.rflags = false := by
    dsimp only [evalCond]; rw [agreeExcept_af_sf hag2]
    have htr : (rb1.readReg64 .rax).truncate 32 = v := truncate32_zeroExtend64 v
    change (computeLogicFlags .D32 (((rb1.readReg64 .rax).truncate 32).zeroExtend 64) rb1.rflags.df).1.sf = false
    rw [htr]
    exact (evalCond_js_logicFlags_D32 v rb1.rflags.df).trans hmsb
  have hs2 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x78#8, 0x01#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 4#64) (disp := 1#64)
      (bs := [0x78#8, 0x01#8]) (cc := .s) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simpa [hjs, bv64_add_ofNat] using h
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc4 hs2 (by sep_perm) ?_
  -- 6: ret
  let rb3 := rb2.writeReg64 .rsp (rsp + 8#64)
  have hs3 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0xc3#8] ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr) := by
    have hr2 : rb2.readReg64 .rsp = rsp := by rw [agreeExcept_af_regs hag2]; rfl
    have h := step_ret (cfg := cfg) (pc := base + 6#64) (retAddr := retAddr) (rb := rb2) (q := .full) (hext _)
    rw [hr2] at h; simpa [rb3, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.ptsToU32 l q v)
      (step_with_code hc6 hs3))
  have hpres : SysvPreserved sysv6Cc rb rb3 := by
    refine sysvPreserved_of_same_calleeSaved rfl ((agreeExcept_af_df hag2).trans rfl) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide), agreeExcept_af_regs hag2]; rfl)
  exact finish_fnSpec_post
    (PostFn := fun _ => X86.ptsToU32 l q v)
    (Drop := X86.codeAt base unlockAtom.bytes ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
    hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm)

/-- `__ofl_lock()` acquires the single-threaded OFL lock (`__libc.need_locks == 0`) and returns
    `&ofl_head` (`pl.atomAddr ofl_headAtomId`). -/
theorem ofl_lock_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockAddr : pl.symAddr "__lock" = pl.atomAddr lockAtomId)
    (hLockDef : pl.isUndefWeakTarget (.sym "__lock" false) = false) :
    FnSpecAt cfg (pl.atomAddr ofl_lockAtomId)
      (CodeAtomLoaded ofl_lockAtom pl ∗ CodeAtomLoaded lockAtom pl)
      (oflLockFnSpec (pl.symAddr "__libc") (pl.atomAddr ofl_headAtomId)) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr ofl_lockAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [oflLockFnSpec] at hcap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded ofl_lockAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 28 := hb.1
  have hTgtLock : (base + BitVec.ofNat 64 16) + (X86.Obj.word32OfBytesLE slice 12).signExtend 64 =
      pl.atomAddr lockAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xc, kind := .plt32, target := .sym "__lock" false, addend := -4 })
      (by simp [ofl_lockAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [ofl_lockAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hLockDef 16
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "__lock" + 0#64 = _
    rw [BitVec.add_zero, hLockAddr]
  have hTgtHead : (base + BitVec.ofNat 64 23) + (X86.Obj.word32OfBytesLE slice 19).signExtend 64 =
      pl.atomAddr ofl_headAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x13, kind := .pc32, target := .atom ofl_headAtomId 0, addend := -4 })
      (by simp [ofl_lockAtom]) (Or.inl rfl)
      (fun r1 hr1 => by simp [ofl_lockAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      rfl 23
    dsimp only at h
    refine h.trans ?_
    change pl.atomAddr ofl_headAtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨l0, l1, l2, l3, hLBs, _⟩ := slice_word32_take4 (slice := slice) (off := 7) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 12) (by omega)
  obtain ⟨h0, h1, h2, h3, hHBs, hHW⟩ := slice_word32_take4 (slice := slice) (off := 19) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 4)
      (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x8d#8, 0x3d#8, l0, l1, l2, l3] := by
    have h := codeAt_atom_subslice hreal (off := 4) (len := 7) (by decide)
    have hsplit : (slice.drop 4).take 7 = (slice.drop 4).take 3 ++ (slice.drop 7).take 4 := list_take_split slice 4 3 4
    have hop : (slice.drop 4).take 3 = [0x48#8, 0x8d#8, 0x3d#8] := by
      simpa [ofl_lockAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 4) (len := 3) (by decide)
    rw [hsplit, hop, hLBs] at h; exact h
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 11) (len := 5) (by decide)
    have hsplit : (slice.drop 11).take 5 = (slice.drop 11).take 1 ++ (slice.drop 12).take 4 := list_take_split slice 11 1 4
    have hop : (slice.drop 11).take 1 = [0xe8#8] := by
      simpa [ofl_lockAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 11) (len := 1) (by decide)
    rw [hsplit, hop, hCBs] at h; exact h
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x8d#8, 0x05#8, h0, h1, h2, h3] := by
    have h := codeAt_atom_subslice hreal (off := 16) (len := 7) (by decide)
    have hsplit : (slice.drop 16).take 7 = (slice.drop 16).take 3 ++ (slice.drop 19).take 4 := list_take_split slice 16 3 4
    have hop : (slice.drop 16).take 3 = [0x48#8, 0x8d#8, 0x05#8] := by
      simpa [ofl_lockAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 16) (len := 3) (by decide)
    rw [hsplit, hop, hHBs] at h; exact h
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 4) (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 27) (len := 1) (by decide) (by decide) (by decide)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  -- 0: sub rsp, 8
  let rf1 := (computeSub .Q64 rsp 8#64 false rb.rflags.df).2
  let rb1 := (rb.writeReg64 .rsp rsp1).setRFlags rf1
  have hs0 : X86.Reaches cfg base (X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) (by decide)
    simpa [rb1, rf1, rsp1, rsp] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 4: lea rdi, [rip + disp]
  let lockVarAddr := base + 11#64 + (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64
  let rb2 := rb1.writeReg64 .rdi lockVarAddr
  have hs1 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x48#8, 0x8d#8, 0x3d#8, l0, l1, l2, l3] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 11#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 4#64)
      (disp := (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, l0, l1, l2, l3]) (dst := .rdi) (rb := rb1)
      (hext _) (by simp) (by simp) (decode_lea_rdi_rip l0 l1 l2 l3)
    dsimp only [List.length_cons, List.length_nil] at h
    simpa [rb2, lockVarAddr, bv64_add_ofNat] using h
  refine step_bind hc4 hs1 (by sep_perm) ?_
  -- 11: call __lock
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hCall : X86.Reaches cfg (base + 11#64)
      (X86.codeAt (base + 11#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr lockAtomId⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp2 (base + 16#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 11#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := hr2
    rw [hsp, hCW, bv64_add_ofNat, hTgtLock] at h
    simpa [rb3, X86.retSlot] using h
  refine step_bind hc11 hCall (by sep_perm) ?_
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp2.toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le (by omega)
    omega
  have hLockRun := lock_noop_fnSpecAt (cfg := cfg) (pl := pl) hprog hLibcDef
    rb3 (base + 16#64) (cap - 8 - 8) hAlign2 (by exact hdf) (Nat.zero_le _)
  have hrsp3_eq : rb3.readReg64 .rsp = rsp2 := rfl
  rw [hrsp3_eq] at hLockRun
  dsimp only [lockNoopFnSpec] at hLockRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗ X86.ptsToUninit rsp1 8) hLockRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb4 : X86Regs, ⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ X86.regsOwn rb4 ∗
        X86.retSlot rsp2 (base + 16#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres4 => ?_
  have hrsp4 : rb4.readReg64 .rsp = rsp1 := by
    have h := hpres4.1; change rb4.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [rsp2, rsp1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine reclaim_pushed_slot (rsp := rsp1) (v := base + 16#64) (cap := cap - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr2]; sep_perm) ?_
  -- 16: lea rax, ofl_head(%rip)
  let rb5 := rb4.writeReg64 .rax (pl.atomAddr ofl_headAtomId)
  have hs5 : X86.Reaches cfg (base + 16#64)
      (X86.codeAt (base + 16#64) [0x48#8, 0x8d#8, 0x05#8, h0, h1, h2, h3] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 16#64)
      (disp := (X86.Obj.word32OfBytesLE [h0, h1, h2, h3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x05#8, h0, h1, h2, h3]) (dst := .rax) (rb := rb4)
      (hext _) (by simp) (by simp) (decode_lea_rax_rip h0 h1 h2 h3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hHW, bv64_add_ofNat, hTgtHead] at h; simpa [rb5] using h
  refine step_bind hc16 hs5 (by sep_perm) ?_
  -- 23: add rsp, 8
  let rf6 := (computeAdd .Q64 rsp1 8#64 false rb5.rflags.df).2
  let rb6 := (rb5.writeReg64 .rsp rsp).setRFlags rf6
  have hrspBack : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  have hs6 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 27#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 23#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    have hr5 : rb5.readReg64 .rsp = rsp1 := hrsp4
    dsimp only at h; rw [hr5, hrspBack] at h; simpa [rb6, rf6, bv64_add_ofNat] using h
  refine step_bind hc23 hs6 (by sep_perm) ?_
  refine join_uninit_slot (rsp := rsp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 27: ret
  let rb7 := rb6.writeReg64 .rsp (rsp + 8#64)
  have hs7 : X86.Reaches cfg (base + 27#64)
      (X86.codeAt (base + 27#64) [0xc3#8] ∗ X86.regsOwn rb6 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp retAddr) := by
    have hr6 : rb6.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 27#64) (retAddr := retAddr) (rb := rb6) (q := .full) (hext _)
    rw [hr6] at h; simpa [rb7, X86.retSlot] using h
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
      (step_with_code hc27 hs7))
  have hcal : ∀ rCal ∈ x86PreservedLocs, x86LocEnv rb4 rCal = x86LocEnv rb rCal := by
    intro loc hmem
    have h4 := hpres4.2.2 loc (by simpa [sysv6Cc, mkX86Cc] using hmem)
    rw [h4]
    simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hpres7 : SysvPreserved sysv6Cc rb rb7 := by
    refine sysvPreserved_of_same_calleeSaved rfl hpres4.2.1 ?_ ?_ ?_ ?_ ?_ ?_
    · have h := hcal (.gpr .rbx) (by simp [x86PreservedLocs]); injection h
    · have h := hcal (.gpr .rbp) (by simp [x86PreservedLocs]); injection h
    · have h := hcal (.gpr .r12) (by simp [x86PreservedLocs]); injection h
    · have h := hcal (.gpr .r13) (by simp [x86PreservedLocs]); injection h
    · have h := hcal (.gpr .r14) (by simp [x86PreservedLocs]); injection h
    · have h := hcal (.gpr .r15) (by simp [x86PreservedLocs]); injection h
  have hrets7 : readCallConvRets sysv6Cc rb7 = [.int .w64 (pl.atomAddr ofl_headAtomId)] := rfl
  refine finish_fnSpec_post
    (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (pl.atomAddr ofl_headAtomId)]⌝ ∗
      X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (Drop := X86.codeAt base slice)
    hpres7 ?_
  rw [hrets7]
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb7 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.emp ∗ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ∗ X86.codeAt base slice)) ?_
  refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_intro rfl))))))

/-- `__ofl_unlock()` loads `&ofl_lock` into `rdi` and tail-calls `__unlock`. -/
theorem ofl_unlock_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {q : Dfrac} {v : BitVec 32}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hUnlockAddr : pl.symAddr "__unlock" = pl.atomAddr unlockAtomId)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false) :
    FnSpecAt cfg (pl.atomAddr ofl_unlockAtomId)
      (CodeAtomLoaded ofl_unlockAtom pl ∗ CodeAtomLoaded unlockAtom pl)
      (oflUnlockFnSpec (pl.atomAddr ofl_ofl_lockAtomId) q v) := by
  intro rb retAddr cap halign hdf _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr ofl_unlockAtomId
  dsimp only [oflUnlockFnSpec]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜v.msb = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hmsb => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded ofl_unlockAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 12 := hb.1
  have hTgtLock : (base + BitVec.ofNat 64 7) + (X86.Obj.word32OfBytesLE slice 3).signExtend 64 =
      pl.atomAddr ofl_ofl_lockAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x3, kind := .pc32, target := .atom ofl_ofl_lockAtomId 0, addend := -4 })
      (by simp [ofl_unlockAtom]) (Or.inl rfl)
      (fun r1 hr1 => by simp [ofl_unlockAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      rfl 7
    dsimp only at h
    refine h.trans ?_
    change pl.atomAddr ofl_ofl_lockAtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  have hTgtUnlock : (base + BitVec.ofNat 64 12) + (X86.Obj.word32OfBytesLE slice 8).signExtend 64 =
      pl.atomAddr unlockAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x8, kind := .plt32, target := .sym "__unlock" false, addend := -4 })
      (by simp [ofl_unlockAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [ofl_unlockAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hUnlockDef 12
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "__unlock" + 0#64 = _
    rw [BitVec.add_zero, hUnlockAddr]
  obtain ⟨l0, l1, l2, l3, hLBs, hLW⟩ := slice_word32_take4 (slice := slice) (off := 3) (by omega)
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 8) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x8d#8, 0x3d#8, l0, l1, l2, l3] := by
    have h := codeAt_atom_subslice hreal (off := 0) (len := 7) (by decide)
    have hsplit : (slice.drop 0).take 7 = (slice.drop 0).take 3 ++ (slice.drop 3).take 4 := list_take_split slice 0 3 4
    have hop : (slice.drop 0).take 3 = [0x48#8, 0x8d#8, 0x3d#8] := by
      simpa [ofl_unlockAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0) (len := 3) (by decide)
    rw [hsplit, hop, hLBs, BitVec.add_zero] at h; exact h
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 7) (len := 5) (by decide)
    have hsplit : (slice.drop 7).take 5 = (slice.drop 7).take 1 ++ (slice.drop 8).take 4 := list_take_split slice 7 1 4
    have hop : (slice.drop 7).take 1 = [0xe9#8] := by
      simpa [ofl_unlockAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 7) (len := 1) (by decide)
    rw [hsplit, hop, hJBs] at h; exact h
  -- 0: lea rdi, ofl_lock(%rip)
  let rb1 := rb.writeReg64 .rdi (pl.atomAddr ofl_ofl_lockAtomId)
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x8d#8, 0x3d#8, l0, l1, l2, l3] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_lea_rip (cfg := cfg) (pc := base)
      (disp := (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, l0, l1, l2, l3]) (dst := .rdi) (rb := rb)
      (hext _) (by simp) (by simp) (decode_lea_rdi_rip l0 l1 l2 l3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hLW, hTgtLock] at h; simpa [rb1] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 7: jmp __unlock
  have hs1 : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = pl.atomAddr unlockAtomId⌝ ∗ X86.regsOwn rb1) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 7#64)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb1) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hJW, bv64_add_ofNat, hTgtUnlock] at h; exact h
  refine step_bind hc7 hs1 (by sep_perm) ?_
  have hUn := unlock_noop_fnSpecAt (cfg := cfg) (pl := pl) (l := pl.atomAddr ofl_ofl_lockAtomId)
    (q := q) (v := v) hprog rb1 retAddr cap halign hdf (Nat.zero_le _)
  have hrsp1_eq : rb1.readReg64 .rsp = rb.readReg64 .rsp := rfl
  rw [hrsp1_eq] at hUn
  dsimp only [unlockNoopFnSpec] at hUn
  rw [readCallConvArgs_sysv6] at hUn
  dsimp only [] at hUn
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hUn
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded unlockAtom pl ∗ X86.regsOwn rb1 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.ptsToU32 (pl.atomAddr ofl_ofl_lockAtomId) q v) ∗ X86.codeAt base slice)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    have hrdi1 : rb1.readReg64 .rdi = pl.atomAddr ofl_ofl_lockAtomId := rfl
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro (And.intro hrdi1 hmsb))) ?_
    sep_perm
  · refine X86.sepConj_mono_right _ ?_
    refine X86.sepExists_elim fun rb2 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb2)
    refine X86.pure_sepConj_elim_left fun hpres2 => ?_
    have hpres : SysvPreserved sysv6Cc rb rb2 := by
      refine sysvPreserved_of_same_calleeSaved hpres2.1 hpres2.2.1 ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hpres2.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
      · have h := hpres2.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
      · have h := hpres2.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
      · have h := hpres2.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
      · have h := hpres2.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
      · have h := hpres2.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro hpres)

/-- `close_file(NULL)` checks `rdi == 0` and returns immediately without touching memory. -/
theorem close_file_null_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr close_fileAtomId)
      (CodeAtomLoaded close_fileAtom pl) closeFileNullFnSpec := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr close_fileAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [closeFileNullFnSpec]
  rw [readCallConvArgs_sysv6]
  dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded close_fileAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x85#8, 0xff#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 3)
      (sub := [0x48#8, 0x85#8, 0xff#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x74#8, 0x4a#8] :=
    codeAt_atom_noReloc_eq hreal (off := 3) (len := 2) (by decide) (by decide) (by decide)
  have hc79 : X86.codeAt base slice ⊢ X86.codeAt (base + 79#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 79) (len := 1) (by decide) (by decide) (by decide)
  -- 0: testq %rdi, %rdi
  refine step_bind_exists_pure hc0 (step_test_reg64_self (cfg := cfg) (pc := base)
    (bs := [0x48#8, 0x85#8, 0xff#8]) (r := .rdi) (rb := rb) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb1 hag1 => ?_
  -- 3: je 0x4f
  have hje : evalCond .e rb1.rflags = true := by
    dsimp only [evalCond]; rw [agreeExcept_af_zf hag1]
    change ((rb.readReg64 .rdi &&& opSizeMask .Q64) == 0#64) = true
    rw [hrdi]; rfl
  have hs1 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0x74#8, 0x4a#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 79#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 3#64) (disp := 0x4a#64)
      (bs := [0x74#8, 0x4a#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    simpa [hje, bv64_add_ofNat] using h
  dsimp only [List.length_cons, List.length_nil]
  refine step_bind hc3 hs1 (by sep_perm) ?_
  -- 79: ret
  let rb2 := rb1.writeReg64 .rsp (rsp + 8#64)
  have hs2 : X86.Reaches cfg (base + 79#64)
      (X86.codeAt (base + 79#64) [0xc3#8] ∗ X86.regsOwn rb1 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp retAddr) := by
    have hr1 : rb1.readReg64 .rsp = rsp := agreeExcept_af_regs hag1 .rsp
    have h := step_ret (cfg := cfg) (pc := base + 79#64) (retAddr := retAddr) (rb := rb1) (q := .full) (hext _)
    rw [hr1] at h; simpa [rb2, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
      (step_with_code hc79 hs2))
  have hpres : SysvPreserved sysv6Cc rb rb2 := by
    refine sysvPreserved_of_same_calleeSaved rfl ((agreeExcept_af_df hag1).trans rfl) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide), agreeExcept_af_regs hag1]; rfl)
  exact finish_fnSpec_post
    (PostFn := fun _ => X86.emp)
    (Drop := X86.codeAt base slice ∗ tlsRes none ∗ x86V4Arch.ditInv .erased)
    hpres
    (by dsimp only [rsp, X86.retSlot]; sep_perm)

/-! ## 6. `libc_exit_fini` & `libc_start_init` (Empty Arrays + `GOTPCREL`) -/

private theorem bv64_sub_k_add_8 (x : BitVec 64) (k : Nat) :
    (x - BitVec.ofNat 64 (k + 8)) + 8#64 = x - BitVec.ofNat 64 k := by
  rw [← bv64_sub_sub_8, BitVec.sub_add_cancel]

private theorem stage_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {R Q F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc R (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq hpre (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame F hstep)) hcont

private theorem step_prologue_push_rbp_rbx_sub8 {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base rsp : BitVec 64} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrsp : rb.readReg64 .rsp = rsp)
    (hc0 : C ⊢ X86.codeAt base [0x55#8])
    (hc1 : C ⊢ X86.codeAt (base + 1#64) [0x53#8])
    (hc2 : C ⊢ X86.codeAt (base + 2#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8]) :
    let rb3 := ((rb.writeReg64 .rsp (rsp - 24#64)).setRFlags
      (computeSub .Q64 (rsp - 16#64) 8#64 false rb.rflags.df).2)
    X86.Reaches cfg base
      (C ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ C ∗ X86.regsOwn rb3 ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx)) := by
  intro rb3
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  let rb1 := rb.writeReg64 .rsp rsp1
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x55#8] ∗ X86.regsOwn rb ∗ X86.ptsToUninit rsp1 8)
      (fun pc' => ⌜pc' = base + 1#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [hrsp] at h; exact h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rsp rsp2
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x53#8] ∗ X86.regsOwn rb1 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 2#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 1#64) (bs := [0x53#8]) (src := .rbx) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb1.readReg64 .rsp - 8#64 = rsp2 := hr2
    have hrbx : rb1.readReg64 .rbx = rb.readReg64 .rbx := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hsp, hrbx, bv64_add_ofNat] at h; exact h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  have hs2 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 2#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb2) (hext _) (by decide) (by decide) rfl
    have hsp0 : rb2.readReg64 .rsp = rsp2 := rfl
    have hrb2_eq : (rb2.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp2 8#64 false rb2.rflags.df).2 = rb3 := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hsp0, hr3, hrb2_eq, bv64_add_ofNat] at h; exact h
  refine step_bind hc2 hs2 (by sep_perm) ?_
  exact X86.Reaches.mono_post (fun pc' => by sep_perm) (X86.Reaches.refl cfg (base + 6#64) _)

private theorem step_exit_fini_check_empty {cfg : RunCfg} {pl : LinkPlacement} {C : X86.SepProp}
    [X86.SepPersistent C] {base : BitVec 64} {rb3 : X86Regs}
    {s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hpl : MuslRustX86ExitPlacement pl)
    (hchk1 : checkGotWindow7 .gotpcrel (base + 9#64) (pl.codeTargetBase (.sym "__fini_array_end" true))
      (pl.gotSlot (.sym "__fini_array_end" true)) (-4) 0x48#8 0x8b#8 0x1d#8 s0 s1 s2 s3 s4 s5 s6 = true)
    (hchk2 : checkGotWindow7 .gotpcrel (base + 16#64) (pl.codeTargetBase (.sym "__fini_array_start" true))
      (pl.gotSlot (.sym "__fini_array_start" true)) (-4) 0x48#8 0x8b#8 0x2d#8 t0 t1 t2 t3 t4 t5 t6 = true)
    (hc6 : C ⊢ X86.codeAt (base + 6#64) [s0, s1, s2, s3, s4, s5, s6])
    (hc13 : C ⊢ X86.codeAt (base + 13#64) [t0, t1, t2, t3, t4, t5, t6])
    (hc20 : C ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x39#8, 0xeb#8])
    (hc23 : C ⊢ X86.codeAt (base + 23#64) [0x76#8, 0x0a#8]) :
    let rb6 := ((rb3.writeReg64 .rbx (pl.symAddr "__fini_array_end")).writeReg64 .rbp (pl.symAddr "__fini_array_start")).setRFlags
      (computeSub .Q64 (pl.symAddr "__fini_array_end") (pl.symAddr "__fini_array_start") false rb3.rflags.df).2
    X86.Reaches cfg (base + 6#64)
      (C ∗ GotSlotFrozen pl (.sym "__fini_array_end" true) ∗ GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
        X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 35#64⌝ ∗ C ∗ GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗ X86.regsOwn rb6) := by
  intro rb6
  let rEnd : RelocSite := { offset := 0x9, kind := .gotpcrel, target := .sym "__fini_array_end" true, addend := -4 }
  let rStart : RelocSite := { offset := 0x10, kind := .gotpcrel, target := .sym "__fini_array_start" true, addend := -4 }
  have hEndCode : pl.codeTargetBase rEnd.target = pl.symAddr "__fini_array_end" := by
    simp [rEnd, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.fini_array_end_def]
  let rb4 := rb3.writeReg64 .rbx (pl.symAddr "__fini_array_end")
  have hs3 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [s0, s1, s2, s3, s4, s5, s6] ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗ X86.regsOwn rb4) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 6) (r := rEnd)
      (a0 := 0x48#8) (a2 := 0x1d#8) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (dst := .rbx) (rb := rb3) (hext _) rfl hpl.fini_array_end_def rfl rfl (by decide) (by decide)
      decode_lea_rbx_rip decode_mov_rbx_rip decode_mov_rbx_imm32s hchk1
    rw [hEndCode] at h; exact h
  refine step_bind hc6 hs3 (by sep_perm) ?_
  have hStartCode : pl.codeTargetBase rStart.target = pl.symAddr "__fini_array_start" := by
    simp [rStart, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.fini_array_start_def]
  let rb5 := rb4.writeReg64 .rbp (pl.symAddr "__fini_array_start")
  have hs4 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [t0, t1, t2, t3, t4, t5, t6] ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true) ∗ X86.regsOwn rb5) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 13) (r := rStart)
      (a0 := 0x48#8) (a2 := 0x2d#8) (s0 := t0) (s1 := t1) (s2 := t2) (s3 := t3) (s4 := t4) (s5 := t5) (s6 := t6)
      (dst := .rbp) (rb := rb4) (hext _) rfl hpl.fini_array_start_def rfl rfl (by decide) (by decide)
      decode_lea_rbp_rip decode_mov_rbp_rip decode_mov_rbp_imm32s hchk2
    rw [hStartCode] at h; exact h
  refine step_bind hc13 hs4 (by sep_perm) ?_
  have hs5 : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0x48#8, 0x39#8, 0xeb#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 20#64)
      (bs := [0x48#8, 0x39#8, 0xeb#8]) (lhs := .rbx) (rhs := .rbp) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    have h5a : rb5.readReg64 .rbx = pl.symAddr "__fini_array_end" := rfl
    have h5b : rb5.readReg64 .rbp = pl.symAddr "__fini_array_start" := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h5a, h5b, bv64_add_ofNat] at h; exact h
  refine step_bind hc20 hs5 (by sep_perm) ?_
  have hjbe : evalCond .be rb6.rflags = true := by
    change evalCond .be (computeSub .Q64 (pl.symAddr "__fini_array_end") (pl.symAddr "__fini_array_start") false rb3.rflags.df).2 = true
    rw [evalCond_jbe_subFlags]; simp [hpl.fini_array_empty]
  have hs6 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x76#8, 0x0a#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 35#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 23#64) (disp := 0xa#64)
      (bs := [0x76#8, 0x0a#8]) (cc := .be) (rb := rb6) (hext _) (by decide) (by decide) rfl
    simp only [List.length_cons, List.length_nil, hjbe, ↓reduceIte, bv64_add_ofNat] at h; exact h
  refine step_bind hc23 hs6 (by sep_perm) ?_
  exact X86.Reaches.mono_post (fun pc' => by sep_perm) (X86.Reaches.refl cfg (base + 35#64) _)

private theorem step_exit_fini_epilogue {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base rsp tgt savedRbx savedRbp : BitVec 64} {rb6 : X86Regs}
    {j0 j1 j2 j3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrsp6 : rb6.readReg64 .rsp = rsp - 24#64)
    (hTgt : (base + 48#64) + (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64 = tgt)
    (hc35 : C ⊢ X86.codeAt (base + 35#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc39 : C ⊢ X86.codeAt (base + 39#64) [0x31#8, 0xc0#8])
    (hc41 : C ⊢ X86.codeAt (base + 41#64) [0x5b#8])
    (hc42 : C ⊢ X86.codeAt (base + 42#64) [0x5d#8])
    (hc43 : C ⊢ X86.codeAt (base + 43#64) [0xe9#8, j0, j1, j2, j3]) :
    X86.Reaches cfg (base + 35#64)
      (C ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp)
      (fun pc' => ⌜pc' = tgt⌝ ∗
        (∃ₛ rb10 : X86Regs,
          ⌜rb10.readReg64 .rsp = rsp ∧ rb10.rflags.df = rb6.rflags.df ∧
           rb10.readReg64 .rbx = savedRbx ∧ rb10.readReg64 .rbp = savedRbp ∧
           rb10.readReg64 .r12 = rb6.readReg64 .r12 ∧ rb10.readReg64 .r13 = rb6.readReg64 .r13 ∧
           rb10.readReg64 .r14 = rb6.readReg64 .r14 ∧ rb10.readReg64 .r15 = rb6.readReg64 .r15⌝ ∗
          X86.regsOwn rb10) ∗
        C ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp) := by
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hrsp32 : rsp3 + 8#64 = rsp2 := bv64_sub_k_add_8 rsp 16
  have hrsp21 : rsp2 + 8#64 = rsp1 := bv64_sub_k_add_8 rsp 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb7 := (rb6.writeReg64 .rsp rsp2).setRFlags (computeAdd .Q64 rsp3 8#64 false rb6.rflags.df).2
  have hs7 : X86.Reaches cfg (base + 35#64)
      (X86.codeAt (base + 35#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 39#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 35#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb6) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hrsp6, hrsp32, bv64_add_ofNat] at h; exact h
  refine step_bind hc35 hs7 (by sep_perm) ?_
  refine step_bind_exists_pure hc39 (step_xor_reg32_self (cfg := cfg) (pc := base + 39#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb7) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb8 hag8 => ?_
  have hr8sp : rb8.readReg64 .rsp = rsp2 := by rw [agreeExcept_af_regs hag8]; rfl
  let rb9 := (rb8.writeReg64 .rsp rsp1).writeReg64 .rbx savedRbx
  have hs9 : X86.Reaches cfg (base + 41#64)
      (X86.codeAt (base + 41#64) [0x5b#8] ∗ X86.regsOwn rb8 ∗ X86.ptsToU64 rsp2 .full savedRbx)
      (fun pc' => ⌜pc' = base + 42#64⌝ ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 rsp2 .full savedRbx) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 41#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb8)
      (q := .full) (v := savedRbx) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr8sp, hrsp21, bv64_add_ofNat] at h; exact h
  rw [bv64_add_ofNat]
  refine step_bind hc41 hs9 (by sep_perm) ?_
  let rb10 := (rb9.writeReg64 .rsp rsp).writeReg64 .rbp savedRbp
  have hs10 : X86.Reaches cfg (base + 42#64)
      (X86.codeAt (base + 42#64) [0x5d#8] ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 rsp1 .full savedRbp)
      (fun pc' => ⌜pc' = base + 43#64⌝ ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 rsp1 .full savedRbp) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 42#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb9)
      (q := .full) (v := savedRbp) (hext _) (by decide) (by decide) rfl
    have hr9 : rb9.readReg64 .rsp = rsp1 := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr9, hrsp10, bv64_add_ofNat] at h; exact h
  refine step_bind hc42 hs10 (by sep_perm) ?_
  have hs11 : X86.Reaches cfg (base + 43#64)
      (X86.codeAt (base + 43#64) [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = tgt⌝ ∗ X86.regsOwn rb10) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 43#64)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb10) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt] at h; exact h
  refine step_bind hc43 hs11 (by sep_perm) ?_
  have hdf10 : rb10.rflags.df = rb6.rflags.df := by
    change rb8.rflags.df = rb6.rflags.df; rw [agreeExcept_af_df hag8]; rfl
  have hr12_10 : rb10.readReg64 .r12 = rb6.readReg64 .r12 := by
    change rb8.readReg64 .r12 = rb6.readReg64 .r12; rw [agreeExcept_af_regs hag8]; rfl
  have hr13_10 : rb10.readReg64 .r13 = rb6.readReg64 .r13 := by
    change rb8.readReg64 .r13 = rb6.readReg64 .r13; rw [agreeExcept_af_regs hag8]; rfl
  have hr14_10 : rb10.readReg64 .r14 = rb6.readReg64 .r14 := by
    change rb8.readReg64 .r14 = rb6.readReg64 .r14; rw [agreeExcept_af_regs hag8]; rfl
  have hr15_10 : rb10.readReg64 .r15 = rb6.readReg64 .r15 := by
    change rb8.readReg64 .r15 = rb6.readReg64 .r15; rw [agreeExcept_af_regs hag8]; rfl
  have hcond : rb10.readReg64 .rsp = rsp ∧ rb10.rflags.df = rb6.rflags.df ∧
      rb10.readReg64 .rbx = savedRbx ∧ rb10.readReg64 .rbp = savedRbp ∧
      rb10.readReg64 .r12 = rb6.readReg64 .r12 ∧ rb10.readReg64 .r13 = rb6.readReg64 .r13 ∧
      rb10.readReg64 .r14 = rb6.readReg64 .r14 ∧ rb10.readReg64 .r15 = rb6.readReg64 .r15 :=
    ⟨rfl, hdf10, rfl, rfl, hr12_10, hr13_10, hr14_10, hr15_10⟩
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg tgt _)
  let Pex : X86Regs → X86.SepProp := fun rb10 =>
    ⌜rb10.readReg64 .rsp = rsp ∧ rb10.rflags.df = rb6.rflags.df ∧
     rb10.readReg64 .rbx = savedRbx ∧ rb10.readReg64 .rbp = savedRbp ∧
     rb10.readReg64 .r12 = rb6.readReg64 .r12 ∧ rb10.readReg64 .r13 = rb6.readReg64 .r13 ∧
     rb10.readReg64 .r14 = rb6.readReg64 .r14 ∧ rb10.readReg64 .r15 = rb6.readReg64 .r15⌝ ∗
    X86.regsOwn rb10
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb10 ∗ (⌜pc' = tgt⌝ ∗ C ∗ X86.ptsToU64 rsp2 .full savedRbx ∗
        X86.ptsToU64 rsp1 .full savedRbp))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hcond X86.Entails.rfl)
      (X86.sepExists_intro Pex rb10))) ?_
  sep_perm

/-- `libc_exit_fini` on an empty `.fini_array` (`__fini_array_end ≤ __fini_array_start`):
    handles unrelaxed GOT loads and linker relaxations, then tail-calls `_fini`
    (`crti_fini_s4Atom` + `crtn_fini_s4Atom`). -/
theorem libc_exit_fini_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86ExitPlacement pl) :
    FnSpecAt cfg (pl.atomAddr libc_exit_finiAtomId)
      (CodeAtomLoaded libc_exit_finiAtom pl ∗
        CodeAtomLoaded crti_fini_s4Atom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true))
      (dummyFnSpec 32) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_exit_finiAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [dummyFnSpec] at hcap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_exit_finiAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 48 := hb.1
  have hrealBytes : codeAtomRealizesBytes pl base 0 libc_exit_finiAtom.bytes slice
      (sortRelocsByOffset libc_exit_finiAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  let rEnd : RelocSite := { offset := 0x9, kind := .gotpcrel, target := .sym "__fini_array_end" true, addend := -4 }
  let rStart : RelocSite := { offset := 0x10, kind := .gotpcrel, target := .sym "__fini_array_start" true, addend := -4 }
  have hG1 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rEnd) (by decide) rfl
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, hta1, hts1, hchk1⟩ := hG1
  have ha1Eq : [a0, a1, a2] = [0x48#8, 0x8b#8, 0x1d#8] := hta1.symm
  rcases List.cons.inj ha1Eq with ⟨rfl, ha1Eq'⟩; rcases List.cons.inj ha1Eq' with ⟨rfl, ha1Eq''⟩
  rcases List.cons.inj ha1Eq'' with ⟨rfl, _⟩
  have hG2 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rStart) (by decide) rfl
  obtain ⟨b0, b1, b2, t0, t1, t2, t3, t4, t5, t6, hta2, hts2, hchk2⟩ := hG2
  have ha2Eq : [b0, b1, b2] = [0x48#8, 0x8b#8, 0x2d#8] := hta2.symm
  rcases List.cons.inj ha2Eq with ⟨rfl, ha2Eq'⟩; rcases List.cons.inj ha2Eq' with ⟨rfl, ha2Eq''⟩
  rcases List.cons.inj ha2Eq'' with ⟨rfl, _⟩
  have hTgtFini : (base + BitVec.ofNat 64 48) + (X86.Obj.word32OfBytesLE slice 44).signExtend 64 =
      pl.atomAddr crti_fini_s4AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2c, kind := .plt32, target := .sym "_fini" true, addend := -4 })
      (by simp [libc_exit_finiAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_exit_finiAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.fini_def 48
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "_fini" + 0#64 = _
    rw [BitVec.add_zero, hpl.fini_addr]
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 44) (by omega)
  rw [← hJW] at hTgtFini
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc1 := codeAt_atom_noReloc_eq hreal (off := 1) (len := 1) (sub := [0x53#8]) rfl (by decide) rfl
  have hc2 := codeAt_atom_noReloc_eq hreal (off := 2) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) rfl (by decide) rfl
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [s0, s1, s2, s3, s4, s5, s6] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 7) (by decide)
    rw [show (slice.drop 6).take 7 = [s0, s1, s2, s3, s4, s5, s6] from hts1] at h; exact h
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [t0, t1, t2, t3, t4, t5, t6] := by
    have h := codeAt_atom_subslice hreal (off := 13) (len := 7) (by decide)
    rw [show (slice.drop 13).take 7 = [t0, t1, t2, t3, t4, t5, t6] from hts2] at h; exact h
  have hc20 := codeAt_atom_noReloc_eq hreal (off := 20) (len := 3) (sub := [0x48#8, 0x39#8, 0xeb#8]) rfl (by decide) rfl
  have hc23 := codeAt_atom_noReloc_eq hreal (off := 23) (len := 2) (sub := [0x76#8, 0x0a#8]) rfl (by decide) rfl
  have hc35 := codeAt_atom_noReloc_eq hreal (off := 35) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) rfl (by decide) rfl
  have hc39 := codeAt_atom_noReloc_eq hreal (off := 39) (len := 2) (sub := [0x31#8, 0xc0#8]) rfl (by decide) rfl
  have hc41 := codeAt_atom_noReloc_eq hreal (off := 41) (len := 1) (sub := [0x5b#8]) rfl (by decide) rfl
  have hc42 := codeAt_atom_noReloc_eq hreal (off := 42) (len := 1) (sub := [0x5d#8]) rfl (by decide) rfl
  have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 43) (len := 5) (by decide)
    have hsplit : (slice.drop 43).take 5 = (slice.drop 43).take 1 ++ (slice.drop 44).take 4 := list_take_split slice 43 1 4
    have hop : (slice.drop 43).take 1 = [0xe9#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 43) (len := 1) rfl
    rw [hsplit, hop, hJBs] at h; exact h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  rw [hr2, hr3]
  -- Stage 1: prologue (0..6)
  refine stage_bind (step_prologue_push_rbp_rbx_sub8 (C := X86.codeAt base slice) (rb := rb) hext rfl hc0 hc1 hc2) (by dsimp only [rsp2]; sep_perm) ?_
  -- Stage 2: GOT loads + cmp + jbe (6..35)
  let rb3 := (rb.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp2 8#64 false rb.rflags.df).2
  refine stage_bind (step_exit_fini_check_empty (C := X86.codeAt base slice) (rb3 := rb3) hext hpl hchk1 hchk2 hc6 hc13 hc20 hc23) (by sep_perm) ?_
  -- Stage 3: epilogue + tail jmp _fini (35..48)
  let rb6 := ((rb3.writeReg64 .rbx (pl.symAddr "__fini_array_end")).writeReg64 .rbp (pl.symAddr "__fini_array_start")).setRFlags
    (computeSub .Q64 (pl.symAddr "__fini_array_end") (pl.symAddr "__fini_array_start") false rb3.rflags.df).2
  refine stage_bind (step_exit_fini_epilogue (C := X86.codeAt base slice) (rb6 := rb6) (rsp := rsp)
    (savedRbx := rb.readReg64 .rbx) (savedRbp := rb.readReg64 .rbp) hext rfl hTgtFini hc35 hc39 hc41 hc42 hc43) (by sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hrsp10, hdf10, hrbx10, hrbp10, hr12_10, hr13_10, hr14_10, hr15_10⟩ => ?_
  refine join_uninit_slot (rsp := rsp2) (cap := cap - 8 - 8) (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .rbx) (cap := cap - 8) (by omega) (by omega)
    (by rw [hr2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  have hFiniRun := crti_fini_fnSpecAt (cfg := cfg) (pl := pl) hprog hpl.crtn_fini_adj 8 (Nat.le_refl _)
    rb10 retAddr cap (by rw [hrsp10]; exact halign) (by rw [hdf10]; exact hdf) (by change 8 ≤ _; omega)
  rw [hrsp10] at hFiniRun
  dsimp only [dummyFnSpec] at hFiniRun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hFiniRun
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ (((CodeAtomLoaded crti_fini_s4Atom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl) ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ X86.emp) ∗
          (X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
           GotSlotFrozen pl (.sym "__fini_array_start" true)))) ?_
    exact X86.sepConj_elim_left _ _
  · refine X86.sepConj_mono_right _ ?_
    refine X86.sepExists_elim fun rb11 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb11)
    refine X86.pure_sepConj_elim_left fun hpres11 => ?_
    have hpres : SysvPreserved sysv6Cc rb rb11 := by
      refine sysvPreserved_of_same_calleeSaved (by rw [hpres11.1, hrsp10]) (by rw [hpres11.2.1, hdf10]; rfl) ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hpres11.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb11.readReg64 .rbx = rb10.readReg64 .rbx := by injection h
        rw [h', hrbx10]
      · have h := hpres11.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb11.readReg64 .rbp = rb10.readReg64 .rbp := by injection h
        rw [h', hrbp10]
      · have h := hpres11.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb11.readReg64 .r12 = rb10.readReg64 .r12 := by injection h
        rw [h', hr12_10]; rfl
      · have h := hpres11.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb11.readReg64 .r13 = rb10.readReg64 .r13 := by injection h
        rw [h', hr13_10]; rfl
      · have h := hpres11.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb11.readReg64 .r14 = rb10.readReg64 .r14 := by injection h
        rw [h', hr14_10]; rfl
      · have h := hpres11.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb11.readReg64 .r15 = rb10.readReg64 .r15 := by injection h
        rw [h', hr15_10]; rfl
    exact X86.pure_sepConj_intro_left hpres X86.Entails.rfl

private theorem step_start_init_check_empty {cfg : RunCfg} {pl : LinkPlacement} {C : X86.SepProp}
    [X86.SepPersistent C] {base : BitVec 64} {rb5 : X86Regs}
    {s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hpl : MuslRustX86CrtPlacement pl)
    (hchk1 : checkGotWindow7 .gotpcrel (base + 14#64) (pl.codeTargetBase (.sym "__init_array_start" true))
      (pl.gotSlot (.sym "__init_array_start" true)) (-4) 0x48#8 0x8b#8 0x1d#8 s0 s1 s2 s3 s4 s5 s6 = true)
    (hchk2 : checkGotWindow7 .gotpcrel (base + 21#64) (pl.codeTargetBase (.sym "__init_array_end" true))
      (pl.gotSlot (.sym "__init_array_end" true)) (-4) 0x48#8 0x8b#8 0x2d#8 t0 t1 t2 t3 t4 t5 t6 = true)
    (hc11 : C ⊢ X86.codeAt (base + 11#64) [s0, s1, s2, s3, s4, s5, s6])
    (hc18 : C ⊢ X86.codeAt (base + 18#64) [t0, t1, t2, t3, t4, t5, t6])
    (hc25 : C ⊢ X86.codeAt (base + 25#64) [0x48#8, 0x39#8, 0xeb#8])
    (hc28 : C ⊢ X86.codeAt (base + 28#64) [0x73#8, 0x08#8]) :
    let rb8 := ((rb5.writeReg64 .rbx (pl.symAddr "__init_array_start")).writeReg64 .rbp (pl.symAddr "__init_array_end")).setRFlags
      (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb5.rflags.df).2
    X86.Reaches cfg (base + 11#64)
      (C ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗ GotSlotFrozen pl (.sym "__init_array_end" true) ∗
        X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 38#64⌝ ∗ C ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗ X86.regsOwn rb8) := by
  intro rb8
  let rStart : RelocSite := { offset := 0xe, kind := .gotpcrel, target := .sym "__init_array_start" true, addend := -4 }
  let rEnd : RelocSite := { offset := 0x15, kind := .gotpcrel, target := .sym "__init_array_end" true, addend := -4 }
  have hStartCode : pl.codeTargetBase rStart.target = pl.symAddr "__init_array_start" := by
    simp [rStart, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.init_array_start_def]
  let rb6 := rb5.writeReg64 .rbx (pl.symAddr "__init_array_start")
  have hs5 : X86.Reaches cfg (base + 11#64)
      (X86.codeAt (base + 11#64) [s0, s1, s2, s3, s4, s5, s6] ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 18#64⌝ ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗ X86.regsOwn rb6) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 11) (r := rStart)
      (a0 := 0x48#8) (a2 := 0x1d#8) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (dst := .rbx) (rb := rb5) (hext _) rfl hpl.init_array_start_def rfl rfl (by decide) (by decide)
      decode_lea_rbx_rip decode_mov_rbx_rip decode_mov_rbx_imm32s hchk1
    rw [hStartCode] at h; exact h
  refine step_bind hc11 hs5 (by sep_perm) ?_
  have hEndCode : pl.codeTargetBase rEnd.target = pl.symAddr "__init_array_end" := by
    simp [rEnd, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.init_array_end_def]
  let rb7 := rb6.writeReg64 .rbp (pl.symAddr "__init_array_end")
  have hs6 : X86.Reaches cfg (base + 18#64)
      (X86.codeAt (base + 18#64) [t0, t1, t2, t3, t4, t5, t6] ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 25#64⌝ ∗
        GotSlotFrozen pl (.sym "__init_array_end" true) ∗ X86.regsOwn rb7) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 18) (r := rEnd)
      (a0 := 0x48#8) (a2 := 0x2d#8) (s0 := t0) (s1 := t1) (s2 := t2) (s3 := t3) (s4 := t4) (s5 := t5) (s6 := t6)
      (dst := .rbp) (rb := rb6) (hext _) rfl hpl.init_array_end_def rfl rfl (by decide) (by decide)
      decode_lea_rbp_rip decode_mov_rbp_rip decode_mov_rbp_imm32s hchk2
    rw [hEndCode] at h; exact h
  refine step_bind hc18 hs6 (by sep_perm) ?_
  have hs7 : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0x48#8, 0x39#8, 0xeb#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 28#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 25#64)
      (bs := [0x48#8, 0x39#8, 0xeb#8]) (lhs := .rbx) (rhs := .rbp) (rb := rb7)
      (hext _) (by decide) (by decide) rfl
    have h7a : rb7.readReg64 .rbx = pl.symAddr "__init_array_start" := rfl
    have h7b : rb7.readReg64 .rbp = pl.symAddr "__init_array_end" := rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [h7a, h7b, bv64_add_ofNat] at h; exact h
  refine step_bind hc25 hs7 (by sep_perm) ?_
  have hjae : evalCond .ae rb8.rflags = true := by
    change evalCond .ae (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb5.rflags.df).2 = true
    rw [evalCond_jae_subFlags]; simp [hpl.init_array_empty]
  have hs8 : X86.Reaches cfg (base + 28#64)
      (X86.codeAt (base + 28#64) [0x73#8, 0x08#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 38#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 28#64) (disp := 8#64)
      (bs := [0x73#8, 0x08#8]) (cc := .ae) (rb := rb8) (hext _) (by decide) (by decide) rfl
    simp only [List.length_cons, List.length_nil, hjae, ↓reduceIte, bv64_add_ofNat] at h; exact h
  refine step_bind hc28 hs8 (by sep_perm) ?_
  exact X86.Reaches.mono_post (fun pc' => by sep_perm) (X86.Reaches.refl cfg (base + 38#64) _)

private theorem step_start_init_epilogue_pops {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base rsp savedRbx savedRbp : BitVec 64} {rb8 : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrsp8 : rb8.readReg64 .rsp = rsp - 24#64)
    (hc38 : C ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc42 : C ⊢ X86.codeAt (base + 42#64) [0x5b#8])
    (hc43 : C ⊢ X86.codeAt (base + 43#64) [0x5d#8]) :
    X86.Reaches cfg (base + 38#64)
      (C ∗ X86.regsOwn rb8 ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp)
      (fun pc' => ⌜pc' = base + 44#64⌝ ∗
        (∃ₛ rb11 : X86Regs,
          ⌜rb11.readReg64 .rsp = rsp ∧ rb11.rflags.df = rb8.rflags.df ∧
           rb11.readReg64 .rbx = savedRbx ∧ rb11.readReg64 .rbp = savedRbp ∧
           rb11.readReg64 .r12 = rb8.readReg64 .r12 ∧ rb11.readReg64 .r13 = rb8.readReg64 .r13 ∧
           rb11.readReg64 .r14 = rb8.readReg64 .r14 ∧ rb11.readReg64 .r15 = rb8.readReg64 .r15⌝ ∗
          X86.regsOwn rb11) ∗
        C ∗ X86.ptsToU64 (rsp - 16#64) .full savedRbx ∗
        X86.ptsToU64 (rsp - 8#64) .full savedRbp) := by
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have hrsp32 : rsp3 + 8#64 = rsp2 := bv64_sub_k_add_8 rsp 16
  have hrsp21 : rsp2 + 8#64 = rsp1 := bv64_sub_k_add_8 rsp 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb9 := (rb8.writeReg64 .rsp rsp2).setRFlags (computeAdd .Q64 rsp3 8#64 false rb8.rflags.df).2
  have hs9 : X86.Reaches cfg (base + 38#64)
      (X86.codeAt (base + 38#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 42#64⌝ ∗ X86.regsOwn rb9) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 38#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb8) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hrsp8, hrsp32, bv64_add_ofNat] at h; exact h
  refine step_bind hc38 hs9 (by sep_perm) ?_
  let rb10 := (rb9.writeReg64 .rsp rsp1).writeReg64 .rbx savedRbx
  have hs10 : X86.Reaches cfg (base + 42#64)
      (X86.codeAt (base + 42#64) [0x5b#8] ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 rsp2 .full savedRbx)
      (fun pc' => ⌜pc' = base + 43#64⌝ ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 rsp2 .full savedRbx) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 42#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb9)
      (q := .full) (v := savedRbx) (hext _) (by decide) (by decide) rfl
    have hr9 : rb9.readReg64 .rsp = rsp2 := by
      simp only [rb9, readReg64_setRFlags, readReg64_writeReg64_self]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr9, hrsp21, bv64_add_ofNat] at h; exact h
  refine step_bind hc42 hs10 (by sep_perm) ?_
  let rb11 := (rb10.writeReg64 .rsp rsp).writeReg64 .rbp savedRbp
  have hs11 : X86.Reaches cfg (base + 43#64)
      (X86.codeAt (base + 43#64) [0x5d#8] ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 rsp1 .full savedRbp)
      (fun pc' => ⌜pc' = base + 44#64⌝ ∗ X86.regsOwn rb11 ∗ X86.ptsToU64 rsp1 .full savedRbp) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 43#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb10)
      (q := .full) (v := savedRbp) (hext _) (by decide) (by decide) rfl
    have hr10 : rb10.readReg64 .rsp = rsp1 := by
      simp only [rb10, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr10, hrsp10, bv64_add_ofNat] at h; exact h
  refine step_bind hc43 hs11 (by sep_perm) ?_
  have hcond : rb11.readReg64 .rsp = rsp ∧ rb11.rflags.df = rb8.rflags.df ∧
      rb11.readReg64 .rbx = savedRbx ∧ rb11.readReg64 .rbp = savedRbp ∧
      rb11.readReg64 .r12 = rb8.readReg64 .r12 ∧ rb11.readReg64 .r13 = rb8.readReg64 .r13 ∧
      rb11.readReg64 .r14 = rb8.readReg64 .r14 ∧ rb11.readReg64 .r15 = rb8.readReg64 .r15 := by
    simp only [rb11, rb10, rb9, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
      readReg64_setRFlags, rflags_writeReg64_lv, rflags_setRFlags_lv, computeAdd_df_lv,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self]
  let Pex : X86Regs → X86.SepProp := fun rb11 =>
    ⌜rb11.readReg64 .rsp = rsp ∧ rb11.rflags.df = rb8.rflags.df ∧
     rb11.readReg64 .rbx = savedRbx ∧ rb11.readReg64 .rbp = savedRbp ∧
     rb11.readReg64 .r12 = rb8.readReg64 .r12 ∧ rb11.readReg64 .r13 = rb8.readReg64 .r13 ∧
     rb11.readReg64 .r14 = rb8.readReg64 .r14 ∧ rb11.readReg64 .r15 = rb8.readReg64 .r15⌝ ∗
    X86.regsOwn rb11
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg (base + 44#64) _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb11 ∗ (⌜pc' = base + 44#64⌝ ∗ C ∗ X86.ptsToU64 rsp2 .full savedRbx ∗
        X86.ptsToU64 rsp1 .full savedRbp))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hcond X86.Entails.rfl) (X86.sepExists_intro Pex rb11))) ?_
  sep_perm

/-- `libc_start_init` on an empty `.init_array` (`__init_array_end ≤ __init_array_start`):
    calls `_init` (`crti_init_s3Atom` + `crtn_init_s3Atom`), checks the empty array via
    `GOTPCREL`, and returns. -/
theorem libc_start_init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86CrtPlacement pl) :
    FnSpecAt cfg (pl.atomAddr libc_start_initAtomId)
      (CodeAtomLoaded libc_start_initAtom pl ∗
        CodeAtomLoaded crti_init_s3Atom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true))
      (dummyFnSpec 40) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_start_initAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [dummyFnSpec] at hcap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_initAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 45 := hb.1
  have hrealBytes : codeAtomRealizesBytes pl base 0 libc_start_initAtom.bytes slice
      (sortRelocsByOffset libc_start_initAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hTgtInit : (base + BitVec.ofNat 64 11) + (X86.Obj.word32OfBytesLE slice 7).signExtend 64 =
      pl.atomAddr crti_init_s3AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x7, kind := .plt32, target := .sym "_init" true, addend := -4 })
      (by simp [libc_start_initAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_initAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.init_def 11
    dsimp only at h
    refine h.trans ?_
    change pl.symAddr "_init" + 0#64 = _
    rw [BitVec.add_zero, hpl.init_addr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 7) (by omega)
  let rStart : RelocSite := { offset := 0xe, kind := .gotpcrel, target := .sym "__init_array_start" true, addend := -4 }
  let rEnd : RelocSite := { offset := 0x15, kind := .gotpcrel, target := .sym "__init_array_end" true, addend := -4 }
  have hG1 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rStart) (by decide) rfl
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, hta1, hts1, hchk1⟩ := hG1
  have ha1Eq : [a0, a1, a2] = [0x48#8, 0x8b#8, 0x1d#8] := hta1.symm
  rcases List.cons.inj ha1Eq with ⟨rfl, ha1Eq'⟩; rcases List.cons.inj ha1Eq' with ⟨rfl, ha1Eq''⟩
  rcases List.cons.inj ha1Eq'' with ⟨rfl, _⟩
  have hG2 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rEnd) (by decide) rfl
  obtain ⟨b0, b1, b2, t0, t1, t2, t3, t4, t5, t6, hta2, hts2, hchk2⟩ := hG2
  have ha2Eq : [b0, b1, b2] = [0x48#8, 0x8b#8, 0x2d#8] := hta2.symm
  rcases List.cons.inj ha2Eq with ⟨rfl, ha2Eq'⟩; rcases List.cons.inj ha2Eq' with ⟨rfl, ha2Eq''⟩
  rcases List.cons.inj ha2Eq'' with ⟨rfl, _⟩
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc1 := codeAt_atom_noReloc_eq hreal (off := 1) (len := 1) (sub := [0x53#8]) rfl (by decide) rfl
  have hc2 := codeAt_atom_noReloc_eq hreal (off := 2) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) rfl (by decide) rfl
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 5) (by decide)
    have hsplit : (slice.drop 6).take 5 = (slice.drop 6).take 1 ++ (slice.drop 7).take 4 := list_take_split slice 6 1 4
    have hop : (slice.drop 6).take 1 = [0xe8#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 1) rfl
    rw [hsplit, hop, hCBs] at h; exact h
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [s0, s1, s2, s3, s4, s5, s6] := by
    have h := codeAt_atom_subslice hreal (off := 11) (len := 7) (by decide)
    rw [show (slice.drop 11).take 7 = [s0, s1, s2, s3, s4, s5, s6] from hts1] at h; exact h
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [t0, t1, t2, t3, t4, t5, t6] := by
    have h := codeAt_atom_subslice hreal (off := 18) (len := 7) (by decide)
    rw [show (slice.drop 18).take 7 = [t0, t1, t2, t3, t4, t5, t6] from hts2] at h; exact h
  have hc25 := codeAt_atom_noReloc_eq hreal (off := 25) (len := 3) (sub := [0x48#8, 0x39#8, 0xeb#8]) rfl (by decide) rfl
  have hc28 := codeAt_atom_noReloc_eq hreal (off := 28) (len := 2) (sub := [0x73#8, 0x08#8]) rfl (by decide) rfl
  have hc38 := codeAt_atom_noReloc_eq hreal (off := 38) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) rfl (by decide) rfl
  have hc42 := codeAt_atom_noReloc_eq hreal (off := 42) (len := 1) (sub := [0x5b#8]) rfl (by decide) rfl
  have hc43 := codeAt_atom_noReloc_eq hreal (off := 43) (len := 1) (sub := [0x5d#8]) rfl (by decide) rfl
  have hc44 := codeAt_atom_noReloc_eq hreal (off := 44) (len := 1) (sub := [0xc3#8]) rfl (by decide) rfl
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  rw [hr2, hr3, hr4]
  -- Stage 1: prologue (0..6)
  refine stage_bind (step_prologue_push_rbp_rbx_sub8 (C := X86.codeAt base slice) (rb := rb) hext rfl hc0 hc1 hc2) (by dsimp only [rsp2]; sep_perm) ?_
  -- 6: call _init
  let rb3 := (rb.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp2 8#64 false rb.rflags.df).2
  let rb4 := rb3.writeReg64 .rsp rsp4
  have hCall : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr crti_init_s3AtomId⌝ ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp4 (base + 11#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 6#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb3) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb3.readReg64 .rsp - 8#64 = rsp4 := hr4
    rw [hsp, hCW, bv64_add_ofNat, hTgtInit] at h; exact h
  refine step_bind hc6 hCall (by sep_perm) ?_
  have hAlign4 : X86.rspAlignedEntry rsp4 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp4.toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le (by omega)
    omega
  have hInitRun := crti_init_fnSpecAt (cfg := cfg) (pl := pl) hprog hpl.crtn_init_adj 8 (Nat.le_refl _)
    rb4 (base + 11#64) (cap - 8 - 8 - 8 - 8) hAlign4 (by exact hdf) (by change 8 ≤ _; omega)
  have hrsp4_eq : rb4.readReg64 .rsp = rsp4 := rfl
  rw [hrsp4_eq] at hInitRun
  dsimp only [dummyFnSpec] at hInitRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
      GotSlotFrozen pl (.sym "__init_array_end" true) ∗ X86.retSlot rsp retAddr ∗
      X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx) ∗
      X86.ptsToUninit rsp3 8) hInitRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb5 : X86Regs, ⌜SysvPreserved sysv6Cc rb4 rb5⌝ ∗ X86.regsOwn rb5 ∗
        X86.retSlot rsp4 (base + 11#64) ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ X86.emp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb5 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb4 rb5⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres5 => ?_
  have hrsp5 : rb5.readReg64 .rsp = rsp3 := by
    have h := hpres5.1; change rb5.readReg64 .rsp = rsp4 + 8#64 at h
    rw [h]; exact bv64_sub_k_add_8 rsp 24
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 11#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr4]; sep_perm) ?_
  -- Stage 2: GOT loads + cmp + jae (11..38)
  refine stage_bind (step_start_init_check_empty (C := X86.codeAt base slice) (rb5 := rb5) hext hpl hchk1 hchk2 hc11 hc18 hc25 hc28) (by sep_perm) ?_
  -- Stage 3: epilogue (38..44)
  let rb8 := ((rb5.writeReg64 .rbx (pl.symAddr "__init_array_start")).writeReg64 .rbp (pl.symAddr "__init_array_end")).setRFlags
    (computeSub .Q64 (pl.symAddr "__init_array_start") (pl.symAddr "__init_array_end") false rb5.rflags.df).2
  refine stage_bind (step_start_init_epilogue_pops (C := X86.codeAt base slice) (rb8 := rb8) (rsp := rsp)
    (savedRbx := rb.readReg64 .rbx) (savedRbp := rb.readReg64 .rbp) hext hrsp5 hc38 hc42 hc43) (by dsimp only [rsp1, rsp2]; sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb11 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr11sp, hr11df, hr11bx, hr11bp, hr11r12, hr11r13, hr11r14, hr11r15⟩ => ?_
  refine join_uninit_slot (rsp := rsp2) (cap := cap - 8 - 8) (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .rbx) (cap := cap - 8) (by omega) (by omega)
    (by rw [hr2]; dsimp only [rsp2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) (by omega) h264 (by dsimp only [rsp1]; sep_perm) ?_
  -- 44: ret
  let rb12 := rb11.writeReg64 .rsp (rsp + 8#64)
  have hs12 : X86.Reaches cfg (base + 44#64)
      (X86.codeAt (base + 44#64) [0xc3#8] ∗ X86.regsOwn rb11 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb12 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 44#64) (retAddr := retAddr) (rb := rb11) (q := .full) (hext _)
    dsimp only [X86.retSlot]; rw [hr11sp] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true))
      (step_with_code hc44 hs12))
  have hcal : ∀ rCal ∈ x86PreservedLocs, x86LocEnv rb5 rCal = x86LocEnv rb rCal := by
    intro loc hmem
    have h5 := hpres5.2.2 loc (by simpa [sysv6Cc, mkX86Cc] using hmem)
    rw [h5]
    simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hpres12 : SysvPreserved sysv6Cc rb rb12 := by
    refine sysvPreserved_of_same_calleeSaved rfl (hr11df.trans hpres5.2.1) hr11bx hr11bp ?_ ?_ ?_ ?_
    · have h := hcal (.gpr .r12) (by simp [x86PreservedLocs])
      have h' : rb5.readReg64 .r12 = rb.readReg64 .r12 := by injection h
      exact hr11r12.trans h'
    · have h := hcal (.gpr .r13) (by simp [x86PreservedLocs])
      have h' : rb5.readReg64 .r13 = rb.readReg64 .r13 := by injection h
      exact hr11r13.trans h'
    · have h := hcal (.gpr .r14) (by simp [x86PreservedLocs])
      have h' : rb5.readReg64 .r14 = rb.readReg64 .r14 := by injection h
      exact hr11r14.trans h'
    · have h := hcal (.gpr .r15) (by simp [x86PreservedLocs])
      have h' : rb5.readReg64 .r15 = rb.readReg64 .r15 := by injection h
      exact hr11r15.trans h'
  exact finish_fnSpec_post
    (PostFn := fun _ => X86.emp)
    (Drop := X86.codeAt base slice ∗ GotSlotFrozen pl (.sym "__init_array_start" true) ∗
      GotSlotFrozen pl (.sym "__init_array_end" true))
    hpres12
    (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm) (by dsimp only [rsp, X86.retSlot]; sep_perm))

end VerifiedLibraries.MuslRustX86

end
