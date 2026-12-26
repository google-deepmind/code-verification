/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
public import VerifiedLibraries.MuslX86.Proofs.Exit
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves
import VerifiedLibraries.MuslX86.Proofs.SyscallCp

/-!
# Musl x86-64 CRT Init & Stage-2 Startup Proofs (`VerifiedLibraries.MuslX86.Proofs.CrtInit`)

Proves:
1. `set_thread_area_fnSpecAt` (`__set_thread_area` via `arch_prctl(ARCH_SET_FS, tp)`);
2. `libc_start_init_fnSpecAt` (`__libc_start_init` on empty `.init_array` calling `_init`);
3. `libc_start_main_stage2_terminates` (`libc_start_main_stage2` calling `__libc_start_init`,
   indirect `call *%r14` to `main`, and terminating via `exit`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

private theorem codeAt_subslice_eq {base : BitVec 64} {bs sub : List (BitVec 8)}
    {off len : Nat} (hsub : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take len = sub) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact ProofLib.X86.Lowering.codeAt_subslice hsub h264

private theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

private theorem bv64_toNat_sub_of_le {x : BitVec 64} {k : Nat} (hle : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]; omega

private theorem bv64_sub24_add8 (x : BitVec 64) : (x - 24#64) + 8#64 = x - 16#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_sub16_add8 (x : BitVec 64) : (x - 16#64) + 8#64 = x - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem readReg64_writeReg64_self (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

theorem readReg64_writeReg64_of_ne (rb : X86Regs) {r1 r2 : Reg64} (v : BitVec 64) (h : r1 ≠ r2) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

theorem readReg64_setRFlags (rb : X86Regs) (f : RFlags) (r : Reg64) :
    (rb.setRFlags f).readReg64 r = rb.readReg64 r := rfl

theorem bv64_shl3_eq_mul8 (x : BitVec 64) : x <<< 3 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem elim_sepForall_pure_wand {α : Type} {p : α → Prop} {Q : α → X86.SepProp} (a : α) (hp : p a) :
    (∀ₛ x : α, ⌜p x⌝ -∗ Q x) ⊢ Q a := by
  refine X86.Entails.trans (X86.sepForall_elim _ a) ?_
  refine X86.Entails.trans (by sep_perm : (⌜p a⌝ -∗ Q a) ⊢ ((⌜p a⌝ -∗ Q a) ∗ X86.emp)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.pure_intro hp)) ?_
  exact X86.sepImp_mp _ _

theorem reaches_bind_exists_pure {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {P F P0 : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc P (fun pc' => ⌜pc' = pcNext⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q x))
    (hpre : P0 ⊢ P ∗ F)
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (Q x ∗ F) post) :
    X86.Reaches cfg pc P0 post := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre hpre (X86.Reaches.frame F hstep)) fun pc' => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hpc => ?_
  subst hpc
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun x => ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim (hk x)

/-! ## 1. `__set_thread_area` (`set_thread_areaAtom`) -/

/-- Canonical `FnSpec` for `__set_thread_area(tp)`: sets `fsBaseOwn` from `oldFs` to `tp`
    via `arch_prctl(ARCH_SET_FS, tp)` and returns `0#64` in `rax`. -/
@[expose] def setThreadAreaFnSpec (oldFs tp : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = tp ∧ tp.toNat < X86_USER_VA_LIMIT.toNat⌝ ∗ X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp }

/-- Machine proof for `set_thread_areaAtom` (`__set_thread_area`). -/
theorem set_thread_area_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (oldFs tp : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr set_thread_areaAtomId)
      (CodeAtomLoaded set_thread_areaAtom pl) (setThreadAreaFnSpec oldFs tp) := by
  intro rb retAddr cap _ hdf _
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr set_thread_areaAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [setThreadAreaFnSpec, tlsRes]
  have hargs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi), .int .w64 (rb.readReg64 .rdx),
       .int .w64 (rb.readReg64 .rcx), .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb
  rw [hargs]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = tp ∧ tp.toNat < X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hva⟩ => ?_
  have hcodeAll : CodeAtomLoaded set_thread_areaAtom pl ⊢ X86.codeAt base set_thread_areaAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xfe#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes)
      (off := 0) (len := 3) (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base set_thread_areaAtom.bytes ⊢
      X86.codeAt (base + 3#64) [0xbf#8, 0x02#8, 0x10#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes) (off := 3) (len := 5)
      (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base set_thread_areaAtom.bytes ⊢
      X86.codeAt (base + 8#64) [0xb8#8, 0x9e#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes) (off := 8) (len := 5)
      (by decide) (by decide) (by decide)
  have hc13 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt (base + 13#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes) (off := 13) (len := 2)
      (by decide) (by decide) (by decide)
  have hc15 : X86.codeAt base set_thread_areaAtom.bytes ⊢ X86.codeAt (base + 15#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := set_thread_areaAtom.bytes) (off := 15) (len := 1)
      (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded set_thread_areaAtom pl ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  -- 0: mov rsi, rdi
  let rb1 := rb.writeReg64 .rsi tp
  refine step_bind hc0 (step_mov64_eq (cfg := cfg) (pc := base) (pcNext := base + 3#64)
    (bs := [0x48#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .rdi) (rb := rb) (rb' := rb1)
    (hext _) (by decide) (by decide) (by decide) rfl hrdi rfl) (by sep_perm) ?_
  -- 3: mov edi, 0x1002
  let rb2 := rb1.writeReg64 .rdi 0x1002#64
  have hs3 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0xbf#8, 0x02#8, 0x10#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 3#64)
      (bs := [0xbf#8, 0x02#8, 0x10#8, 0x00#8, 0x00#8]) (dst := .rdi) (imm := 0x1002#64)
      (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc3 hs3 (by sep_perm) ?_
  -- 8: mov eax, 0x9e (__NR_arch_prctl)
  let rb3 := rb2.writeReg64 .rax 0x9e#64
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0xb8#8, 0x9e#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 8#64)
      (bs := [0xb8#8, 0x9e#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 0x9e#64)
      (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc8 hs8 (by sep_perm) ?_
  -- 13: syscall (arch_prctl(ARCH_SET_FS, tp))
  have hs13 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rb3 ∗ X86.fsBaseOwn oldFs)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.Reaches.afterSyscallRegsOwn rb3 0#64 ∗ X86.fsBaseOwn tp) := by
    have hnr : rb3.regs.get .rax = X86.__NR_arch_prctl := rfl
    have hcode : (rb3.regs.get .rdi).truncate 32 = 0x1002#32 := rfl
    have hrsi : rb3.regs.get .rsi = tp := rfl
    have h := X86.Reaches.step_syscall_arch_prctl_set_fs (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := base + 13#64) (rb := rb3) (oldFs := oldFs)
      hnr hcode (by rw [hrsi]; exact hva)
    rw [hrsi] at h
    simpa [cfg, pureMemCfg, bv64_add_ofNat] using h
  refine step_bind hc13 hs13 (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb4 := X86.Reaches.afterSyscallRegs rb3 rcx' r11' 0#64
  -- 15: ret
  let rb5 := rb4.writeReg64 .rsp (rsp + 8#64)
  have hs15 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0xc3#8] ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp retAddr) := by
    have hr4 : rb4.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 15#64) (retAddr := retAddr) (rb := rb4) (q := .full) (hext _)
    rw [hr4] at h; simpa [rb5, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ X86.fsBaseOwn tp ∗ x86V4Arch.ditInv .erased)
      (step_with_code hc15 hs15))
  have hpres : SysvPreserved sysv6Cc rb rb5 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [rb5, rb4, rb3, rb2, rb1, rsp, X86.Reaches.afterSyscallRegs,
        X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
  have hret : readCallConvRets sysv6Cc rb5 = [.int .w64 0#64] := by
    simp [sysv6Cc, readCallConvRets_rax, rb5, rb4, X86.Reaches.afterSyscallRegs,
      X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb5 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.fsBaseOwn tp) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb5)
  refine X86.pure_sepConj_intro_left hpres ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  exact X86.pure_sepConj_intro_left hret X86.Entails.rfl

/-! ## 2. `__libc_start_init` (`libc_start_initAtom`, `_init` + Empty `.init_array`) -/

/-- `__libc_start_init` calls `_init` and returns immediately when `.init_array` is empty. -/
theorem libc_start_init_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslX86CrtPlacement pl) :
    FnSpecAt cfg (pl.atomAddr libc_start_initAtomId)
      (CodeAtomLoaded libc_start_initAtom pl ∗ CodeAtomLoaded initAtom pl)
      (dummyFnSpec 64) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [dummyFnSpec, tlsRes] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr libc_start_initAtom.id
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_initAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have h40 : slice.length = 40 := hb.1
  have hsimple : ∀ r' ∈ libc_start_initAtom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [libc_start_initAtom] at hr'
    rcases hr' with rfl | rfl | rfl <;> decide
  have hInitPc : (base + BitVec.ofNat 64 11) + (X86.Obj.word32OfBytesLE slice 7).signExtend 64 =
      pl.atomAddr initAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x7, kind := .plt32, target := .sym "_init" true, addend := -4 })
      (by simp [libc_start_initAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_initAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hpl.init_def 11
    simpa [base, LinkPlacement.targetBase, hpl.init_addr] using h
  obtain ⟨i0, i1, i2, i3, hIBs, hIW⟩ := slice_word32_take4 (slice := slice) (off := 7) (by omega)
  obtain ⟨s0, s1, s2, s3, hStartBs, hStartVal⟩ :=
    codeAtomRealizesSlice_abs32_val hreal hsimple
      (r := { offset := 0xc, kind := .abs32, target := .sym "__init_array_start" true, addend := 0 })
      (by simp [libc_start_initAtom]) rfl hpl.init_array_start_def rfl
  obtain ⟨e0, e1, e2, e3, hEndBs, hEndVal⟩ :=
    codeAtomRealizesSlice_abs32s_val hreal hsimple
      (r := { offset := 0x13, kind := .abs32s, target := .sym "__init_array_end" true, addend := 0 })
      (by simp [libc_start_initAtom]) rfl hpl.init_array_end_def rfl
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x53#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 1) (by decide) (by decide) (by decide)
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x50#8] :=
    codeAt_atom_noReloc_eq hreal (off := 5) (len := 1) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0xe8#8, i0, i1, i2, i3] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 5) (by decide)
    have hsplit : (slice.drop 6).take 5 = (slice.drop 6).take 1 ++ (slice.drop 7).take 4 := list_take_split slice 6 1 4
    have hop : (slice.drop 6).take 1 = [0xe8#8] := by
      simpa [libc_start_initAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 1) (by decide)
    rw [hsplit, hop, hIBs] at h; simpa [base] using h
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [0xbb#8, s0, s1, s2, s3] := by
    have h := codeAt_atom_subslice hreal (off := 11) (len := 5) (by decide)
    have hsplit : (slice.drop 11).take 5 = (slice.drop 11).take 1 ++ (slice.drop 12).take 4 := list_take_split slice 11 1 4
    have hop : (slice.drop 11).take 1 = [0xbb#8] := by
      simpa [libc_start_initAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 11) (len := 1) (by decide)
    rw [hsplit, hop, hStartBs] at h; simpa [base] using h
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x81#8, 0xfb#8, e0, e1, e2, e3] := by
    have h := codeAt_atom_subslice hreal (off := 16) (len := 7) (by decide)
    have hsplit : (slice.drop 16).take 7 = (slice.drop 16).take 3 ++ (slice.drop 19).take 4 := list_take_split slice 16 3 4
    have hop : (slice.drop 16).take 3 = [0x48#8, 0x81#8, 0xfb#8] := by
      simpa [libc_start_initAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 16) (len := 3) (by decide)
    rw [hsplit, hop, hEndBs] at h; simpa [base] using h
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x73#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 2) (by decide) (by decide) (by decide)
  have hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 33#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 33) (len := 4) (by decide) (by decide) (by decide)
  have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 37#64) [0x5b#8] :=
    codeAt_atom_noReloc_eq hreal (off := 37) (len := 1) (by decide) (by decide) (by decide)
  have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 38) (len := 1) (by decide) (by decide) (by decide)
  have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 39#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 39) (len := 1) (by decide) (by decide) (by decide)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  rw [hr2, hr3]
  -- 0: push rbp; 1: mov rbp, rsp; 4: push rbx; 5: push rax
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x53#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx)) := by
    have hr : rb2.readReg64 .rsp = rsp1 := rfl
    have hrbx : rb2.readReg64 .rbx = rb.readReg64 .rbx := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x53#8]) (src := .rbx)
      (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr2, hrbx] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp rsp3
  have hs5 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x50#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp3 .full (rb3.readReg64 .rax)) := by
    have hr : rb3.readReg64 .rsp = rsp2 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x50#8]) (src := .rax)
      (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr3] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc5 hs5 (by sep_perm) ?_
  -- 6: call _init
  have hAlign3 : X86.rspAligned16 rsp3 :=
    X86.rspAlignedEntry_sub_frame halign (by decide) (by omega)
  have hRsp3Ge : 8 ≤ rsp3.toNat := by
    dsimp only [rsp3]; rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hCallInit := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 6#64)
    (disp := (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64)
    (bs := [0xe8#8, i0, i1, i2, i3]) (ctx := CodeAtomLoaded initAtom pl)
    (fnSpec := dummyFnSpec 32) (rb := rb4) (cap := cap - 8 - 8 - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 i0 i1 i2 i3)
    rsp_not_in_sysv6Cc_argLocs hAlign3 hRsp3Ge hdf (by dsimp only [dummyFnSpec]; omega)
    (by
      have htgt : base + 6#64 + BitVec.ofNat 64 [0xe8#8, i0, i1, i2, i3].length +
          (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64 = pl.atomAddr initAtomId := by
        simp only [List.length_cons, List.length_nil, hIW, bv64_add_ofNat]; exact hInitPc
      rw [htgt]; exact init_fnSpecAt hprog)
  have hrsp4 : rb4.readReg64 .rsp = rsp3 := rfl
  have hCallInit' : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0xe8#8, i0, i1, i2, i3] ∗ CodeAtomLoaded initAtom pl ∗
        X86.regsOwn rb4 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8))
      (fun pc' => ⌜pc' = base + 11#64⌝ ∗
        ∃ₛ rb5 : X86Regs,
          ⌜rb5.readReg64 .rsp = rsp3 ∧ SysvPreserved sysv6Cc (rb4.writeReg64 .rsp (rsp3 - 8#64)) rb5⌝ ∗
          X86.regsOwn rb5 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8)) := by
    rw [hrsp4] at hCallInit
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCallInit
    · dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
    · dsimp only [dummyFnSpec]
      have hpc : base + 6#64 + BitVec.ofNat 64 [0xe8#8, i0, i1, i2, i3].length = base + 11#64 := by
        simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
      rw [hpc]
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb5 => ?_)
      sep_perm
  refine step_bind_exists_pure hc6 hCallInit' (by sep_perm) fun rb5 ⟨hrsp5, hpres5⟩ => ?_
  have hdf5 : rb5.rflags.df = false := hpres5.2.1.trans hdf
  -- 11: mov ebx, __init_array_start
  let startAddr := pl.symAddr "__init_array_start"
  let endAddr := pl.symAddr "__init_array_end"
  let rb6 := rb5.writeReg64 .rbx startAddr
  have hs11 : X86.Reaches cfg (base + 11#64)
      (X86.codeAt (base + 11#64) [0xbb#8, s0, s1, s2, s3] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 16#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 11#64) (dst := .rbx) (rb := rb5)
      (hext _) (by simp) (by simp) (decode_mov_ebx_imm32 s0 s1 s2 s3)
    have ht : (((X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).zeroExtend 64).truncate 32).zeroExtend 64 = startAddr := by
      have hz : ((X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).zeroExtend 64).truncate 32 =
          X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
      rw [hz]; simpa [startAddr, LinkPlacement.targetBase] using hStartVal
    rw [ht] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc11 hs11 (by sep_perm) ?_
  -- 16: cmp rbx, __init_array_end
  let rb7 := rb6.setRFlags (computeSub .Q64 startAddr endAddr false rb6.rflags.df).2
  have hs16 : X86.Reaches cfg (base + 16#64)
      (X86.codeAt (base + 16#64) [0x48#8, 0x81#8, 0xfb#8, e0, e1, e2, e3] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 16#64) (r := .rbx) (rb := rb6)
      (hext _) (by simp) (by simp) (decode_cmp_rbx_imm32s e0 e1 e2 e3)
    have hrbx : rb6.readReg64 .rbx = startAddr := rfl
    rw [hrbx, hEndVal] at h
    simpa [rb7, endAddr, LinkPlacement.targetBase, bv64_add_ofNat] using h
  refine step_bind hc16 hs16 (by sep_perm) ?_
  -- 23: jae 0x21 (33)
  have hcond : evalCond .ae rb7.rflags = true := by
    dsimp only [rb7, X86Regs.setRFlags]; rw [evalCond_jae_subFlags]; exact decide_eq_true hpl.init_array_empty
  have hs23 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x73#8, 0x08#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 33#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 23#64) (bs := [0x73#8, 0x08#8])
      (disp := 0x08#64) (cc := .ae) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
    simpa [hcond, bv64_add_ofNat] using h
  refine step_bind hc23 hs23 (by sep_perm) ?_
  -- 33: add rsp, 8
  let rb8 := (rb7.writeReg64 .rsp rsp2).setRFlags (computeAdd .Q64 rsp3 8#64 false rb7.rflags.df).2
  have hs33 : X86.Reaches cfg (base + 33#64)
      (X86.codeAt (base + 33#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 37#64⌝ ∗ X86.regsOwn rb8) := by
    have hr7 : rb7.readReg64 .rsp = rsp3 := hrsp5
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 33#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
      (imm := 8#64) (r := .rsp) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
    rw [hr7, bv64_sub24_add8] at h; simpa [rb8, bv64_add_ofNat] using h
  refine step_bind hc33 hs33 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := rb3.readReg64 .rax) (cap := cap - 8 - 8)
    (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  -- 37: pop rbx
  let rb9 := (rb8.writeReg64 .rsp rsp1).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs37 : X86.Reaches cfg (base + 37#64)
      (X86.codeAt (base + 37#64) [0x5b#8] ∗ X86.regsOwn rb8 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 38#64⌝ ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx)) := by
    have hr8 : rb8.readReg64 .rsp = rsp2 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 37#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb8) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hr8, bv64_sub16_add8] at h; simpa [rb9, bv64_add_ofNat] using h
  refine step_bind hc37 hs37 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .rbx) (cap := cap - 8)
    (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  -- 38: pop rbp
  let rb10 := (rb9.writeReg64 .rsp (rsp1 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hrsp_back : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; rw [BitVec.sub_add_cancel]
  have hs38 : X86.Reaches cfg (base + 38#64)
      (X86.codeAt (base + 38#64) [0x5d#8] ∗ X86.regsOwn rb9 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 39#64⌝ ∗ X86.regsOwn rb10 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr9 : rb9.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 38#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb9) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    rw [hr9] at h; simpa [rb10, bv64_add_ofNat] using h
  refine step_bind hc38 hs38 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 39: ret
  let rb11 := rb10.writeReg64 .rsp (rsp + 8#64)
  have hs39 : X86.Reaches cfg (base + 39#64)
      (X86.codeAt (base + 39#64) [0xc3#8] ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb11 ∗ X86.retSlot rsp retAddr) := by
    have hr10 : rb10.readReg64 .rsp = rsp := by
      simp [rb10, hrsp_back, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    have h := step_ret (cfg := cfg) (pc := base + 39#64) (retAddr := retAddr) (rb := rb10) (q := .full) (hext _)
    rw [hr10] at h; simpa [rb11, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ x86V4Arch.ditInv .erased ∗ X86.emp)
      (step_with_code hc39 hs39))
  have hloc5 := hpres5.sysv_gprs lookup_sysv6Cc
  have hpres : SysvPreserved sysv6Cc rb rb11 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [rb11, rsp, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    · simpa [rb11, rb10, rb9, rb8, rb7, rb6, computeAdd, computeSub, X86Regs.writeReg64,
        X86Regs.setRFlags, hdf] using hdf5
    · simp [rb11, rb10, rb9, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    · simp [rb11, rb10, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    · simpa [rb11, rb10, rb9, rb8, rb7, rb6, rb4, rb3, rb2, rb1, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, RegFile.get, RegFile.set] using hloc5.2.2.1
    · simpa [rb11, rb10, rb9, rb8, rb7, rb6, rb4, rb3, rb2, rb1, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, RegFile.get, RegFile.set] using hloc5.2.2.2.1
    · simpa [rb11, rb10, rb9, rb8, rb7, rb6, rb4, rb3, rb2, rb1, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, RegFile.get, RegFile.set] using hloc5.2.2.2.2.1
    · simpa [rb11, rb10, rb9, rb8, rb7, rb6, rb4, rb3, rb2, rb1, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, RegFile.get, RegFile.set] using hloc5.2.2.2.2.2
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb11 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.emp) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb11)
  exact X86.pure_sepConj_intro_left hpres X86.Entails.rfl

/-! ## 3. `libc_start_main_stage2` (`libc_start_main_stage2Atom`) -/

/-- Code bundle for `libc_start_main_stage2` (`stage2` + `__libc_start_init` + `_init` + `exit`). -/
@[expose] def stage2CodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  CodeAtomLoaded libc_start_initAtom pl ∗
  CodeAtomLoaded initAtom pl ∗
  exitCodeBundle pl

instance sepPersistent_stage2CodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (stage2CodeBundle pl) := by
  unfold stage2CodeBundle; infer_instance

/-- `libc_start_main_stage2(main, argc, argv)` runs `__libc_start_init()`, invokes
    `main(argc, argv, envp)` via indirect `call *%r14`, and terminates via `exit(ret)`. -/
theorem libc_start_main_stage2_terminates
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {mainCtx : X86.SepProp} {mainSpec : FnSpec}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {post : BitVec 64 → X86.SepProp}
    (hpl : MuslX86CrtPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max 144 (mainSpec.stackNeed + 48) ≤ cap)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (rb.readReg64 .rdi) mainCtx mainSpec)
    (hPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argcExt := argc32.signExtend 64
      let envp := rb.readReg64 .rdx + argcExt * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = rb.readReg64 .rdx →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argcExt := argc32.signExtend 64
    let envp := rb.readReg64 .rdx + argcExt * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_main_stage2AtomId)
      (stage2CodeBundle pl ∗ mainCtx ∗ tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = rb.readReg64 .rdx ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
      post := by
  intro argc32 argcExt envp
  have hcap144 : 144 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hcap
  have hcapMain : mainSpec.stackNeed + 48 ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr libc_start_main_stage2Atom.id
  let rsp := rb.readReg64 .rsp
  dsimp only [stage2CodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_main_stage2Atom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  change X86.Reaches _ _ (X86.codeAt base slice ∗ _) _
  have hb := codeAtomRealizesSlice_bounds hreal
  have h52 : slice.length = 52 := hb.1
  have hInitPc : (base + BitVec.ofNat 64 33) + (X86.Obj.word32OfBytesLE slice 29).signExtend 64 =
      pl.atomAddr libc_start_initAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1d, kind := .plt32, target := .sym "__libc_start_init" true, addend := -4 })
      (by simp [libc_start_main_stage2Atom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_main_stage2Atom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.libc_start_init_def 33
    simpa [base, LinkPlacement.targetBase, hpl.libc_start_init_addr] using h
  have hExitPc : (base + BitVec.ofNat 64 52) + (X86.Obj.word32OfBytesLE slice 48).signExtend 64 =
      pl.atomAddr exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x30, kind := .plt32, target := .sym "exit" false, addend := -4 })
      (by simp [libc_start_main_stage2Atom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_main_stage2Atom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.exit_def 52
    simpa [base, LinkPlacement.targetBase, hpl.exit_addr] using h
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 29) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 48) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x41#8, 0x57#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 2) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x41#8, 0x56#8] :=
    codeAt_atom_noReloc_eq hreal (off := 6) (len := 2) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x41#8, 0x54#8] :=
    codeAt_atom_noReloc_eq hreal (off := 8) (len := 2) (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x53#8] :=
    codeAt_atom_noReloc_eq hreal (off := 10) (len := 1) (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [0x48#8, 0x89#8, 0xd3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 11) (len := 3) (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x49#8, 0x89#8, 0xfe#8] :=
    codeAt_atom_noReloc_eq hreal (off := 14) (len := 3) (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0x4c#8, 0x63#8, 0xfe#8] :=
    codeAt_atom_noReloc_eq hreal (off := 17) (len := 3) (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x4e#8, 0x8d#8, 0x24#8, 0xfa#8] :=
    codeAt_atom_noReloc_eq hreal (off := 20) (len := 4) (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 24#64) [0x49#8, 0x83#8, 0xc4#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 24) (len := 4) (by decide) (by decide) (by decide)
  have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0xe8#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 28) (len := 5) (by decide)
    have hsplit : (slice.drop 28).take 5 = (slice.drop 28).take 1 ++ (slice.drop 29).take 4 := list_take_split slice 28 1 4
    have hop : (slice.drop 28).take 1 = [0xe8#8] := by
      simpa [libc_start_main_stage2Atom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 28) (len := 1) (by decide)
    rw [hsplit, hop, hABs] at h; simpa [base] using h
  have hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 33#64) [0x44#8, 0x89#8, 0xff#8] :=
    codeAt_atom_noReloc_eq hreal (off := 33) (len := 3) (by decide) (by decide) (by decide)
  have hc36 : X86.codeAt base slice ⊢ X86.codeAt (base + 36#64) [0x48#8, 0x89#8, 0xde#8] :=
    codeAt_atom_noReloc_eq hreal (off := 36) (len := 3) (by decide) (by decide) (by decide)
  have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 39#64) [0x4c#8, 0x89#8, 0xe2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 39) (len := 3) (by decide) (by decide) (by decide)
  have hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 42#64) [0x41#8, 0xff#8, 0xd6#8] :=
    codeAt_atom_noReloc_eq hreal (off := 42) (len := 3) (by decide) (by decide) (by decide)
  have hc45 : X86.codeAt base slice ⊢ X86.codeAt (base + 45#64) [0x89#8, 0xc7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 45) (len := 2) (by decide) (by decide) (by decide)
  have hc47 : X86.codeAt base slice ⊢ X86.codeAt (base + 47#64) [0xe8#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 47) (len := 5) (by decide)
    have hsplit : (slice.drop 47).take 5 = (slice.drop 47).take 1 ++ (slice.drop 48).take 4 := list_take_split slice 47 1 4
    have hop : (slice.drop 47).take 1 = [0xe8#8] := by
      simpa [libc_start_main_stage2Atom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 47) (len := 1) (by decide)
    rw [hsplit, hop, hBBs] at h; simpa [base] using h
  -- Split 5 push slots (40 bytes)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  let rsp5 := rsp - 40#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64 - 8#64) (cap - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8 - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  have hr5 : rsp4 - 8#64 = rsp5 := bv64_sub_sub_8 rsp 32
  rw [hr2, hr3, hr4, hr5]
  -- 0..10: prologue pushes
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x41#8, 0x57#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb2.readReg64 .r15)) := by
    have hr : rb2.readReg64 .rsp = rsp1 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8]) (src := .r15)
      (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr2] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp rsp3
  have hs6 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x41#8, 0x56#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp3 .full (rb3.readReg64 .r14)) := by
    have hr : rb3.readReg64 .rsp = rsp2 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8]) (src := .r14)
      (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr3] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc6 hs6 (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsp rsp4
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x41#8, 0x54#8] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = base + 10#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 rsp4 .full (rb4.readReg64 .r12)) := by
    have hr : rb4.readReg64 .rsp = rsp3 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 8#64) (bs := [0x41#8, 0x54#8]) (src := .r12)
      (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr4] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc8 hs8 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp rsp5
  have hs10 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0x53#8] ∗ X86.regsOwn rb5 ∗ X86.ptsToUninit rsp5 8)
      (fun pc' => ⌜pc' = base + 11#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 rsp5 .full (rb5.readReg64 .rbx)) := by
    have hr : rb5.readReg64 .rsp = rsp4 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 10#64) (bs := [0x53#8]) (src := .rbx)
      (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    rw [hr, hr5] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc10 hs10 (by sep_perm) ?_
  -- 11: mov rbx, rdx; 14: mov r14, rdi; 17: movsxd r15, esi; 20: lea r12, [rdx+r15*8]; 24: add r12, 8
  let rb7 := rb6.writeReg64 .rbx (rb.readReg64 .rdx)
  refine step_bind hc11 (step_mov64_eq (cfg := cfg) (pc := base + 11#64) (pcNext := base + 14#64)
    (bs := [0x48#8, 0x89#8, 0xd3#8]) (dst := .rbx) (src := .rdx) (rb := rb6) (rb' := rb7)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    (by simp only [rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    rfl) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .r14 (rb.readReg64 .rdi)
  refine step_bind hc14 (step_mov64_eq (cfg := cfg) (pc := base + 14#64) (pcNext := base + 17#64)
    (bs := [0x49#8, 0x89#8, 0xfe#8]) (dst := .r14) (src := .rdi) (rb := rb7) (rb' := rb8)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _)
    (by simp only [rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    rfl) (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .r15 argcExt
  have hs17 : X86.Reaches cfg (base + 17#64)
      (X86.codeAt (base + 17#64) [0x4c#8, 0x63#8, 0xfe#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗ X86.regsOwn rb9) := by
    have hr : rb8.readReg64 .rsi = rb.readReg64 .rsi := by
      simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 17#64) (bs := [0x4c#8, 0x63#8, 0xfe#8])
      (dst := .r15) (src := .rsi) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
    rw [hr] at h; simpa [rb9, argcExt, argc32, bv64_add_ofNat] using h
  refine step_bind hc17 hs17 (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .r12 (rb.readReg64 .rdx + argcExt * 8#64)
  have hs20 : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0x4e#8, 0x8d#8, 0x24#8, 0xfa#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 24#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_lea_sib8 (cfg := cfg) (pc := base + 20#64) (disp := 0#64)
      (bs := [0x4e#8, 0x8d#8, 0x24#8, 0xfa#8]) (dst := .r12) (base := .rdx) (idx := .r15)
      (rb := rb9) (hext _) (by decide) (by decide) (by decide)
    have hrdx : rb9.readReg64 .rdx = rb.readReg64 .rdx := by
      simp only [rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have hr15 : rb9.readReg64 .r15 = argcExt := readReg64_writeReg64_self _ _ _
    rw [hrdx, hr15, BitVec.add_zero, bv64_shl3_eq_mul8] at h
    simpa [rb10, bv64_add_ofNat] using h
  refine step_bind hc20 hs20 (by sep_perm) ?_
  let rb11 := (rb10.writeReg64 .r12 envp).setRFlags
    (computeAdd .Q64 (rb.readReg64 .rdx + argcExt * 8#64) 8#64 false rb10.rflags.df).2
  have hs24 : X86.Reaches cfg (base + 24#64)
      (X86.codeAt (base + 24#64) [0x49#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 28#64⌝ ∗ X86.regsOwn rb11) := by
    have hr12 : rb10.readReg64 .r12 = rb.readReg64 .rdx + argcExt * 8#64 := readReg64_writeReg64_self _ _ _
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 24#64) (bs := [0x49#8, 0x83#8, 0xc4#8, 0x08#8])
      (imm := 8#64) (r := .r12) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
    rw [hr12] at h; simpa [rb11, envp, bv64_add_ofNat] using h
  refine step_bind hc24 hs24 (by sep_perm) ?_
  -- 28: call __libc_start_init
  have hAlign5 : X86.rspAligned16 rsp5 :=
    X86.rspAlignedEntry_sub_frame halign (by decide) (by omega)
  have hRsp5Ge : 8 ≤ rsp5.toNat := by
    dsimp only [rsp5]; rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hdf11 : rb11.rflags.df = false := by
    simpa [rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, computeAdd, X86Regs.writeReg64,
      X86Regs.setRFlags] using hdf
  have hrsp11 : rb11.readReg64 .rsp = rsp5 := by
    simp only [rb11, rb10, rb9, rb8, rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hCallInit := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 28#64)
    (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
    (bs := [0xe8#8, a0, a1, a2, a3])
    (ctx := CodeAtomLoaded libc_start_initAtom pl ∗ CodeAtomLoaded initAtom pl)
    (fnSpec := dummyFnSpec 64) (rb := rb11) (cap := cap - 8 - 8 - 8 - 8 - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    rsp_not_in_sysv6Cc_argLocs (hrsp11 ▸ hAlign5) (hrsp11 ▸ hRsp5Ge) hdf11
    (by dsimp only [dummyFnSpec]; omega)
    (by
      have htgt : base + 28#64 + BitVec.ofNat 64 [0xe8#8, a0, a1, a2, a3].length +
          (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = pl.atomAddr libc_start_initAtomId := by
        simp only [List.length_cons, List.length_nil, hAW, bv64_add_ofNat]; exact hInitPc
      rw [htgt]; exact libc_start_init_fnSpecAt rfl hpl)
  have hCallInit' : X86.Reaches cfg (base + 28#64)
      (X86.codeAt (base + 28#64) [0xe8#8, a0, a1, a2, a3] ∗
        CodeAtomLoaded libc_start_initAtom pl ∗ CodeAtomLoaded initAtom pl ∗
        X86.regsOwn rb11 ∗ X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8))
      (fun pc' => ⌜pc' = base + 33#64⌝ ∗
        ∃ₛ rb12 : X86Regs,
          ⌜rb12.readReg64 .rsp = rsp5 ∧ SysvPreserved sysv6Cc (rb11.writeReg64 .rsp (rsp5 - 8#64)) rb12⌝ ∗
          X86.regsOwn rb12 ∗ X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8)) := by
    rw [hrsp11] at hCallInit
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCallInit
    · dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
    · dsimp only [dummyFnSpec]
      have hpc : base + 28#64 + BitVec.ofNat 64 [0xe8#8, a0, a1, a2, a3].length = base + 33#64 := by
        simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
      rw [hpc]
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb12 => ?_)
      sep_perm
  refine step_bind_exists_pure hc28 hCallInit' (by sep_perm) fun rb12 ⟨hrsp12, hpres12⟩ => ?_
  have hloc12 := hpres12.sysv_gprs lookup_sysv6Cc
  have hrbx12 : rb12.readReg64 .rbx = rb.readReg64 .rdx := by
    rw [hloc12.1]
    simp only [rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr12_12 : rb12.readReg64 .r12 = envp := by
    rw [hloc12.2.2.1]
    simp only [rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr14_12 : rb12.readReg64 .r14 = rb.readReg64 .rdi := by
    rw [hloc12.2.2.2.2.1]
    simp only [rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr15_12 : rb12.readReg64 .r15 = argcExt := by
    rw [hloc12.2.2.2.2.2]
    simp only [rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hdf12 : rb12.rflags.df = false := hpres12.2.1.trans hdf11
  -- 33: mov edi, r15d; 36: mov rsi, rbx; 39: mov rdx, r12
  let rb13 := rb12.writeReg64 .rdi (argc32.zeroExtend 64)
  have hs33 : X86.Reaches cfg (base + 33#64)
      (X86.codeAt (base + 33#64) [0x44#8, 0x89#8, 0xff#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 36#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 33#64) (bs := [0x44#8, 0x89#8, 0xff#8])
      (dst := .rdi) (src := .r15) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
    rw [hr15_12] at h
    have htr : argcExt.truncate 32 = argc32 := truncate32_signExtend64 argc32
    rw [htr] at h; simpa [rb13, bv64_add_ofNat] using h
  refine step_bind hc33 hs33 (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .rsi (rb.readReg64 .rdx)
  refine step_bind hc36 (step_mov64_eq (cfg := cfg) (pc := base + 36#64) (pcNext := base + 39#64)
    (bs := [0x48#8, 0x89#8, 0xde#8]) (dst := .rsi) (src := .rbx) (rb := rb13) (rb' := rb14)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrbx12 rfl) (by sep_perm) ?_
  let rb15 := rb14.writeReg64 .rdx envp
  refine step_bind hc39 (step_mov64_eq (cfg := cfg) (pc := base + 39#64) (pcNext := base + 42#64)
    (bs := [0x4c#8, 0x89#8, 0xe2#8]) (dst := .rdx) (src := .r12) (rb := rb14) (rb' := rb15)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hr12_12 rfl) (by sep_perm) ?_
  -- 42: call *%r14 (indirect call to `main`)
  let rsp6 := rsp5 - 8#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8 - 8 - 8) (by omega) ?_
  let rb16 := rb15.writeReg64 .rsp rsp6
  have hs42 : X86.Reaches cfg (base + 42#64)
      (X86.codeAt (base + 42#64) [0x41#8, 0xff#8, 0xd6#8] ∗ X86.regsOwn rb15 ∗ X86.ptsToUninit rsp6 8)
      (fun pc' => ⌜pc' = rb.readReg64 .rdi⌝ ∗ X86.regsOwn rb16 ∗ X86.retSlot rsp6 (base + 45#64)) := by
    have hr15_rsp : rb15.readReg64 .rsp = rsp5 := hrsp12
    have hr15_r14 : rb15.readReg64 .r14 = rb.readReg64 .rdi := hr14_12
    have h := step_call_reg64 (cfg := cfg) (pc := base + 42#64) (bs := [0x41#8, 0xff#8, 0xd6#8])
      (r := .r14) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h; rw [hr15_rsp, hr15_r14] at h
    simpa [rb16, rsp6, X86.retSlot, bv64_add_ofNat] using h
  refine step_bind hc42 hs42 (by sep_perm) ?_
  -- Invoke `hMain` at `rb.readReg64 .rdi`
  have hAlignMain : X86.rspAlignedEntry (rb16.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign5 hRsp5Ge
  have hMainRun := hMain rb16 (base + 45#64) (cap - 8 - 8 - 8 - 8 - 8 - 8)
    hAlignMain hdf12 (by omega)
  have hrsp16 : rb16.readReg64 .rsp = rsp6 := rfl
  rw [hrsp16, hMainCc] at hMainRun
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = rb.readReg64 .rdx ∧
             rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (elim_sepForall_pure_wand rb16 ⟨rfl, rfl, rfl⟩)) ?_
  refine reaches_bind_exists_pure hMainRun (by sep_perm) fun rb17 hpres17 => ?_
  -- Reclaim call return slot `[rsp6]` back into `stackBytes rsp5 (cap - 40)`
  refine reclaim_pushed_slot (rsp := rsp5) (v := base + 45#64) (cap := cap - 8 - 8 - 8 - 8 - 8)
    (by omega) (by omega) (by dsimp only [rsp6, X86.retSlot]; sep_perm) ?_
  -- Unpack `main`'s postcondition into `stdoutOwn`, `stderrOwn`, `fsOwn`, and `onExit`!
  have hret17 : readCallConvRets sysv6Cc rb17 = [.int .w64 (rb17.readReg64 .rax)] := by
    simp [sysv6Cc, readCallConvRets_rax]
  rw [hret17]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (mainSpec.spec.post (readCallConvArgs sysv6Cc rb16) [.int .w64 (rb17.readReg64 .rax)] ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (hPost rb16 (rb17.readReg64 .rax) rfl rfl rfl)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun out' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun err' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun qFs' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun entries' => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hexit' => ?_
  -- 45: mov edi, eax
  let codeZ := ((rb17.readReg64 .rax).truncate 32).zeroExtend 64
  let rb18 := rb17.writeReg64 .rdi codeZ
  have hs45 : X86.Reaches cfg (base + 45#64)
      (X86.codeAt (base + 45#64) [0x89#8, 0xc7#8] ∗ X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 47#64⌝ ∗ X86.regsOwn rb18) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 45#64) (bs := [0x89#8, 0xc7#8])
      (dst := .rdi) (src := .rax) (rb := rb17) (hext _) (by decide) (by decide) (by decide)
    simpa [rb18, codeZ, bv64_add_ofNat] using h
  refine step_bind hc45 hs45 (by sep_perm) ?_
  -- 47: call exit
  have hrsp17 : rb17.readReg64 .rsp = rsp5 := by
    have hr := hpres17.1; rw [hrsp16] at hr; dsimp only [rsp6] at hr; rw [BitVec.sub_add_cancel] at hr; exact hr
  have hdf17 : rb17.rflags.df = false := hpres17.2.1.trans hdf12
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8 - 8 - 8) (by omega) ?_
  let rb19 := rb18.writeReg64 .rsp rsp6
  have hs47 : X86.Reaches cfg (base + 47#64)
      (X86.codeAt (base + 47#64) [0xe8#8, b0, b1, b2, b3] ∗ X86.regsOwn rb18 ∗ X86.ptsToUninit rsp6 8)
      (fun pc' => ⌜pc' = pl.atomAddr exitAtomId⌝ ∗ X86.regsOwn rb19 ∗ X86.retSlot rsp6 (base + 52#64)) := by
    have hr18 : rb18.readReg64 .rsp = rsp5 := hrsp17
    have h := X86.step_call_rel (cfg := cfg) (pc := base + 47#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb18)
      (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    rw [hr18] at h
    have htgt : base + 47#64 + BitVec.ofNat 64 [0xe8#8, b0, b1, b2, b3].length +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr exitAtomId := by
      simp only [List.length_cons, List.length_nil, hBW, bv64_add_ofNat]; exact hExitPc
    have hret : base + 47#64 + BitVec.ofNat 64 [0xe8#8, b0, b1, b2, b3].length = base + 52#64 := by
      simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
    dsimp only at h; rw [htgt, hret] at h; simpa [rb19, rsp6, X86.retSlot] using h
  refine step_bind hc47 hs47 (by sep_perm) ?_
  -- Close via `exit_terminates`!
  have hAlignExit : X86.rspAlignedEntry (rb19.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign5 hRsp5Ge
  have hCodeEq : ((rb19.readReg64 .rdi).truncate 32).signExtend 64 =
      ((rb17.readReg64 .rax).truncate 32).signExtend 64 := by
    have hrdi19 : rb19.readReg64 .rdi = codeZ := rfl
    rw [hrdi19]; dsimp only [codeZ]
    have htr : (((rb17.readReg64 .rax).truncate 32).zeroExtend 64).truncate 32 =
        (rb17.readReg64 .rax).truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
    rw [htr]
  have hExitTerm := exit_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) hpl.toMuslX86ExitPlacement rb19 (base + 52#64) (cap - 8 - 8 - 8 - 8 - 8 - 8)
    out' err' qFs' entries' post hAlignExit hdf17 (by omega) (by rw [hCodeEq]; exact hexit')
  have hrsp19 : rb19.readReg64 .rsp = rsp6 := rfl
  rw [hrsp19] at hExitTerm
  refine X86.Reaches.mono_pre ?_ hExitTerm
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((exitCodeBundle pl ∗ X86.regsOwn rb19 ∗ X86.retSlot rsp6 (base + 52#64) ∗
        X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
        X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') ∗ _)) ?_
  exact X86.sepConj_elim_left _ _

end VerifiedLibraries.MuslX86

end
