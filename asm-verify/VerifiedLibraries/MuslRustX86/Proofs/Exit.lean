/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.CrtContract
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl Exit Runtime (`VerifiedLibraries.MuslRustX86.Proofs.Exit`)

Proves process termination contracts (`ExitTerminatesAt`, `ExitTerminatesWithAt`) for:
1. `_Exit(code)` (`exitAtom`): sign-extends `edi` into `rdi`, loads `__NR_exit_group` (`231`),
   and terminates via `syscall` with zero stack usage;
2. `exit(code)` (`exit_exitAtom`), parameterized over arbitrary `__libc_exit_fini` and
   `__stdio_exit` contracts (`exit_terminates_with`), covering both minimal C/no-TLS ELFs
   (empty `.fini_array` + 1-byte weak `__stdio_exit`, exported as `exit_terminates`) and full
   Rust static ELFs (1-entry `.fini_array` + 65-byte `stdio_exitAtom`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-- Minimal persistent code bundle for `exit(code)` independent of `__libc_exit_fini` and
    `__stdio_exit` implementations. -/
@[expose] def exitCoreCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl

instance sepPersistent_exitCoreCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (exitCoreCodeBundle pl) := by
  unfold exitCoreCodeBundle; infer_instance

/-- Persistent code and GOT bundle required to run `exit(code)` through `_Exit(code)` on
    binaries with empty `.fini_array` and weak 1-byte `__stdio_exit`. -/
@[expose] def exitCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  CodeAtomLoaded crti_fini_s4Atom pl ∗
  CodeAtomLoaded crtn_fini_s4Atom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true)

instance sepPersistent_exitCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (exitCodeBundle pl) := by
  unfold exitCodeBundle; infer_instance

/-- `_Exit(code)` executes `exit_group((int32_t)code)` and terminates the process. -/
theorem exit_exit_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} :
    ExitTerminatesAt onExit oom onFault (pl.atomAddr exitAtomId)
      (CodeAtomLoaded exitAtom pl) 0 := by
  intro rb retAddr cap outBs errBs qFs entries post _ _ _ hexit
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr exitAtomId
  have hcodeAll : CodeAtomLoaded exitAtom pl ⊢ X86.codeAt base exitAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base exitAtom.bytes ⊢ X86.codeAt base [0x48#8, 0x63#8, 0xff#8] := by
    have h := codeAt_subslice_eq (base := base) (bs := exitAtom.bytes)
      (off := 0) (len := 3) (sub := [0x48#8, 0x63#8, 0xff#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc3 : X86.codeAt base exitAtom.bytes ⊢
      X86.codeAt (base + 3#64) [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := exitAtom.bytes)
      (off := 3) (len := 5) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base exitAtom.bytes ⊢
      X86.codeAt (base + 8#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := exitAtom.bytes)
      (off := 8) (len := 2) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  -- 0: movslq %edi, %rdi
  let code64 := ((rb.readReg64 .rdi).truncate 32).signExtend 64
  let rb1 := rb.writeReg64 .rdi code64
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x63#8, 0xff#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base)
      (bs := [0x48#8, 0x63#8, 0xff#8]) (dst := .rdi) (src := .rdi) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb1, code64] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 3: movl $0xe7, %eax
  let rb2 := rb1.writeReg64 .rax 0xe7#64
  have hs1 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 3#64) (imm := 0xe7#64)
      (bs := [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc3 hs1 (by sep_perm) ?_
  -- 8: syscall (__NR_exit_group = 231)
  have hsys : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rb2 ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post :=
    X86.Reaches.step_syscall_exit_group (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := base + 8#64) (rb := rb2) (outBs := outBs) (errBs := errBs) (qFs := qFs)
      (entries := entries) (post := post) rfl (fun fs hfs => hexit fs hfs)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.codeAt base exitAtom.bytes ∗ X86.regsOwn rb2 ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗
        (X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ hc8) hsys

set_option maxHeartbeats 600000 in
/-- Generalized `exit(code)` termination contract parameterized over arbitrary `__libc_exit_fini`
    (`finiSpec`, e.g., empty or 1-entry `.fini_array`) and `__stdio_exit` (`stdioSpec`, e.g.,
    1-byte weak stub or 65-byte `stdio_exitAtom` via `SysconfStdio.stdio_exit_empty_fnSpecAt`). -/
theorem exit_terminates_with {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {finiCtx stdioCtx finiPre stdioPre : X86.SepProp}
    {finiSpec stdioSpec : FnSpec}
    (hpl : MuslRustX86ExitPlacementCore pl)
    (hFiniCc : finiSpec.cc = sysv6Cc)
    (hFiniTls : finiSpec.tls = none)
    (hFiniLm : finiSpec.lm = .erased)
    (hFini : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_exit_fini") finiCtx finiSpec)
    (hFiniPre : ∀ args, finiPre ⊢ finiSpec.spec.pre args)
    (hStdioCc : stdioSpec.cc = sysv6Cc)
    (hStdioTls : stdioSpec.tls = none)
    (hStdioLm : stdioSpec.lm = .erased)
    (hStdio : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__stdio_exit") stdioCtx stdioSpec)
    (hStdioPre : ∀ args, stdioPre ⊢ stdioSpec.spec.pre args) :
    ExitTerminatesWithAt onExit oom onFault (pl.atomAddr exit_exitAtomId)
      (exitCoreCodeBundle pl ∗ finiCtx ∗ stdioCtx)
      (finiPre ∗ stdioPre)
      (16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed) := by
  intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr exit_exitAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [exitCoreCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded exit_exitAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 27 := hb.1
  have hTgtFuncs : (base + BitVec.ofNat 64 8) + (X86.Obj.word32OfBytesLE slice 4).signExtend 64 =
      pl.atomAddr funcs_on_exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x4, kind := .plt32, target := .sym "__funcs_on_exit" true, addend := -4 })
      (by simp [exit_exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exit_exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.funcs_on_exit_def 8
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__funcs_on_exit" + 0#64 = _
    rw [BitVec.add_zero, hpl.funcs_on_exit_addr]
  have hTgtFini : (base + BitVec.ofNat 64 13) + (X86.Obj.word32OfBytesLE slice 9).signExtend 64 =
      pl.symAddr "__libc_exit_fini" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x9, kind := .plt32, target := .sym "__libc_exit_fini" true, addend := -4 })
      (by simp [exit_exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exit_exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.libc_exit_fini_def 13
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__libc_exit_fini" + 0#64 = _
    rw [BitVec.add_zero]
  have hTgtStdio : (base + BitVec.ofNat 64 20) + (X86.Obj.word32OfBytesLE slice 16).signExtend 64 =
      pl.symAddr "__stdio_exit" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x10, kind := .plt32, target := .sym "__stdio_exit" true, addend := -4 })
      (by simp [exit_exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exit_exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.stdio_exit_def 20
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__stdio_exit" + 0#64 = _
    rw [BitVec.add_zero]
  have hTgtExit : (base + BitVec.ofNat 64 27) + (X86.Obj.word32OfBytesLE slice 23).signExtend 64 =
      pl.atomAddr exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x17, kind := .plt32, target := .sym "_Exit" false, addend := -4 })
      (by simp [exit_exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exit_exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.exit_exit_def 27
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "_Exit" + 0#64 = _
    rw [BitVec.add_zero, hpl.exit_exit_addr]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 4) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 9) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 16) (by omega)
  obtain ⟨d0, d1, d2, d3, hDBs, hDW⟩ := slice_word32_take4 (slice := slice) (off := 23) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (sub := [0x55#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc1 := codeAt_atom_noReloc_eq hreal (off := 1) (len := 2) (sub := [0x89#8, 0xfd#8]) (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0xe8#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 3) (len := 5) (by decide)
    have hsplit : (slice.drop 3).take 5 = (slice.drop 3).take 1 ++ (slice.drop 4).take 4 := list_take_split slice 3 1 4
    have hop : (slice.drop 3).take 1 = [0xe8#8] := by
      simpa [exit_exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 3) (len := 1) (by decide)
    rw [hsplit, hop, hABs] at h; exact h
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0xe8#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 8) (len := 5) (by decide)
    have hsplit : (slice.drop 8).take 5 = (slice.drop 8).take 1 ++ (slice.drop 9).take 4 := list_take_split slice 8 1 4
    have hop : (slice.drop 8).take 1 = [0xe8#8] := by
      simpa [exit_exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 8) (len := 1) (by decide)
    rw [hsplit, hop, hBBs] at h; exact h
  have hc13 := codeAt_atom_noReloc_eq hreal (off := 13) (len := 2) (sub := [0x31#8, 0xc0#8]) (by decide) (by decide) (by decide)
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 15) (len := 5) (by decide)
    have hsplit : (slice.drop 15).take 5 = (slice.drop 15).take 1 ++ (slice.drop 16).take 4 := list_take_split slice 15 1 4
    have hop : (slice.drop 15).take 1 = [0xe8#8] := by
      simpa [exit_exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 15) (len := 1) (by decide)
    rw [hsplit, hop, hCBs] at h; exact h
  have hc20 := codeAt_atom_noReloc_eq hreal (off := 20) (len := 2) (sub := [0x89#8, 0xef#8]) (by decide) (by decide) (by decide)
  have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0xe8#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 22) (len := 5) (by decide)
    have hsplit : (slice.drop 22).take 5 = (slice.drop 22).take 1 ++ (slice.drop 23).take 4 := list_take_split slice 22 1 4
    have hop : (slice.drop 22).take 1 = [0xe8#8] := by
      simpa [exit_exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 22) (len := 1) (by decide)
    rw [hsplit, hop, hDBs] at h; exact h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp2.toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le (by omega)
    omega
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov ebp, edi
  let code32z := ((rb.readReg64 .rdi).truncate 32).zeroExtend 64
  let rb2 := rb1.writeReg64 .rbp code32z
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x89#8, 0xfd#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x89#8, 0xfd#8]) (dst := .rbp) (src := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    have hr1 : rb1.readReg64 .rdi = rb.readReg64 .rdi := rfl
    rw [hr1] at h; simpa [rb2, code32z, bv64_add_ofNat] using h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  -- 3: call __funcs_on_exit
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hCall1 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0xe8#8, a0, a1, a2, a3] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr funcs_on_exitAtomId⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp2 (base + 8#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 3#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := hr2
    rw [hsp, hAW, bv64_add_ofNat, hTgtFuncs] at h; simpa [rb3, X86.retSlot] using h
  refine step_bind hc3 hCall1 (by sep_perm) ?_
  have hFuncs := funcs_on_exit_fnSpecAt (cfg := cfg) (pl := pl) rfl 0
    rb3 (base + 8#64) (cap - 8 - 8) hAlign2 (by exact hdf) (Nat.zero_le _)
  have hrsp3_eq : rb3.readReg64 .rsp = rsp2 := rfl
  rw [hrsp3_eq] at hFuncs
  dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hFuncs
  simp only [X86.sepConj_emp, X86.emp_sepConj] at hFuncs
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ CodeAtomLoaded exitAtom pl ∗
      finiCtx ∗ stdioCtx ∗ finiPre ∗ stdioPre ∗
      X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
      X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) hFuncs)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb4 : X86Regs, ⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ X86.regsOwn rb4 ∗
        X86.retSlot rsp2 (base + 8#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres4 => ?_
  have hrsp4 : rb4.readReg64 .rsp = rsp1 := by
    have h := hpres4.1; change rb4.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [rsp2, rsp1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrbp4 : rb4.readReg64 .rbp = code32z := by
    have h := hpres4.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
  have hdf4 : rb4.rflags.df = false := hpres4.2.1.trans hdf
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp2 (base + 8#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp2 (AsmCore.leBytes64 (base + 8#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp2 8 ∗ _) _
  -- 8: call __libc_exit_fini
  let rb5 := rb4.writeReg64 .rsp rsp2
  have hCall2 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0xe8#8, b0, b1, b2, b3] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.symAddr "__libc_exit_fini"⌝ ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp2 (base + 13#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 8#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb4) (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb4.readReg64 .rsp - 8#64 = rsp2 := by rw [hrsp4]; exact hr2
    rw [hsp, hBW, bv64_add_ofNat, hTgtFini] at h; simpa [rb5, X86.retSlot] using h
  refine step_bind hc8 hCall2 (by sep_perm) ?_
  have hFiniCap : finiSpec.stackNeed ≤ cap - 8 - 8 := by
    have h1 : finiSpec.stackNeed ≤ Nat.max finiSpec.stackNeed stdioSpec.stackNeed := Nat.le_max_left _ _
    have h2 : 16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed ≤ cap := hcap
    omega
  have hFiniRun := hFini rb5 (base + 13#64) (cap - 8 - 8) hAlign2 hdf4 hFiniCap
  have hrsp5_eq : rb5.readReg64 .rsp = rsp2 := rfl
  rw [hrsp5_eq, hFiniCc, hFiniTls, hFiniLm] at hFiniRun
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hFiniRun
  simp only [X86.emp_sepConj] at hFiniRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
        _ ⊢ ((finiCtx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp2 (base + 13#64) ∗
              X86.stackBytes rsp2 (cap - 8 - 8) ∗ finiPre) ∗
          (X86.codeAt base slice ∗ CodeAtomLoaded exitAtom pl ∗ stdioCtx ∗ stdioPre ∗
            X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
            X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)))
      (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hFiniPre _)))))))
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hFiniRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb6 : X86Regs, ⌜SysvPreserved sysv6Cc rb5 rb6⌝ ∗ X86.regsOwn rb6 ∗
        X86.retSlot rsp2 (base + 13#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        finiSpec.spec.post (readCallConvArgs sysv6Cc rb5) (readCallConvRets sysv6Cc rb6)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb6 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb5 rb6⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres6 => ?_
  have hrsp6 : rb6.readReg64 .rsp = rsp1 := by
    have h := hpres6.1; change rb6.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [rsp2, rsp1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrbp6 : rb6.readReg64 .rbp = code32z := by
    have h := hpres6.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb6.readReg64 .rbp = rb4.readReg64 .rbp := by injection h
    rw [h', hrbp4]
  have hdf6 : rb6.rflags.df = false := hpres6.2.1.trans hdf4
  -- 13: xor eax, eax
  refine step_bind_exists_pure hc13 (step_xor_reg32_self (cfg := cfg) (pc := base + 13#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb6) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb7 hag7 => ?_
  have hrsp7 : rb7.readReg64 .rsp = rsp1 := by rw [agreeExcept_af_regs hag7]; exact hrsp6
  have hrbp7 : rb7.readReg64 .rbp = code32z := by rw [agreeExcept_af_regs hag7]; exact hrbp6
  have hdf7 : rb7.rflags.df = false := (agreeExcept_af_df hag7).trans hdf6
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp2 (base + 13#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp2 (AsmCore.leBytes64 (base + 13#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp2 8 ∗ _) _
  -- 15: call __stdio_exit
  let rb8 := rb7.writeReg64 .rsp rsp2
  have hCall3 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb7 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.symAddr "__stdio_exit"⌝ ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp2 (base + 20#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 15#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb7) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb7.readReg64 .rsp - 8#64 = rsp2 := by rw [hrsp7]; exact hr2
    rw [hsp, hCW, bv64_add_ofNat, hTgtStdio] at h; simpa [rb8, X86.retSlot] using h
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc15 hCall3 (by sep_perm) ?_
  have hStdioCap : stdioSpec.stackNeed ≤ cap - 8 - 8 := by
    have h1 : stdioSpec.stackNeed ≤ Nat.max finiSpec.stackNeed stdioSpec.stackNeed := Nat.le_max_right _ _
    have h2 : 16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed ≤ cap := hcap
    omega
  have hStdioRun := hStdio rb8 (base + 20#64) (cap - 8 - 8) hAlign2 hdf7 hStdioCap
  have hrsp8_eq : rb8.readReg64 .rsp = rsp2 := rfl
  rw [hrsp8_eq, hStdioCc, hStdioTls, hStdioLm] at hStdioRun
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hStdioRun
  simp only [X86.emp_sepConj] at hStdioRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
        _ ⊢ ((stdioCtx ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp2 (base + 20#64) ∗
              X86.stackBytes rsp2 (cap - 8 - 8) ∗ stdioPre) ∗
          (X86.codeAt base slice ∗ CodeAtomLoaded exitAtom pl ∗ X86.retSlot rsp retAddr ∗
            X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp) ∗
            X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries ∗
            finiSpec.spec.post (readCallConvArgs sysv6Cc rb5) (readCallConvRets sysv6Cc rb6))))
      (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hStdioPre _)))))))
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hStdioRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb9 : X86Regs, ⌜SysvPreserved sysv6Cc rb8 rb9⌝ ∗ X86.regsOwn rb9 ∗
        X86.retSlot rsp2 (base + 20#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        stdioSpec.spec.post (readCallConvArgs sysv6Cc rb8) (readCallConvRets sysv6Cc rb9)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb9 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb8 rb9⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres9 => ?_
  have hrsp9 : rb9.readReg64 .rsp = rsp1 := by
    have h := hpres9.1; change rb9.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [rsp2, rsp1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrbp9 : rb9.readReg64 .rbp = code32z := by
    have h := hpres9.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb9.readReg64 .rbp = rb7.readReg64 .rbp := by injection h
    rw [h', hrbp7]
  have hdf9 : rb9.rflags.df = false := hpres9.2.1.trans hdf7
  -- 20: mov edi, ebp
  let rb10 := rb9.writeReg64 .rdi code32z
  have hs6 : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0x89#8, 0xef#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 22#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 20#64)
      (bs := [0x89#8, 0xef#8]) (dst := .rdi) (src := .rbp) (rb := rb9)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrbp9, truncate32_zeroExtend64] at h; simpa [rb10, code32z, bv64_add_ofNat] using h
  refine step_bind hc20 hs6 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp2 (base + 20#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp2 (AsmCore.leBytes64 (base + 20#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp2 8 ∗ _) _
  -- 22: call _Exit
  let rb11 := rb10.writeReg64 .rsp rsp2
  have hCall4 : X86.Reaches cfg (base + 22#64)
      (X86.codeAt (base + 22#64) [0xe8#8, d0, d1, d2, d3] ∗ X86.regsOwn rb10 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr exitAtomId⌝ ∗ X86.regsOwn rb11 ∗ X86.retSlot rsp2 (base + 27#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 22#64)
      (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
      (bs := [0xe8#8, d0, d1, d2, d3]) (rb := rb10) (hext _) (by simp) (by simp) (decode_callRel_5 d0 d1 d2 d3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb10.readReg64 .rsp - 8#64 = rsp2 := by change rb9.readReg64 .rsp - 8#64 = rsp2; rw [hrsp9]; exact hr2
    rw [hsp, hDW, bv64_add_ofNat, hTgtExit] at h; simpa [rb11, X86.retSlot] using h
  refine step_bind hc22 hCall4 (by sep_perm) ?_
  have hExitRun := exit_exit_terminates (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    rb11 (base + 27#64) (cap - 8 - 8) outBs errBs qFs entries post hAlign2 (by exact hdf9) (Nat.zero_le _)
    (fun fs hfs => by
      have hrdi11 : (rb11.readReg64 .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 := by
        change code32z.truncate 32 = _; exact truncate32_zeroExtend64 _
      rw [hrdi11]; exact hexit fs hfs)
  have hrsp11_eq : rb11.readReg64 .rsp = rsp2 := rfl
  rw [hrsp11_eq] at hExitRun
  refine X86.Reaches.mono_pre (by dsimp only [X86.retSlot]; sep_cancel) hExitRun

/-- `exit(code)` runs `__funcs_on_exit`, `__libc_exit_fini` (empty `.fini_array`),
    weak 1-byte `__stdio_exit`, and `_Exit(code)`. -/
theorem exit_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86ExitPlacement pl) :
    ExitTerminatesAt onExit oom onFault (pl.atomAddr exit_exitAtomId)
      (exitCodeBundle pl) 48 := by
  intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
  have hFini : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_exit_fini")
      (CodeAtomLoaded libc_exit_finiAtom pl ∗
        CodeAtomLoaded crti_fini_s4Atom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true))
      (dummyFnSpec 32) := by
    rw [hpl.libc_exit_fini_addr]
    exact libc_exit_fini_fnSpecAt rfl hpl
  have hStdio : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__stdio_exit")
      (CodeAtomLoaded funcs_on_exitAtom pl) (dummyFnSpec 0) := by
    rw [hpl.stdio_exit_addr]
    exact funcs_on_exit_fnSpecAt rfl 0
  have hGen := exit_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    (finiPre := X86.emp) (stdioPre := X86.emp)
    hpl.toCore rfl rfl rfl hFini (fun _ => X86.Entails.rfl)
    rfl rfl rfl hStdio (fun _ => X86.Entails.rfl)
    rb retAddr cap outBs errBs qFs entries post halign hdf (by change 48 ≤ cap; exact hcap) hexit
  dsimp only [exitCodeBundle, exitCoreCodeBundle] at hGen ⊢
  refine dup_pers_pre (Q := CodeAtomLoaded funcs_on_exitAtom pl) (by sep_perm) ?_
  refine X86.Reaches.mono_pre ?_ hGen
  sep_perm

end VerifiedLibraries.MuslRustX86

end
