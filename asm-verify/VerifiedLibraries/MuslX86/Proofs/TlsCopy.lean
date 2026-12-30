/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.TlsTp
public import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Exit
import VerifiedLibraries.MuslX86.Proofs.Leaves

/-!
# Static TLS Copy & Init Proofs (`VerifiedLibraries.MuslX86.Proofs.TlsCopy`)

Proves `copy_tls_zero_fnSpecAt` (`__copy_tls` on static `tls_head = 0`) and
`init_tls_fnSpecAt` (`__init_tls` scanning ELF `phdr`s without `PT_TLS`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open AsmCore.Process
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-- Contract for `__copy_tls(mem)` when `tls_head = 0`, `tls_size = 0xe0`, `tls_align = 8`,
    `tls_cnt = 0`: writes `dtv[0] := 0`, `tp->dtv := mem`, and returns `tp = mem + 0x18#64`. -/
@[expose] public def copyTlsZeroFnSpec (pl : LinkPlacement) (mem : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 48
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = mem ∧ mem.toNat % 8 = 0⌝ ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
          X86.ptsTo mem .full (List.replicate 8 0#8) ∗
          X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8)
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 (mem + 0x18#64)]⌝ }

/-- Second half of `__copy_tls` (`0x66..0x7f`): writes `dtv[0] := 0`, `tp->dtv := mem`,
    sets `rax := tp`, restores 5 callee-saved regs, and returns. -/
private theorem copy_tls_zero_epilogue
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslX86TlsPlacement pl) {mem retAddr : BitVec 64} {cap : Nat}
    {rb0 rb15 : X86Regs}
    (hcap : 48 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hrbx15 : rb15.readReg64 .rbx = mem)
    (hr14_15 : rb15.readReg64 .r14 = mem + 0x18#64)
    (hrsp15 : rb15.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (hr13_15 : rb15.readReg64 .r13 = rb0.readReg64 .r13)
    (hdf15 : rb15.rflags.df = rb0.rflags.df) :
    let cfg := pureMemCfg onExit oom onFault
    let sp1 := rb0.readReg64 .rsp - 8#64; let sp2 := sp1 - 8#64
    let sp3 := sp2 - 8#64; let sp4 := sp3 - 8#64; let sp5 := sp4 - 8#64
    X86.Reaches cfg (pl.atomAddr copy_tlsAtom.id + BitVec.ofNat 64 0x66)
      (CodeAtomLoaded copy_tlsAtom pl ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsTo mem .full (List.replicate 8 0#8) ∗
        X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 sp4 .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 sp5 .full (rb0.readReg64 .rbx))
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 (mem + 0x18#64)]⌝) := by
  intro cfg sp1 sp2 sp3 sp4 sp5
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hnotls := copy_tlsAtom_notls
  have hlibcBase : pl.codeTargetBase (.sym "__libc" false) = pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.libc_def]
  let base := pl.atomAddr copy_tlsAtom.id
  -- 0x66: mov rax, [__libc+0x28] (= 0)
  refine step_reloc_ld64 (r := { offset := 0x69, kind := .pc32, target := .sym "__libc" false, addend := 36 })
    (off := 0x66) (vaOff := 0x28) (pre := [0x48#8, 0x8b#8, 0x05#8]) (dst := .rax) (q := .full) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [copy_tlsAtom_len]; decide) (by decide) (by decide)
    decode_mov_rax_rip64 (by rw [hlibcBase]; sep_perm) ?_
  let rb16 := rb15.writeReg64 .rax 0#64
  have hrbx16 : rb16.readReg64 .rbx = mem := by simp [rb16, readReg64_writeReg64_of_ne, hrbx15]
  have hr14_16 : rb16.readReg64 .r14 = mem + 0x18#64 := by simp [rb16, readReg64_writeReg64_of_ne, hr14_15]
  -- 0x6d: mov [rbx], rax; 0x70: mov [r14+8], rbx
  refine step_atom_st64 (off := 0x6d) (len := 3) (sub := [0x48#8, 0x89#8, 0x03#8]) (addr := baseDispAddr .rbx 0#64)
    (src := .reg .rax) (va := mem) (val := 0#64) (oldBs := List.replicate 8 0#8)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
    (fun s hrbS => by
      have hr : s.readReg64 .rbx = mem := (state_readReg64 hrbS .rbx).trans hrbx16
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, hr])
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; rfl) (by sep_perm) ?_
  refine step_atom_st64 (off := 0x70) (len := 4) (sub := [0x49#8, 0x89#8, 0x5e#8, 0x08#8]) (addr := baseDispAddr .r14 8#64)
    (src := .reg .rbx) (va := mem + 0x20#64) (val := mem) (oldBs := List.replicate 8 0#8)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
    (fun s hrbS => by
      have hr : s.readReg64 .r14 = mem + 0x18#64 := (state_readReg64 hrbS .r14).trans hr14_16
      simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr, hr, BitVec.add_assoc])
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; exact congrArg Except.ok hrbx16)
    (by sep_perm) ?_
  -- Drop globals & mem writes (not needed in post)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ (X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
      X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 sp3 .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 sp4 .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 sp5 .full (rb0.readReg64 .rbx)) ∗ _)
    (X86.sepConj_elim_left _ _)))) ?_
  -- 0x74: mov rax, r14
  have h74 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x74) (bs := [0x4c#8, 0x89#8, 0xf0#8])
    (dst := .rax) (src := .r14) (rb := rb16) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h74
  refine step_atom_reg (off := 0x74) (nextOff := 0x77) rfl (by rw [copy_tlsAtom_len]; decide) rfl h74 ?_
  let rb17 := rb16.writeReg64 .rax (rb16.readReg64 .r14)
  have hrsp17 : rb17.readReg64 .rsp = sp5 := by simp [rb17, rb16, readReg64_writeReg64_of_ne, hrsp15]; rfl
  -- 0x77..0x7e: pop rbx, r12, r14, r15, rbp + reclaim 5 slots
  refine step_atom_pop (off := 0x77) (bs := [0x5b#8]) (dst := .rbx) (spOld := sp5) (spNew := sp4) (v := rb0.readReg64 .rbx)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide) hrsp17 (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := sp4) (v := rb0.readReg64 .rbx) (by omega : 8 ≤ cap - 8 - 8 - 8 - 8) (by omega) (by sep_perm) ?_
  let rb18 := (rb17.writeReg64 .rsp sp4).writeReg64 .rbx (rb0.readReg64 .rbx)
  refine step_atom_pop (off := 0x78) (bs := [0x41#8, 0x5c#8]) (dst := .r12) (spOld := sp4) (spNew := sp3) (v := rb0.readReg64 .r12)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := sp3) (v := rb0.readReg64 .r12) (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) (by sep_perm) ?_
  let rb19 := (rb18.writeReg64 .rsp sp3).writeReg64 .r12 (rb0.readReg64 .r12)
  refine step_atom_pop (off := 0x7a) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (spOld := sp3) (spNew := sp2) (v := rb0.readReg64 .r14)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := sp2) (v := rb0.readReg64 .r14) (by omega : 8 ≤ cap - 8 - 8) (by omega) (by sep_perm) ?_
  let rb20 := (rb19.writeReg64 .rsp sp2).writeReg64 .r14 (rb0.readReg64 .r14)
  refine step_atom_pop (off := 0x7c) (bs := [0x41#8, 0x5f#8]) (dst := .r15) (spOld := sp2) (spNew := sp1) (v := rb0.readReg64 .r15)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := sp1) (v := rb0.readReg64 .r15) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  let rb21 := (rb20.writeReg64 .rsp sp1).writeReg64 .r15 (rb0.readReg64 .r15)
  refine step_atom_pop (off := 0x7e) (bs := [0x5d#8]) (dst := .rbp) (spOld := sp1) (spNew := rb0.readReg64 .rsp) (v := rb0.readReg64 .rbp)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := rb0.readReg64 .rsp) (v := rb0.readReg64 .rbp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  let rb22 := (rb21.writeReg64 .rsp (rb0.readReg64 .rsp)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hrax22 : rb22.readReg64 .rax = mem + 0x18#64 := by
    simp [rb22, rb21, rb20, rb19, rb18, rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, hr14_16]
  have hr13_22 : rb22.readReg64 .r13 = rb0.readReg64 .r13 := by
    simp [rb22, rb21, rb20, rb19, rb18, rb17, rb16, readReg64_writeReg64_of_ne, hr13_15]
  have hdf22 : rb22.rflags.df = rb0.rflags.df := by
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rflags_df_writeReg64]; exact hdf15
  have hRet := step_atom_ret_finish (cfg := cfg) (atom := copy_tlsAtom) (pl := pl) (off := 0x7f)
    (cap := cap) (retAddr := retAddr) (rb0 := rb0) (rb := rb22) (PostRes := X86.emp)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl
    (by simp [rb22, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) hdf22
    ⟨by simp [rb22, rb21, rb20, rb19, rb18, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     by simp [rb22, readReg64_writeReg64_self],
     by simp [rb22, rb21, rb20, rb19, rb18, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     hr13_22,
     by simp [rb22, rb21, rb20, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     by simp [rb22, rb21, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]⟩
  simp only [hrax22, X86.sepConj_emp] at hRet
  exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm)) hRet

/-- Middle of `__copy_tls` (`0x18..0x66`): aligns `tp = mem + 0x18`, verifies `tls_head = 0`,
    and jumps to `copy_tls_zero_epilogue`. -/
private theorem copy_tls_zero_mid
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslX86TlsPlacement pl) {mem retAddr : BitVec 64} {cap : Nat}
    {rb0 rb9 : X86Regs}
    (hmod8 : mem.toNat % 8 = 0) (hcap : 48 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hr9 : rb9.readReg64 .r14 = 0#64 ∧ rb9.readReg64 .rax = 0xe0#64 ∧ rb9.readReg64 .rdi = mem ∧
      rb9.readReg64 .rbx = mem ∧
      rb9.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 ∧
      rb9.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb9.rflags.df = rb0.rflags.df) :
    let cfg := pureMemCfg onExit oom onFault
    let sp1 := rb0.readReg64 .rsp - 8#64; let sp2 := sp1 - 8#64
    let sp3 := sp2 - 8#64; let sp4 := sp3 - 8#64; let sp5 := sp4 - 8#64
    X86.Reaches cfg (pl.atomAddr copy_tlsAtom.id + BitVec.ofNat 64 0x18)
      (CodeAtomLoaded copy_tlsAtom pl ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsTo mem .full (List.replicate 8 0#8) ∗
        X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 sp4 .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 sp5 .full (rb0.readReg64 .rbx))
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 (mem + 0x18#64)]⌝) := by
  intro cfg sp1 sp2 sp3 sp4 sp5
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hnotls := copy_tlsAtom_notls
  have hlibcBase : pl.codeTargetBase (.sym "__libc" false) = pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.libc_def]
  let base := pl.atomAddr copy_tlsAtom.id
  -- 0x18: sub r14, [__libc+0x20] (= 8 -> r14 = -8)
  refine step_reloc_sub64 (r := { offset := 0x1b, kind := .pc32, target := .sym "__libc" false, addend := 28 })
    (off := 0x18) (vaOff := 0x20) (pre := [0x4c#8, 0x2b#8, 0x35#8]) (dst := .r14) (q := .full) (val := 8#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [copy_tlsAtom_len]; decide) (by decide) (by decide)
    decode_sub_r14_rip64 (by rw [hlibcBase]; sep_perm) ?_
  refine abstr_regs fun rb10 hrb10 => ?_
  -- 0x1f: add rax, rdi; 0x22: add rax, -0xc8; 0x28: and r14, rax
  have h1f := step_add64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x1f) (bs := [0x48#8, 0x01#8, 0xf8#8])
    (dst := .rax) (src := .rdi) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h1f
  refine step_atom_reg (off := 0x1f) (nextOff := 0x22) rfl (by rw [copy_tlsAtom_len]; decide) rfl h1f ?_
  refine abstr_regs fun rb11 hrb11 => ?_
  have h22 := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x22)
    (bs := [0x48#8, 0x05#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8]) (imm := 0xffffffffffffff38#64)
    (r := .rax) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h22
  refine step_atom_reg (off := 0x22) (nextOff := 0x28) rfl (by rw [copy_tlsAtom_len]; decide) rfl h22 ?_
  refine abstr_regs fun rb12 hrb12 => ?_
  have h28 := step_and64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x28) (bs := [0x49#8, 0x21#8, 0xc6#8])
    (dst := .r14) (src := .rax) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h28
  refine step_atom_reg_af (off := 0x28) rfl (by rw [copy_tlsAtom_len]; decide) rfl h28 fun rb13 hag13 => ?_
  have hr14_13 : rb13.readReg64 .r14 = mem + 0x18#64 := by
    have hr14_10 : rb10.readReg64 .r14 = 0#64 - 8#64 := by
      rw [hrb10, readReg64_setRFlags, readReg64_writeReg64_self, hr9.1]
    have hrax10 : rb10.readReg64 .rax = 0xe0#64 := by
      rw [hrb10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), hr9.2.1]
    have hrdi10 : rb10.readReg64 .rdi = mem := by
      rw [hrb10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), hr9.2.2.1]
    have hrax11 : rb11.readReg64 .rax = 0xe0#64 + mem := by
      rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_self, hrax10, hrdi10]
    have hrax12 : rb12.readReg64 .rax = 0xe0#64 + mem + 0xffffffffffffff38#64 := by
      rw [hrb12, readReg64_setRFlags, readReg64_writeReg64_self, hrax11]
    have hr14_12 : rb12.readReg64 .r14 = 0#64 - 8#64 := by
      rw [hrb12, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
          hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), hr14_10]
    rw [agreeExcept_af_regs hag13 .r14, readReg64_setRFlags, readReg64_writeReg64_self, hr14_12, hrax12]
    exact bv64_copy_tls_align hmod8
  have h13eq : ∀ r, r = .rbx ∨ r = .rsp ∨ r = .r13 → rb13.readReg64 r = rb9.readReg64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl <;>
      (rw [agreeExcept_af_regs hag13, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
        hrb12, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
        hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
        hrb10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)])
  have hdf13 : rb13.rflags.df = rb0.rflags.df := by
    rw [agreeExcept_af_df hag13, rflags_df_setRFlags, computeLogicFlags_df,
      hrb12, rflags_df_setRFlags, computeAdd_df,
      hrb11, rflags_df_setRFlags, computeAdd_df,
      hrb10, rflags_df_setRFlags, computeSub_df]
    exact hr9.2.2.2.2.2.2
  -- 0x2b: mov r15, [__libc+0x10] (= 0); 0x32: test r15, r15; 0x35: je 0x66
  refine step_reloc_ld64 (r := { offset := 0x2e, kind := .pc32, target := .sym "__libc" false, addend := 12 })
    (off := 0x2b) (vaOff := 0x10) (pre := [0x4c#8, 0x8b#8, 0x3d#8]) (dst := .r15) (q := .full) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [copy_tlsAtom_len]; decide) (by decide) (by decide)
    decode_mov_r15_rip64 (by rw [hlibcBase]; sep_perm) ?_
  let rb14 := rb13.writeReg64 .r15 0#64
  have h32 := step_test64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x32) (bs := [0x4d#8, 0x85#8, 0xff#8])
    (r := .r15) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h32
  refine step_atom_reg_af (off := 0x32) rfl (by rw [copy_tlsAtom_len]; decide) rfl h32 fun rb15 hag15 => ?_
  have hzf15 : rb15.rflags.zf = true := by
    have hz : rb15.rflags.zf = (computeLogicFlags .Q64 (rb14.readReg64 .r15) rb14.rflags.df).1.zf :=
      (hag15.2.2.1.2.2.2.1 rfl).symm
    rw [hz]; simp [rb14, readReg64_writeReg64_self, computeLogicFlags]
  have h35 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x35) (bs := [0x74#8, 0x2f#8])
    (cc := .e) (disp := 0x2f#64) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
  have h35pc : base + BitVec.ofNat 64 0x35 + BitVec.ofNat 64 2 + 0x2f#64 = base + BitVec.ofNat 64 0x66 := by
    rw [bv64_add_ofNat, bv64_add_ofNat]
  simp only [List.length_cons, List.length_nil, evalCond, hzf15, ↓reduceIte, h35pc] at h35
  refine step_atom_reg (off := 0x35) (nextOff := 0x66) rfl (by rw [copy_tlsAtom_len]; decide) rfl h35 ?_
  have hrbx15 : rb15.readReg64 .rbx = mem := by
    rw [agreeExcept_af_regs hag15 .rbx]; simp [rb14, readReg64_setRFlags, readReg64_writeReg64_of_ne, h13eq .rbx (Or.inl rfl), hr9.2.2.2.1]
  have hr14_15 : rb15.readReg64 .r14 = mem + 0x18#64 := by
    rw [agreeExcept_af_regs hag15 .r14]; simp [rb14, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr14_13]
  have hrsp15 : rb15.readReg64 .rsp = sp5 := by
    rw [agreeExcept_af_regs hag15 .rsp]; simp [rb14, readReg64_setRFlags, readReg64_writeReg64_of_ne, h13eq .rsp (Or.inr (Or.inl rfl)), hr9.2.2.2.2.1]; rfl
  have hr13_15 : rb15.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [agreeExcept_af_regs hag15 .r13]; simp [rb14, readReg64_setRFlags, readReg64_writeReg64_of_ne, h13eq .r13 (Or.inr (Or.inr rfl)), hr9.2.2.2.2.2.1]
  have hdf15 : rb15.rflags.df = rb0.rflags.df := by
    rw [agreeExcept_af_df hag15, rflags_df_setRFlags, computeLogicFlags_df]
    simp only [rb14, rflags_df_writeReg64]; exact hdf13
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ (X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
      X86.ptsTo mem .full (List.replicate 8 0#8) ∗ X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗
      X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
      X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 sp3 .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 sp4 .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 sp5 .full (rb0.readReg64 .rbx)) ∗ _)
    (X86.sepConj_elim_left _ _)))) ?_
  exact copy_tls_zero_epilogue hpl hcap hcap264 hrbx15 hr14_15 hrsp15 hr13_15 hdf15

/-- `__copy_tls` satisfies `copyTlsZeroFnSpec` on static binaries (`tls_head = 0`). -/
public theorem copy_tls_zero_fnSpecAt
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslX86TlsPlacement pl) (mem : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__copy_tls")
      (CodeAtomLoaded copy_tlsAtom pl) (copyTlsZeroFnSpec pl mem) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hnotls := copy_tlsAtom_notls
  have hlibcBase : pl.codeTargetBase (.sym "__libc" false) = pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.libc_def]
  rw [hpl.copy_tls_addr]
  intro rb0 retAddr cap _ hdf hcap
  dsimp only [copyTlsZeroFnSpec] at hcap
  dsimp only [copyTlsZeroFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [X86.emp_sepConj, X86.emp_sepConj]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢
    ⌜rb0.readReg64 .rdi = mem ∧ mem.toNat % 8 = 0⌝ ∗ _)) ?_
  refine pure_right_elim fun ⟨hrdi0, hmod8⟩ => ?_
  refine stackBytes_bounds_ctx (sp := rb0.readReg64 .rsp) (cap := cap) (by sep_perm) fun hcapRsp hcap264 => ?_
  -- Split 5 push slots (40 B)
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64 - 8#64) (by omega : 8 ≤ cap - 8 - 8) (by omega) (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64) (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64) (by omega : 8 ≤ cap - 8 - 8 - 8 - 8) (by omega) (by sep_perm) ?_
  let base := pl.atomAddr copy_tlsAtom.id
  let sp1 := rb0.readReg64 .rsp - 8#64
  let sp2 := sp1 - 8#64; let sp3 := sp2 - 8#64; let sp4 := sp3 - 8#64; let sp5 := sp4 - 8#64
  rw [show pl.atomAddr copy_tlsAtomId = base + BitVec.ofNat 64 0 from (BitVec.add_zero base).symm]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.regsOwn rb0 ∗ _)) ?_
  -- 0x00..0x0a: push rbp; mov rbp, rsp; push r15; push r14; push r12; push rbx; mov rbx, rdi
  refine step_atom_push (off := 0) (bs := [0x55#8]) (src := .rbp) (spNew := sp1) (v := rb0.readReg64 .rbp)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide) rfl rfl (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rsp sp1
  have h1 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 1) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h1
  refine step_atom_reg (off := 1) (nextOff := 4) rfl (by rw [copy_tlsAtom_len]; decide) rfl h1 ?_
  let rb2 := rb1.writeReg64 .rbp sp1
  refine step_atom_push (off := 4) (bs := [0x41#8, 0x57#8]) (src := .r15) (spNew := sp2) (v := rb0.readReg64 .r15)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [rb1, sp2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
    (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp sp2
  refine step_atom_push (off := 6) (bs := [0x41#8, 0x56#8]) (src := .r14) (spNew := sp3) (v := rb0.readReg64 .r14)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [sp3, readReg64_writeReg64_self]) (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp sp3
  refine step_atom_push (off := 8) (bs := [0x41#8, 0x54#8]) (src := .r12) (spNew := sp4) (v := rb0.readReg64 .r12)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [sp4, readReg64_writeReg64_self]) (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsp sp4
  refine step_atom_push (off := 10) (bs := [0x53#8]) (src := .rbx) (spNew := sp5) (v := rb0.readReg64 .rbx)
    hext rfl (by rw [copy_tlsAtom_len]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [sp5, readReg64_writeReg64_self]) (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp sp5
  have h0b := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0xb) (bs := [0x48#8, 0x89#8, 0xfb#8])
    (dst := .rbx) (src := .rdi) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h0b
  refine step_atom_reg (off := 0xb) (nextOff := 0xe) rfl (by rw [copy_tlsAtom_len]; decide) rfl h0b ?_
  let rb7 := rb6.writeReg64 .rbx (rb6.readReg64 .rdi)
  have hrbx7 : rb7.readReg64 .rbx = mem := by simp [rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, hrdi0]
  -- 0x0e: mov rax, [__libc+0x18] (= 0xe0)
  refine step_reloc_ld64 (r := { offset := 0x11, kind := .pc32, target := .sym "__libc" false, addend := 20 })
    (off := 0xe) (vaOff := 0x18) (pre := [0x48#8, 0x8b#8, 0x05#8]) (dst := .rax) (q := .full) (val := 0xe0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [copy_tlsAtom_len]; decide) (by decide) (by decide)
    decode_mov_rax_rip64 (by rw [hlibcBase]; sep_perm) ?_
  let rb8 := rb7.writeReg64 .rax 0xe0#64
  -- 0x15: xor r14d, r14d
  have h15 := step_xor_reg32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x15) (bs := [0x45#8, 0x31#8, 0xf6#8])
    (r := .r14) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h15
  refine step_atom_reg_af (off := 0x15) rfl (by rw [copy_tlsAtom_len]; decide) rfl h15 fun rb9 hag9 => ?_
  have hr9 : rb9.readReg64 .r14 = 0#64 ∧ rb9.readReg64 .rax = 0xe0#64 ∧ rb9.readReg64 .rdi = mem ∧
      rb9.readReg64 .rbx = mem ∧ rb9.readReg64 .rsp = sp5 ∧ rb9.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb9.rflags.df = rb0.rflags.df := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [agreeExcept_af_regs hag9 .r14]; simp [readReg64_setRFlags, readReg64_writeReg64_self]
    · rw [agreeExcept_af_regs hag9 .rax]; simp [rb8, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    · rw [agreeExcept_af_regs hag9 .rdi]; simp [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdi0]
    · rw [agreeExcept_af_regs hag9 .rbx]; simp [rb8, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrbx7]
    · rw [agreeExcept_af_regs hag9 .rsp]; simp [rb8, rb7, rb6, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    · rw [agreeExcept_af_regs hag9 .r13]; simp [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne]
    · rw [agreeExcept_af_df hag9, rflags_df_setRFlags, computeLogicFlags_df]; simp only [rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, rflags_df_writeReg64]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by sep_perm : _ ⊢ (X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
      X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
      X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
      X86.ptsTo mem .full (List.replicate 8 0#8) ∗ X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗
      X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
      X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 sp3 .full (rb0.readReg64 .r14) ∗ X86.ptsToU64 sp4 .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 sp5 .full (rb0.readReg64 .rbx)) ∗ _)
    (X86.sepConj_elim_left _ _)))) ?_
  exact copy_tls_zero_mid hpl hmod8 (by omega) hcap264 hr9

/-! ## 4. `__init_tls` (`init_tlsAtom`) -/

private theorem read32_of_leBytes32_tls {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (hb : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := AtomSep.Pure.leBytes32_length v
  unfold AsmCore.Mem.read32
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  rw [h0, h1, h2, h3]
  unfold AsmCore.leBytes32; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp only [h8, ↓reduceIte, show i - 8 < 8 by omega, decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp only [h8, ↓reduceIte, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
          show 16 + (i - 8 - 8) = i by omega]
      · simp only [h8, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and, show 24 + (i - 8 - 8 - 8) = i by omega]

public theorem step_cmp32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg r) (.imm imm), bs.length)) :
    let rf := (computeSub .D32 (((rb.readReg64 r).truncate 32).zeroExtend 64) (imm &&& 0xffffffff#64) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.setRFlags rf) hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, CpuState.readReg32, opSizeMask, rf]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cmp64_rr {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {a b : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg a) (.reg b), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 a) (rb.readReg64 b) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.setRFlags rf) hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize, opSizeMask, rf]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_cmov64_rr {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.reg src), bs.length)) :
    let rb' := if evalCond cc rb.rflags then rb.writeReg64 dst (rb.readReg64 src) else rb
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize, X86Regs.ofState, rb']
  by_cases hc : evalCond cc s.rflags = true
  · simp only [hc, ↓reduceIte]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hc, ↓reduceIte, reduceCtorEq]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_dec64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .Q64 (.reg r), bs.length)) :
    let sub := computeSub .Q64 (rb.readReg64 r) 1#64 false rb.rflags.df
    let rf := { sub.2 with cf := rb.rflags.cf }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r (rb.readReg64 r - 1#64)).setRFlags rf)) := by
  intro sub rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 r (rb.readReg64 r - 1#64)).setRFlags rf) hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 r) 1#64 false s.rflags.df).1 = s.readReg64 r - 1#64 := by
    unfold computeSub opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64, BitVec.sub_zero]
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, sub, rf]
  rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_inc64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .inc .Q64 (.reg r), bs.length)) :
    let add := computeAdd .Q64 (rb.readReg64 r) 1#64 false rb.rflags.df
    let rf := { add.2 with cf := rb.rflags.cf }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r (rb.readReg64 r + 1#64)).setRFlags rf)) := by
  intro add rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 r (rb.readReg64 r + 1#64)).setRFlags rf) hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 r) 1#64 false s.rflags.df).1 = s.readReg64 r + 1#64 := by
    unfold computeAdd opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, add, rf]
  rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_neg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .Q64 (.reg r), bs.length)) :
    let rf := (computeSub .Q64 0#64 (rb.readReg64 r) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r (0#64 - rb.readReg64 r)).setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 r (0#64 - rb.readReg64 r)).setRFlags rf) hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 0#64 (s.readReg64 r) false s.rflags.df).1 = 0#64 - s.readReg64 r := by
    unfold computeSub opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64, BitVec.sub_zero]
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, rf]
  rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_atom_ld64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {bs : List (BitVec 8)} {dst base : Reg64} {disp va val : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length))
    (hva : rb.readReg64 base + disp = va)
    (hperm : PreRest ⊢ X86.ptsToU64 va q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst val) ∗ X86.ptsToU64 va q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  have hst := step_mov_reg64_mem64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := base) (rb := rb) (q := q) (v := val)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [bv64_add_ofNat, hva] at hst
  exact step_ctx (codeAtomLoaded_noReloc_sub hno hbnd heq) hst
    (X86.Entails.trans (X86.sepConj_mono_right _ hperm) (by sep_perm))
    (X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm)) hk)

private theorem step_atom_ld32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {bs : List (BitVec 8)} {dst base : Reg64} {disp va : BitVec 64} {val : BitVec 32} {q : Dfrac}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp)), bs.length))
    (hva : rb.readReg64 base + disp = va)
    (hperm : PreRest ⊢ X86.ptsToU32 va q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst (val.zeroExtend 64)) ∗ X86.ptsToU32 va q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  have hst := step_mov_reg32_mem32 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := base) (rb := rb) (q := q) (v := val)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [bv64_add_ofNat, hva] at hst
  exact step_ctx (codeAtomLoaded_noReloc_sub hno hbnd heq) hst
    (X86.Entails.trans (X86.sepConj_mono_right _ hperm) (by sep_perm))
    (X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm)) hk)

private theorem step_atom_sub64_mem {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {bs : List (BitVec 8)} {dst base : Reg64} {disp va val : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length))
    (hva : rb.readReg64 base + disp = va)
    (hperm : PreRest ⊢ X86.ptsToU64 va q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded atom pl ∗
        X86.regsOwn ((rb.writeReg64 dst (rb.readReg64 dst - val)).setRFlags
          (computeSub .Q64 (rb.readReg64 dst) val false rb.rflags.df).2) ∗
        X86.ptsToU64 va q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
    (hext _) (codeAtomLoaded_noReloc_sub hno hbnd heq) hpos hle15 hdec
    (rb' := (rb.writeReg64 dst (rb.readReg64 dst - val)).setRFlags (computeSub .Q64 (rb.readReg64 dst) val false rb.rflags.df).2)
    (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      subst hrb
      have ha : X86.evalAddr s (baseDispAddr base disp) bs.length = va := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]; exact hva
      have hrl : (AsmCore.leBytes64 val).length = 8 := AtomSep.Pure.leBytes64_length val
      rw [hrl] at hcr
      have hresEq : (computeSub .Q64 (s.readReg64 dst) val false s.rflags.df).1 = s.readReg64 dst - val := by
        unfold computeSub opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64, BitVec.sub_zero]
      have hres : X86.execInstPure (.alu .sub .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
          EvalResult.pure (((s.writeReg64 dst (s.readReg64 dst - val)).setRFlags
            (computeSub .Q64 (s.readReg64 dst) val false s.rflags.df).2).setRip
              (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))) := by
        dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize, writeRmOperand,
          CpuState.readRegSize, CpuState.writeRegSize, opSizeMask, OpSize.bytes]
        rw [ha, hcr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, read64_of_leBytes64_tls hbytes,
          hrip, bv64_add_ofNat, hresEq]; rfl
      dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hk)

private theorem step_reloc_ld32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off vaOff : Nat} {pre : List (BitVec 8)} {dst : Reg64} {q : Dfrac} {val : BitVec 32}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .pc32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hoffPre : off + pre.length = r.offset)
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hbnd : r.offset + 4 ≤ atom.bytes.length) (hlen15 : pre.length + 4 ≤ 15)
    (hadd : 4#64 + BitVec.ofInt 64 r.addend = BitVec.ofNat 64 vaOff)
    (hdec : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode (pre ++ [b0, b1, b2, b3]) =
        some (.mov .D32 (.reg dst) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }),
          pre.length + 4))
    (hperm : PreRest ⊢ X86.ptsToU32 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst (val.zeroExtend 64)) ∗
        X86.ptsToU32 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hcode := codeAtomLoaded_reloc_insn (pl := pl) (suf := []) hmem (Or.inl hkind) hnotls hoffPre hnoPre heqPre
    (fun h => absurd rfl h) (by simp) (by simpa using hbnd) (by simpa using hlen15)
  simp only [List.append_nil, hkind] at hcode
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hcode))
      (by sep_perm : _ ⊢
        ⌜X86.Obj.relocInRange .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true⌝ ∗
        (CodeAtomLoaded atom pl ∗
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend) ∗
          X86.regsOwn rb ∗ X86.ptsToU32 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F)))) ?_
  refine X86.reaches_pure_elim fun hin => ?_
  let pcR := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
  let rbs := patchCodeRelocBytes .pc32 pcR (pl.codeTargetBase r.target) r.addend
  rcases hrbs : rbs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
    first | (have hl : rbs.length = 4 := rfl; simp only [hrbs, List.length_nil, List.length_cons] at hl; omega) | skip
  have hlen : (pre ++ [b0, b1, b2, b3]).length = pre.length + 4 := by simp
  have hva : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4) +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
    have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4) = pcR + 4#64 := by
      dsimp [pcR]; rw [bv64_add_ofNat, ← hoffPre, show off + (pre.length + 4) = off + pre.length + 4 by omega, ← bv64_add_ofNat]
    rw [hpc, ← hrbs]; exact pc32_target_eq hin hadd
  rw [show patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = [b0, b1, b2, b3] from hrbs]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3]) ∗ X86.regsOwn rb ∗
    X86.ptsToU32 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ _) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
    (hext _) (X86.Entails.refl _) (by omega) (by omega) (by rw [hlen]; exact hdec b0 b1 b2 b3)
    (rb' := rb.writeReg64 dst (val.zeroExtend 64)) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      subst hrb
      have ha : X86.evalAddr s { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }
          (pre ++ [b0, b1, b2, b3]).length = pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
        simp only [X86.evalAddr, X86.evalEffectiveOffset, ↓reduceIte, hrip, hlen]; exact hva
      have hrl : (AsmCore.leBytes32 val).length = 4 := AtomSep.Pure.leBytes32_length val
      rw [hrl] at hcr
      dsimp only [execInstPure, execInstWithSvc, readOperand, readOpSize, writeRmOperand,
        CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
      rw [ha, hcr]
      have htr : ((val.zeroExtend 64).truncate 32).zeroExtend 64 = val.zeroExtend 64 := by
        rw [show (val.zeroExtend 64).truncate 32 = val by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, read32_of_leBytes32_tls hbytes,
        htr, hrip, hlen, bv64_add_ofNat, show off + (pre.length + 4) = off + pre.length + 4 by omega]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      exact X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
        (CodeAtomLoaded atom pl ∗ X86.regsOwn _ ∗
          X86.ptsToU32 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F) ∗ _)
        (X86.sepConj_elim_left _ _)) hk)

private theorem step_reloc_abs32_mov32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off : Nat} {pre : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hsimple : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .abs32) (hadd : r.addend = 0)
    (hoffPre : off + pre.length = r.offset)
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hbnd : r.offset + 4 ≤ atom.bytes.length) (hlen15 : pre.length + 4 ≤ 15)
    (hdec : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode (pre ++ [b0, b1, b2, b3]) =
        some (.mov .D32 (.reg dst) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), pre.length + 4))
    (hk : (pl.codeTargetBase r.target).toNat < 2 ^ 32 →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
        (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst (pl.codeTargetBase r.target)) ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ F) post := by
  have hcode := codeAtomLoaded_abs32_insn (pl := pl) hsimple hmem hkind hadd hoffPre hnoPre heqPre hbnd hlen15
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hcode))
      (X86.Entails.of_eq (by rw [X86.sepConj_comm (CodeAtomLoaded atom pl), X86.sepConj_assoc])))) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b0 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b1 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b2 => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun b3 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hval => ?_
  have hlt32 : (pl.codeTargetBase r.target).toNat < 2 ^ 32 := by
    rw [← hval, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).isLt (by decide))]
    exact (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).isLt
  have hlen : (pre ++ [b0, b1, b2, b3]).length = pre.length + 4 := by simp
  have hst := step_mov_reg32_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)
    (bs := pre ++ [b0, b1, b2, b3]) (dst := dst) (rb := rb) (hext _) (by omega) (by omega) (by rw [hlen]; exact hdec b0 b1 b2 b3)
  have htr : (((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64).truncate 32).zeroExtend 64 =
      pl.codeTargetBase r.target := by
    rw [show ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64).truncate 32 =
        X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]]
    exact hval
  rw [hlen, bv64_add_ofNat, show off + (pre.length + 4) = off + pre.length + 4 by omega, htr] at hst
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3]) ∗ X86.regsOwn rb ∗ _) ?_
  exact X86.Reaches.step_code_in_ctx (X86.Entails.refl _) hst
    (X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst (pl.codeTargetBase r.target)) ∗ F) ∗ _)
      (X86.sepConj_elim_left _ _)) (hk hlt32))

private theorem decode_mov_rip32_ebx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x89#8, 0x1d#8, b0, b1, b2, b3] =
      some (.mov .D32 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rbx), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem ptsTo_phdr_slice {addr : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo addr .discarded bs ⊢
      X86.ptsTo (addr + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  have h1 := X86.ptsTo_split (addr := addr) (q := .discarded) (bs := bs) (k := off) (by omega) h264
  have h2 := X86.ptsTo_split (addr := addr + BitVec.ofNat 64 off) (q := .discarded) (bs := bs.drop off) (k := len)
    (by simp; omega) (by simp; omega)
  rw [h1, h2]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem bv8_getLsbD_ge (x : BitVec 8) {k : Nat} (hk : 8 ≤ k) : x.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))

private theorem ptsToU32_of_bytes4 {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} (h4 : bs.length = 4) :
    X86.ptsTo addr q bs = X86.ptsToU32 addr q (X86.Obj.word32OfBytesLE bs 0) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h4
  change X86.ptsTo addr q [b0, b1, b2, b3] = X86.ptsTo addr q (AsmCore.leBytes32 (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0))
  congr 1; unfold AsmCore.leBytes32; rw [← bv32_append_eq_word32OfBytesLE]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega, ↓reduceIte, show 16 + i - 8 - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 8 - 8 < 8) by omega,
      ↓reduceIte, show 24 + i - 8 - 8 - 8 = i by omega]

private theorem ptsToU64_of_bytes8 {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    X86.ptsTo addr q bs = X86.ptsToU64 addr q (X86.Obj.word64OfBytesLE bs 0) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  change X86.ptsTo addr q [b0, b1, b2, b3, b4, b5, b6, b7] =
    X86.ptsTo addr q (AsmCore.leBytes64 (X86.Obj.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0))
  congr 1; unfold AsmCore.leBytes64 X86.Obj.word64OfBytesLE
  have hlo : X86.Obj.word32OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 = b3 ++ b2 ++ b1 ++ b0 := by
    rw [bv32_append_eq_word32OfBytesLE]; rfl
  have hhi : X86.Obj.word32OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 4 = b7 ++ b6 ++ b5 ++ b4 := by
    rw [bv32_append_eq_word32OfBytesLE]; rfl
  simp only [Nat.zero_add, hlo, hhi, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add])
  · simp only [show i < 32 by omega, ↓reduceIte]
  · simp only [show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega, hi, ↓reduceIte]
  · simp only [show 16 + i < 32 by omega, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show 16 + i - 8 - 8 = i by omega, hi, ↓reduceIte]
  · simp only [show 24 + i < 32 by omega, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
      show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega, ↓reduceIte]
  · simp only [show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega, hi, ↓reduceIte]
  · simp only [show ¬(40 + i < 32) by omega, show ¬(40 + i - 32 < 8) by omega, 
      show 40 + i - 32 - 8 = i by omega, hi, ↓reduceIte]
  · simp only [show ¬(48 + i < 32) by omega, show ¬(48 + i - 32 < 8) by omega, show ¬(48 + i - 32 - 8 < 8) by omega,
      show 48 + i - 32 - 8 - 8 = i by omega, hi, ↓reduceIte]
  · simp only [show ¬(56 + i < 32) by omega, show ¬(56 + i - 32 < 8) by omega, show ¬(56 + i - 32 - 8 < 8) by omega,
      show ¬(56 + i - 32 - 8 - 8 < 8) by omega, show 56 + i - 32 - 8 - 8 - 8 = i by omega, ↓reduceIte]

/-- Program-header scan loop of `__init_tls` (`0x36..0x8d` -> `0xcf`) when no `PT_TLS` exists. -/
private theorem rflags_df_with_cf (rf : RFlags) (b : Bool) :
    ({ rf with cf := b } : RFlags).df = rf.df := rfl

private theorem init_tls_phdr_loop {cfg : RunCfg} {pl : LinkPlacement}
    {phdrAddr : BitVec 64} {phnum : Nat} {phdrBytes : List (BitVec 8)}
    {Frame : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hnotls : ∀ r' ∈ init_tlsAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hdefBase : pl.codeTargetBase (.sym "__default_stacksize" false) = pl.symAddr "__default_stacksize")
    (_hphnum : phnum < 2 ^ 64) (hlen : phdrBytes.length = 56 * phnum)
    (h264 : phdrBytes.length ≤ 2 ^ 64)
    (hnoTls : ∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (rsp0 rbp0 r12_0 r13_0 r15_0 : BitVec 64)
    (hk' : ∀ (rbE : X86Regs) (defStack' : BitVec 32),
      rbE.readReg64 .rsp = rsp0 → rbE.readReg64 .rbp = rbp0 →
      rbE.readReg64 .r12 = r12_0 → rbE.readReg64 .r13 = r13_0 →
      rbE.readReg64 .r15 = r15_0 → rbE.rflags.df = false →
      X86.Reaches cfg (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0xcf)
        (CodeAtomLoaded init_tlsAtom pl ∗ X86.regsOwn rbE ∗
          X86.ptsToU32 (pl.symAddr "__default_stacksize") .full defStack' ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗ Frame) post) :
    ∀ (rem i : Nat) (rb : X86Regs) (defStack : BitVec 32),
      1 ≤ rem → i + rem = phnum →
      rb.readReg64 .r11 = phdrAddr + BitVec.ofNat 64 (56 * i) →
      rb.readReg64 .rcx = BitVec.ofNat 64 rem →
      rb.readReg64 .rdi = 56#64 →
      rb.readReg64 .rdx = 0#64 →
      rb.readReg64 .r8 = 0#64 →
      rb.readReg64 .r10 = 0x800000#64 →
      rb.readReg64 .r9 = defStack.zeroExtend 64 →
      rb.readReg64 .rsp = rsp0 → rb.readReg64 .rbp = rbp0 →
      rb.readReg64 .r12 = r12_0 → rb.readReg64 .r13 = r13_0 →
      rb.readReg64 .r15 = r15_0 → rb.rflags.df = false →
      X86.Reaches cfg (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0x36)
        (CodeAtomLoaded init_tlsAtom pl ∗ X86.regsOwn rb ∗
          X86.ptsToU32 (pl.symAddr "__default_stacksize") .full defStack ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗ Frame) post := by
  have hinitTlsLen := init_tlsAtom_len
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro i rb defStack _ hi hr11 hrcx hrdi hrdx hr8 hr10 hr9 hrsp hrbp hr12 hr13 hr15 hdf
    let base := pl.atomAddr init_tlsAtom.id
    have hphdrDup : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
        X86.ptsTo phdrAddr .discarded phdrBytes ∗ X86.ptsTo phdrAddr .discarded phdrBytes :=
      X86.Entails.of_eq (X86.pers_dup _)
    have hpull : ∀ {A B C D : X86.SepProp}, (B ⊢ D ∗ B) → (A ∗ B ∗ C ⊢ D ∗ (A ∗ B ∗ C)) := by
      intro A B C D hB
      refine X86.Entails.trans (X86.sepConj_mono_right A (X86.sepConj_mono_left C hB)) ?_
      exact X86.Entails.of_eq (by
        rw [X86.sepConj_assoc D B C, ← X86.sepConj_assoc A D (B ∗ C), X86.sepConj_comm A D, X86.sepConj_assoc D A (B ∗ C)])
    have h56 : ∀ (rbT : X86Regs) (defStack' : BitVec 32),
        rbT.readReg64 .r11 = phdrAddr + BitVec.ofNat 64 (56 * i) →
        rbT.readReg64 .rcx = BitVec.ofNat 64 (rem' + 1) →
        rbT.readReg64 .rdi = 56#64 → rbT.readReg64 .rdx = 0#64 →
        rbT.readReg64 .r8 = 0#64 → rbT.readReg64 .r10 = 0x800000#64 →
        rbT.readReg64 .r9 = defStack'.zeroExtend 64 →
        rbT.readReg64 .rsp = rsp0 → rbT.readReg64 .rbp = rbp0 →
        rbT.readReg64 .r12 = r12_0 → rbT.readReg64 .r13 = r13_0 →
        rbT.readReg64 .r15 = r15_0 → rbT.rflags.df = false →
        X86.Reaches cfg (base + BitVec.ofNat 64 0x56)
          (CodeAtomLoaded init_tlsAtom pl ∗ X86.regsOwn rbT ∗
            X86.ptsToU32 (pl.symAddr "__default_stacksize") .full defStack' ∗
            X86.ptsTo phdrAddr .discarded phdrBytes ∗ Frame) post := by
      intro rbT defStack' hr11T hrcxT hrdiT hrdxT hr8T hr10T hr9T hrspT hrbpT hr12T hr13T hr15T hdfT
      -- 0x56: add r11, rdi; 0x59: dec rcx; 0x5c: jne 0x36
      have ha56 := step_add64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x56) (bs := [0x49#8, 0x01#8, 0xfb#8])
        (dst := .r11) (src := .rdi) (rb := rbT) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at ha56
      refine step_atom_reg (off := 0x56) (nextOff := 0x59) rfl (by rw [hinitTlsLen]; decide) rfl ha56 ?_
      let rbT1 := (rbT.writeReg64 .r11 (rbT.readReg64 .r11 + rbT.readReg64 .rdi)).setRFlags
        (computeAdd .Q64 (rbT.readReg64 .r11) (rbT.readReg64 .rdi) false rbT.rflags.df).2
      have hd59 := step_dec64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x59) (bs := [0x48#8, 0xff#8, 0xc9#8])
        (r := .rcx) (rb := rbT1) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at hd59
      refine step_atom_reg (off := 0x59) (nextOff := 0x5c) rfl (by rw [hinitTlsLen]; decide) rfl hd59 ?_
      let rbT2 := (rbT1.writeReg64 .rcx (rbT1.readReg64 .rcx - 1#64)).setRFlags
        { (computeSub .Q64 (rbT1.readReg64 .rcx) 1#64 false rbT1.rflags.df).2 with cf := rbT1.rflags.cf }
      have hrcx2 : rbT2.readReg64 .rcx = BitVec.ofNat 64 rem' := by
        simp only [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_of_ne,
          ne_eq, reduceCtorEq, not_false_eq_true, hrcxT]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hzf2 : rbT2.rflags.zf = decide (rem' = 0) := by
        have hrcx1 : rbT1.readReg64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
          simp [rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrcxT]
        change (computeSub .Q64 (rbT1.readReg64 .rcx) 1#64 false rbT1.rflags.df).2.zf = decide (rem' = 0)
        rw [hrcx1]; unfold computeSub opSizeMask
        simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64, BitVec.sub_zero]
        have hsub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [hsub]; by_cases hz : rem' = 0 <;> simp [hz]
        intro hEq; have htn := congrArg BitVec.toNat hEq; simp [BitVec.toNat_ofNat] at htn; omega
      have hdfT2 : rbT2.rflags.df = false := by
        dsimp only [rbT2]; rw [rflags_df_setRFlags, rflags_df_with_cf, computeSub_df]
        dsimp only [rbT1]; rw [rflags_df_setRFlags, computeAdd_df]
        exact hdfT
      have hj5c := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x5c) (bs := [0x75#8, 0xd8#8])
        (cc := .ne) (disp := 0xffffffffffffffd8#64) (rb := rbT2) (hext _) (by decide) (by decide) (by decide)
      cases rem' with
      | zero =>
        simp only [List.length_cons, List.length_nil, evalCond, hzf2, decide_true, Bool.not_true, bv64_add_ofNat] at hj5c
        refine step_atom_reg (off := 0x5c) (nextOff := 0x5e) rfl (by rw [hinitTlsLen]; decide) rfl hj5c ?_
        -- 0x5e: jmp 0x8d; 0x8d: test rdx, rdx; 0x90: je 0xcf
        have hj5e := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x5e) (bs := [0xeb#8, 0x2d#8])
          (disp := 0x2d#64) (rb := rbT2) (hext _) (by decide) (by decide) (by decide)
        have h5epc : base + BitVec.ofNat 64 0x5e + BitVec.ofNat 64 2 + 0x2d#64 = base + BitVec.ofNat 64 0x8d := by
          rw [bv64_add_ofNat, bv64_add_ofNat]
        simp only [List.length_cons, List.length_nil, h5epc] at hj5e
        refine step_atom_reg (off := 0x5e) (nextOff := 0x8d) rfl (by rw [hinitTlsLen]; decide) rfl hj5e ?_
        have ht8d := step_test64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x8d) (bs := [0x48#8, 0x85#8, 0xd2#8])
          (r := .rdx) (rb := rbT2) (hext _) (by decide) (by decide) (by decide)
        rw [bv64_add_ofNat] at ht8d
        refine step_atom_reg_af (off := 0x8d) rfl (by rw [hinitTlsLen]; decide) rfl ht8d fun rbT3 hag3 => ?_
        have hzf3 : rbT3.rflags.zf = true := by
          have hz := (hag3.2.2.1.2.2.2.1 rfl).symm; rw [hz]
          have hrdx2 : rbT2.readReg64 .rdx = 0#64 := by
            simp only [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdxT]
          simp [X86Regs.setRFlags, hrdx2, computeLogicFlags]
        have hj90 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x90) (bs := [0x74#8, 0x3d#8])
          (cc := .e) (disp := 0x3d#64) (rb := rbT3) (hext _) (by decide) (by decide) (by decide)
        have h90pc : base + BitVec.ofNat 64 0x90 + BitVec.ofNat 64 2 + 0x3d#64 = base + BitVec.ofNat 64 0xcf := by
          rw [bv64_add_ofNat, bv64_add_ofNat]
        simp only [List.length_cons, List.length_nil, evalCond, hzf3, ↓reduceIte, h90pc] at hj90
        refine step_atom_reg (off := 0x90) (nextOff := 0xcf) rfl (by rw [hinitTlsLen]; decide) rfl hj90 ?_
        refine hk' rbT3 defStack' ?_ ?_ ?_ ?_ ?_ ?_
        · rw [agreeExcept_af_regs hag3 .rsp]; simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrspT]
        · rw [agreeExcept_af_regs hag3 .rbp]; simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrbpT]
        · rw [agreeExcept_af_regs hag3 .r12]; simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr12T]
        · rw [agreeExcept_af_regs hag3 .r13]; simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr13T]
        · rw [agreeExcept_af_regs hag3 .r15]; simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr15T]
        · rw [agreeExcept_af_df hag3, rflags_df_setRFlags, computeLogicFlags_df]; exact hdfT2
      | succ rem'' =>
        have h5cpc : base + BitVec.ofNat 64 0x5c + BitVec.ofNat 64 2 + 0xffffffffffffffd8#64 = base + BitVec.ofNat 64 0x36 := by
          rw [bv64_add_ofNat, BitVec.add_assoc]; rfl
        simp only [List.length_cons, List.length_nil, evalCond, hzf2, Nat.succ_ne_zero, decide_false, Bool.not_false, ↓reduceIte, h5cpc] at hj5c
        refine step_atom_reg (off := 0x5c) (nextOff := 0x36) rfl (by rw [hinitTlsLen]; decide) rfl hj5c ?_
        refine ih (i + 1) rbT2 defStack' (by omega) (by omega) ?_ hrcx2
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdiT])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdxT])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr8T])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr10T])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr9T])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrspT])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrbpT])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr12T])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr13T])
          (by simp [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr15T]) hdfT2
        simp only [rbT2, rbT1, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
          ne_eq, reduceCtorEq, not_false_eq_true, hr11T, hrdiT, bv64_add_ofNat]
        congr 2
    -- 0x36: mov ebx, DWORD PTR [r11]
    have hptSlice : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
        X86.ptsToU32 (phdrAddr + BitVec.ofNat 64 (56 * i)) .discarded (X86.Obj.word32OfBytesLE phdrBytes (56 * i)) ∗
        X86.ptsTo phdrAddr .discarded phdrBytes := by
      refine X86.Entails.trans hphdrDup (X86.sepConj_mono_left _ ?_)
      have hs := ptsTo_phdr_slice (addr := phdrAddr) (bs := phdrBytes) (off := 56 * i) (len := 4) (by omega) h264
      have hlen4 : ((phdrBytes.drop (56 * i)).take 4).length = 4 := by simp; omega
      rw [ptsToU32_of_bytes4 hlen4] at hs
      have hw : X86.Obj.word32OfBytesLE ((phdrBytes.drop (56 * i)).take 4) 0 = X86.Obj.word32OfBytesLE phdrBytes (56 * i) := by
        unfold X86.Obj.word32OfBytesLE
        simp only [Nat.add_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
          show (0 < 4) = true by decide, show (1 < 4) = true by decide,
          show (2 < 4) = true by decide, show (3 < 4) = true by decide, ↓reduceIte]
      rwa [hw] at hs
    let pType := X86.Obj.word32OfBytesLE phdrBytes (56 * i)
    refine step_atom_ld32 (off := 0x36) (bs := [0x41#8, 0x8b#8, 0x1b#8]) (dst := .rbx) (base := .r11)
      (disp := 0#64) (va := phdrAddr + BitVec.ofNat 64 (56 * i)) (val := pType) (q := .discarded)
      hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide) (by simp [hr11])
      (hpull hptSlice) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
    let rb1 := rb.writeReg64 .rbx (pType.zeroExtend 64)
    -- 0x39: cmp ebx, 6; 0x3c: jne 0x43
    have hc39 := step_cmp32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x39) (imm := 6#64)
      (bs := [0x83#8, 0xfb#8, 0x06#8]) (r := .rbx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hc39
    refine step_atom_reg (off := 0x39) (nextOff := 0x3c) rfl (by rw [hinitTlsLen]; decide) rfl hc39 ?_
    let rb2 := rb1.setRFlags (computeSub .D32 (((rb1.readReg64 .rbx).truncate 32).zeroExtend 64) (6#64 &&& 0xffffffff#64) false rb1.rflags.df).2
    have hzf6 : rb2.rflags.zf = decide (pType = 6#32) := by
      change (computeSub .D32 (((pType.zeroExtend 64).truncate 32).zeroExtend 64) (6#64 &&& 0xffffffff#64) false rb1.rflags.df).2.zf = _
      have htr : (pType.zeroExtend 64).truncate 32 = pType := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, BitVec.zeroExtend, hk]
      rw [htr]; unfold computeSub opSizeMask
      simp only [Bool.false_eq_true, ↓reduceIte, bv32_and_mask32, BitVec.sub_zero]
      change decide (((pType.zeroExtend 64 - 6#64) &&& 0xffffffff#64) = 0#64) = decide (pType = 6#32)
      by_cases h6 : pType = 6#32
      · rw [h6]; decide
      · simp only [h6, decide_false, decide_eq_false_iff_not]; intro hEq
        apply h6; apply BitVec.eq_of_toNat_eq
        have htn := congrArg BitVec.toNat hEq; have hlt := pType.isLt
        have hsub : (pType.zeroExtend 64 - 6#64 &&& 0xffffffff#64).toNat = (pType.toNat + 2 ^ 32 - 6) % 2 ^ 32 := by
          rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth,
            show (0xffffffff#64 : BitVec 64).toNat = 4294967295 by rfl, Nat.and_two_pow_sub_one_eq_mod _ 32]
          simp only [BitVec.toNat_ofNat]; omega
        rw [hsub] at htn; simp only [BitVec.toNat_ofNat] at htn ⊢; omega
    have hdf2 : rb2.rflags.df = false := by
      dsimp only [rb2, rb1]; rw [rflags_df_setRFlags, computeSub_df, rflags_df_writeReg64]; exact hdf
    have hj3c := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x3c) (bs := [0x75#8, 0x05#8])
      (cc := .ne) (disp := 5#64) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    by_cases h6 : pType = 6#32
    · -- PT_PHDR: 0x3e mov rax, rsi; 0x41 jmp 0x52; 0x52 sub rax, [r11+0x10] -> 0x56
      simp only [List.length_cons, List.length_nil, evalCond, hzf6, h6, decide_true, Bool.not_true, bv64_add_ofNat] at hj3c
      refine step_atom_reg (off := 0x3c) (nextOff := 0x3e) rfl (by rw [hinitTlsLen]; decide) rfl hj3c ?_
      have hm3e := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x3e) (bs := [0x48#8, 0x89#8, 0xf0#8])
        (dst := .rax) (src := .rsi) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at hm3e
      refine step_atom_reg (off := 0x3e) (nextOff := 0x41) rfl (by rw [hinitTlsLen]; decide) rfl hm3e ?_
      let rb3 := rb2.writeReg64 .rax (rb2.readReg64 .rsi)
      have hj41 := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x41) (bs := [0xeb#8, 0x0f#8])
        (disp := 0xf#64) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have h41pc : base + BitVec.ofNat 64 0x41 + BitVec.ofNat 64 2 + 0xf#64 = base + BitVec.ofNat 64 0x52 := by
        rw [bv64_add_ofNat, bv64_add_ofNat]
      simp only [List.length_cons, List.length_nil, h41pc] at hj41
      refine step_atom_reg (off := 0x41) (nextOff := 0x52) rfl (by rw [hinitTlsLen]; decide) rfl hj41 ?_
      let pvaddr := X86.Obj.word64OfBytesLE ((phdrBytes.drop (56 * i + 0x10)).take 8) 0
      have hvSlice : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
          X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * i) + 0x10#64) .discarded pvaddr ∗
          X86.ptsTo phdrAddr .discarded phdrBytes := by
        refine X86.Entails.trans hphdrDup (X86.sepConj_mono_left _ ?_)
        have hs := ptsTo_phdr_slice (addr := phdrAddr) (bs := phdrBytes) (off := 56 * i + 0x10) (len := 8) (by omega) h264
        have hlen8 : ((phdrBytes.drop (56 * i + 0x10)).take 8).length = 8 := by simp only [List.length_take, List.length_drop, hlen]; omega
        rw [ptsToU64_of_bytes8 hlen8, ← bv64_add_ofNat] at hs; exact hs
      refine step_atom_sub64_mem (off := 0x52) (bs := [0x49#8, 0x2b#8, 0x43#8, 0x10#8]) (dst := .rax)
        (base := .r11) (disp := 0x10#64) (va := phdrAddr + BitVec.ofNat 64 (56 * i) + 0x10#64) (val := pvaddr) (q := .discarded)
        hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr11]) (hpull hvSlice) ?_
      refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
      refine h56 _ defStack
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr11])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrcx])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdi])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdx])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr8])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr10])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr9])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrsp])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrbp])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr12])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr13])
        (by simp [rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hr15])
        (by rw [rflags_df_setRFlags, computeSub_df]; dsimp only [rb3]; rw [rflags_df_writeReg64]; exact hdf2)
    · -- pType ≠ 6: 0x43 test r8, r8; 0x46 je 0x60; 0x60 cmp ebx, 7; 0x63 cmove rdx, r11; 0x67 cmp ebx, PT_GNU_STACK
      have h3cpc : base + BitVec.ofNat 64 0x3c + BitVec.ofNat 64 2 + 5#64 = base + BitVec.ofNat 64 0x43 := by
        rw [bv64_add_ofNat, bv64_add_ofNat]
      simp only [List.length_cons, List.length_nil, evalCond, hzf6, h6, decide_false, Bool.not_false, ↓reduceIte, h3cpc] at hj3c
      refine step_atom_reg (off := 0x3c) (nextOff := 0x43) rfl (by rw [hinitTlsLen]; decide) rfl hj3c ?_
      have ht43 := step_test64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x43) (bs := [0x4d#8, 0x85#8, 0xc0#8])
        (r := .r8) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at ht43
      refine step_atom_reg_af (off := 0x43) rfl (by rw [hinitTlsLen]; decide) rfl ht43 fun rb3 hag3 => ?_
      have hzf3 : rb3.rflags.zf = true := by
        have hz := (hag3.2.2.1.2.2.2.1 rfl).symm; rw [hz]
        have hr8_2 : rb2.readReg64 .r8 = 0#64 := by
          simp only [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr8]
        simp [X86Regs.setRFlags, hr8_2, computeLogicFlags]
      have hj46 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x46) (bs := [0x74#8, 0x18#8])
        (cc := .e) (disp := 0x18#64) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have h46pc : base + BitVec.ofNat 64 0x46 + BitVec.ofNat 64 2 + 0x18#64 = base + BitVec.ofNat 64 0x60 := by
        rw [bv64_add_ofNat, bv64_add_ofNat]
      simp only [List.length_cons, List.length_nil, evalCond, hzf3, ↓reduceIte, h46pc] at hj46
      refine step_atom_reg (off := 0x46) (nextOff := 0x60) rfl (by rw [hinitTlsLen]; decide) rfl hj46 ?_
      have hrbx3 : rb3.readReg64 .rbx = pType.zeroExtend 64 := by
        rw [agreeExcept_af_regs hag3 .rbx]; simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_self]
      have hdf3 : rb3.rflags.df = false := by
        rw [agreeExcept_af_df hag3, rflags_df_setRFlags, computeLogicFlags_df]; exact hdf2
      -- 0x60: cmp ebx, 7 (false by hnoTls!)
      have hc60 := step_cmp32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x60) (imm := 7#64)
        (bs := [0x83#8, 0xfb#8, 0x07#8]) (r := .rbx) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at hc60
      refine step_atom_reg (off := 0x60) (nextOff := 0x63) rfl (by rw [hinitTlsLen]; decide) rfl hc60 ?_
      let rb4 := rb3.setRFlags (computeSub .D32 (((rb3.readReg64 .rbx).truncate 32).zeroExtend 64) (7#64 &&& 0xffffffff#64) false rb3.rflags.df).2
      have hzf7 : rb4.rflags.zf = false := by
        have hne7 : pType ≠ 7#32 := hnoTls i (by omega)
        change (computeSub .D32 (((rb3.readReg64 .rbx).truncate 32).zeroExtend 64) (7#64 &&& 0xffffffff#64) false rb3.rflags.df).2.zf = false
        rw [hrbx3, show (pType.zeroExtend 64).truncate 32 = pType by
          apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, BitVec.zeroExtend, hk]]
        unfold computeSub opSizeMask
        simp only [Bool.false_eq_true, ↓reduceIte, bv32_and_mask32, BitVec.sub_zero]
        change decide (((pType.zeroExtend 64 - 7#64) &&& 0xffffffff#64) = 0#64) = false
        rw [decide_eq_false_iff_not]; intro hEq; apply hne7; apply BitVec.eq_of_toNat_eq
        have htn := congrArg BitVec.toNat hEq; have hlt := pType.isLt
        have hsub : (pType.zeroExtend 64 - 7#64 &&& 0xffffffff#64).toNat = (pType.toNat + 2 ^ 32 - 7) % 2 ^ 32 := by
          rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth,
            show (0xffffffff#64 : BitVec 64).toNat = 4294967295 by rfl, Nat.and_two_pow_sub_one_eq_mod _ 32]
          simp only [BitVec.toNat_ofNat]; omega
        rw [hsub] at htn; simp only [BitVec.toNat_ofNat] at htn ⊢; omega
      -- 0x63: cmove rdx, r11 (not moved!)
      have hcm63 := step_cmov64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x63) (bs := [0x49#8, 0x0f#8, 0x44#8, 0xd3#8])
        (cc := .e) (dst := .rdx) (src := .r11) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simp only [List.length_cons, List.length_nil, evalCond, hzf7, bv64_add_ofNat] at hcm63
      refine step_atom_reg (off := 0x63) (nextOff := 0x67) rfl (by rw [hinitTlsLen]; decide) rfl hcm63 ?_
      -- 0x67: cmp ebx, 0x6474e551; 0x6d: jne 0x56
      have hc67 := step_cmp32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x67) (imm := 0x6474e551#64)
        (bs := [0x81#8, 0xfb#8, 0x51#8, 0xe5#8, 0x74#8, 0x64#8]) (r := .rbx) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      rw [bv64_add_ofNat] at hc67
      refine step_atom_reg (off := 0x67) (nextOff := 0x6d) rfl (by rw [hinitTlsLen]; decide) rfl hc67 ?_
      let rb5 := rb4.setRFlags (computeSub .D32 (((rb4.readReg64 .rbx).truncate 32).zeroExtend 64) (0x6474e551#64 &&& 0xffffffff#64) false rb4.rflags.df).2
      have hreg5 : ∀ r, r ≠ .rbx → rb5.readReg64 r = rb.readReg64 r := by
        intro r hr
        dsimp only [rb5, rb4]; rw [readReg64_setRFlags, readReg64_setRFlags, agreeExcept_af_regs hag3 r, readReg64_setRFlags]
        dsimp only [rb2, rb1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hr.symm]
      have hdf5 : rb5.rflags.df = false := by
        dsimp only [rb5, rb4]; rw [rflags_df_setRFlags, computeSub_df, rflags_df_setRFlags, computeSub_df]; exact hdf3
      have hj6d := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x6d) (bs := [0x75#8, 0xe7#8])
        (cc := .ne) (disp := 0xffffffffffffffe7#64) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      by_cases hgs : rb5.rflags.zf = false
      · have h6dpc : base + BitVec.ofNat 64 0x6d + BitVec.ofNat 64 2 + 0xffffffffffffffe7#64 = base + BitVec.ofNat 64 0x56 := by
          rw [bv64_add_ofNat, BitVec.add_assoc]; rfl
        simp only [List.length_cons, List.length_nil, evalCond, hgs, Bool.not_false, ↓reduceIte, h6dpc] at hj6d
        refine step_atom_reg (off := 0x6d) (nextOff := 0x56) rfl (by rw [hinitTlsLen]; decide) rfl hj6d ?_
        exact h56 rb5 defStack (by rw [hreg5 .r11 (by decide), hr11]) (by rw [hreg5 .rcx (by decide), hrcx])
          (by rw [hreg5 .rdi (by decide), hrdi]) (by rw [hreg5 .rdx (by decide), hrdx])
          (by rw [hreg5 .r8 (by decide), hr8]) (by rw [hreg5 .r10 (by decide), hr10])
          (by rw [hreg5 .r9 (by decide), hr9]) (by rw [hreg5 .rsp (by decide), hrsp])
          (by rw [hreg5 .rbp (by decide), hrbp]) (by rw [hreg5 .r12 (by decide), hr12])
          (by rw [hreg5 .r13 (by decide), hr13]) (by rw [hreg5 .r15 (by decide), hr15]) hdf5
      · have hzfT : rb5.rflags.zf = true := by revert hgs; cases rb5.rflags.zf <;> simp
        simp only [List.length_cons, List.length_nil, evalCond, hzfT, Bool.not_true, bv64_add_ofNat] at hj6d
        refine step_atom_reg (off := 0x6d) (nextOff := 0x6f) rfl (by rw [hinitTlsLen]; decide) rfl hj6d ?_
        -- PT_GNU_STACK: 0x6f mov rbx, [r11+0x28]; 0x73 mov r14d, r9d; 0x76 cmp rbx, r14; 0x79 jbe 0x56
        let pmemsz := X86.Obj.word64OfBytesLE ((phdrBytes.drop (56 * i + 0x28)).take 8) 0
        have hmSlice : X86.ptsTo phdrAddr .discarded phdrBytes ⊢
            X86.ptsToU64 (phdrAddr + BitVec.ofNat 64 (56 * i) + 0x28#64) .discarded pmemsz ∗
            X86.ptsTo phdrAddr .discarded phdrBytes := by
          refine X86.Entails.trans hphdrDup (X86.sepConj_mono_left _ ?_)
          have hs := ptsTo_phdr_slice (addr := phdrAddr) (bs := phdrBytes) (off := 56 * i + 0x28) (len := 8) (by omega) h264
          have hlen8 : ((phdrBytes.drop (56 * i + 0x28)).take 8).length = 8 := by simp only [List.length_take, List.length_drop, hlen]; omega
          rw [ptsToU64_of_bytes8 hlen8, ← bv64_add_ofNat] at hs; exact hs
        refine step_atom_ld64 (off := 0x6f) (bs := [0x49#8, 0x8b#8, 0x5b#8, 0x28#8]) (dst := .rbx) (base := .r11)
          (disp := 0x28#64) (va := phdrAddr + BitVec.ofNat 64 (56 * i) + 0x28#64) (val := pmemsz) (q := .discarded)
          hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
          (by rw [hreg5 .r11 (by decide), hr11]) (hpull hmSlice) ?_
        refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
        let rb6 := rb5.writeReg64 .rbx pmemsz
        have hm73 := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x73) (bs := [0x45#8, 0x89#8, 0xce#8])
          (dst := .r14) (src := .r9) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
        rw [bv64_add_ofNat] at hm73
        refine step_atom_reg (off := 0x73) (nextOff := 0x76) rfl (by rw [hinitTlsLen]; decide) rfl hm73 ?_
        let rb7 := rb6.writeReg64 .r14 (((rb6.readReg64 .r9).truncate 32).zeroExtend 64)
        have hc76 := step_cmp64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x76) (bs := [0x4c#8, 0x39#8, 0xf3#8])
          (a := .rbx) (b := .r14) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
        rw [bv64_add_ofNat] at hc76
        refine step_atom_reg (off := 0x76) (nextOff := 0x79) rfl (by rw [hinitTlsLen]; decide) rfl hc76 ?_
        let rb8 := rb7.setRFlags (computeSub .Q64 (rb7.readReg64 .rbx) (rb7.readReg64 .r14) false rb7.rflags.df).2
        have hdf8 : rb8.rflags.df = false := by
          dsimp only [rb8, rb7, rb6]; rw [rflags_df_setRFlags, computeSub_df, rflags_df_writeReg64, rflags_df_writeReg64]; exact hdf5
        have hreg8 : ∀ r, r ≠ .rbx → r ≠ .r14 → rb8.readReg64 r = rb.readReg64 r := by
          intro r hbx h14
          dsimp only [rb8, rb7, rb6]
          rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h14.symm, readReg64_writeReg64_of_ne _ _ hbx.symm]
          exact hreg5 r hbx
        have hj79 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x79) (bs := [0x76#8, 0xdb#8])
          (cc := .be) (disp := 0xffffffffffffffdb#64) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
        by_cases hbe : evalCond .be rb8.rflags = true
        · have h79pc : base + BitVec.ofNat 64 0x79 + BitVec.ofNat 64 2 + 0xffffffffffffffdb#64 = base + BitVec.ofNat 64 0x56 := by
            rw [bv64_add_ofNat, BitVec.add_assoc]; rfl
          simp only [List.length_cons, List.length_nil, hbe, ↓reduceIte, h79pc] at hj79
          refine step_atom_reg (off := 0x79) (nextOff := 0x56) rfl (by rw [hinitTlsLen]; decide) rfl hj79 ?_
          exact h56 rb8 defStack
            (by rw [hreg8 .r11 (by decide) (by decide), hr11])
            (by rw [hreg8 .rcx (by decide) (by decide), hrcx])
            (by rw [hreg8 .rdi (by decide) (by decide), hrdi])
            (by rw [hreg8 .rdx (by decide) (by decide), hrdx])
            (by rw [hreg8 .r8 (by decide) (by decide), hr8])
            (by rw [hreg8 .r10 (by decide) (by decide), hr10])
            (by rw [hreg8 .r9 (by decide) (by decide), hr9])
            (by rw [hreg8 .rsp (by decide) (by decide), hrsp])
            (by rw [hreg8 .rbp (by decide) (by decide), hrbp])
            (by rw [hreg8 .r12 (by decide) (by decide), hr12])
            (by rw [hreg8 .r13 (by decide) (by decide), hr13])
            (by rw [hreg8 .r15 (by decide) (by decide), hr15]) hdf8
        · have hbeF : evalCond .be rb8.rflags = false := Bool.eq_false_iff.mpr hbe
          simp only [List.length_cons, List.length_nil, hbeF, bv64_add_ofNat] at hj79
          refine step_atom_reg (off := 0x79) (nextOff := 0x7b) rfl (by rw [hinitTlsLen]; decide) rfl hj79 ?_
          have hc7b := step_cmp64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x7b) (bs := [0x4c#8, 0x39#8, 0xd3#8])
            (a := .rbx) (b := .r10) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
          rw [bv64_add_ofNat] at hc7b
          refine step_atom_reg (off := 0x7b) (nextOff := 0x7e) rfl (by rw [hinitTlsLen]; decide) rfl hc7b ?_
          let rb9 := rb8.setRFlags (computeSub .Q64 (rb8.readReg64 .rbx) (rb8.readReg64 .r10) false rb8.rflags.df).2
          have hcm7e := step_cmov64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0x7e) (bs := [0x49#8, 0x0f#8, 0x43#8, 0xda#8])
            (cc := .ae) (dst := .rbx) (src := .r10) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
          rw [bv64_add_ofNat] at hcm7e
          refine step_atom_reg (off := 0x7e) (nextOff := 0x82) rfl (by rw [hinitTlsLen]; decide) rfl hcm7e ?_
          let rb10 := if evalCond .ae rb9.rflags then rb9.writeReg64 .rbx (rb9.readReg64 .r10) else rb9
          let newDef : BitVec 32 := (rb10.readReg64 .rbx).truncate 32
          refine step_reloc_st (r := { offset := 0x84, kind := .pc32, target := .sym "__default_stacksize" false, addend := -4 })
            (off := 0x82) (vaOff := 0) (pre := [0x89#8, 0x1d#8]) (suf := [])
            (oldBs := AsmCore.leBytes32 defStack) (newBs := AsmCore.leBytes32 newDef)
            (sz := .D32) (src := .reg .rbx) (val := newDef.zeroExtend 64)
            hext (by decide) rfl hnotls (by decide) rfl rfl rfl rfl
            (by rw [hinitTlsLen]; decide) (by decide) (by decide) decode_mov_rip32_ebx
            (by simp [AtomSep.Pure.leBytes32_length, OpSize.bytes])
            (by simp [AtomSep.Pure.leBytes32_length, OpSize.bytes])
            (fun s hrbS => by
              dsimp only [readOperand, readRmOperand, CpuState.readRegSize]
              have hrb := state_readReg64 hrbS .rbx
              change Except.ok (((s.readReg64 .rbx).truncate 32).zeroExtend 64) = _
              rw [hrb])
            (fun m hcw => by
              dsimp only [writeOpSize, OpSize.bytes] at hcw ⊢
              rw [hcw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write32_eq_writeBytes]
              have htr : (newDef.zeroExtend 64).truncate 32 = newDef := by
                apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, BitVec.zeroExtend, hk]
              rw [htr])
            (by rw [hdefBase, BitVec.add_zero]; exact X86.Entails.refl _) ?_
          have hm88 := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x88) (bs := [0x41#8, 0x89#8, 0xd9#8])
            (dst := .r9) (src := .rbx) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
          rw [bv64_add_ofNat] at hm88
          refine step_atom_reg (off := 0x88) (nextOff := 0x8b) rfl (by rw [hinitTlsLen]; decide) rfl hm88 ?_
          let rb11 := rb10.writeReg64 .r9 (newDef.zeroExtend 64)
          have hj8b := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x8b) (bs := [0xeb#8, 0xc9#8])
            (disp := 0xffffffffffffffc9#64) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
          have h8bpc : base + BitVec.ofNat 64 0x8b + BitVec.ofNat 64 2 + 0xffffffffffffffc9#64 = base + BitVec.ofNat 64 0x56 := by
            rw [bv64_add_ofNat, BitVec.add_assoc]; rfl
          simp only [List.length_cons, List.length_nil, h8bpc] at hj8b
          refine step_atom_reg (off := 0x8b) (nextOff := 0x56) rfl (by rw [hinitTlsLen]; decide) rfl hj8b ?_
          have hreg10 : ∀ r, r ≠ .rbx → rb10.readReg64 r = rb9.readReg64 r := by
            intro r hr; dsimp [rb10]; by_cases hc : evalCond .ae rb9.rflags = true <;> simp [hc, readReg64_writeReg64_of_ne, hr.symm]
          have h11ok : ∀ r, r ≠ .r9 → r ≠ .rbx → r ≠ .r14 → rb11.readReg64 r = rb.readReg64 r := by
            intro r h9 hbx h14
            dsimp only [rb11]; rw [readReg64_writeReg64_of_ne _ _ h9.symm, hreg10 r hbx]
            dsimp only [rb9]; rw [readReg64_setRFlags]; exact hreg8 r hbx h14
          have hdf11 : rb11.rflags.df = false := by
            have hdf9 : rb9.rflags.df = false := by
              dsimp only [rb9]; rw [rflags_df_setRFlags, computeSub_df]; exact hdf8
            dsimp only [rb11]; rw [rflags_df_writeReg64]
            dsimp only [rb10]
            by_cases hc : evalCond .ae rb9.rflags = true
            · simp only [hc, ↓reduceIte]; rw [rflags_df_writeReg64]; exact hdf9
            · simp only [hc]; exact hdf9
          rw [hdefBase, BitVec.add_zero]
          exact h56 rb11 newDef
            (by rw [h11ok .r11 (by decide) (by decide) (by decide), hr11])
            (by rw [h11ok .rcx (by decide) (by decide) (by decide), hrcx])
            (by rw [h11ok .rdi (by decide) (by decide) (by decide), hrdi])
            (by rw [h11ok .rdx (by decide) (by decide) (by decide), hrdx])
            (by rw [h11ok .r8 (by decide) (by decide) (by decide), hr8])
            (by rw [h11ok .r10 (by decide) (by decide) (by decide), hr10])
            (by simp [rb11, readReg64_writeReg64_self])
            (by rw [h11ok .rsp (by decide) (by decide) (by decide), hrsp])
            (by rw [h11ok .rbp (by decide) (by decide) (by decide), hrbp])
            (by rw [h11ok .r12 (by decide) (by decide) (by decide), hr12])
            (by rw [h11ok .r13 (by decide) (by decide) (by decide), hr13])
            (by rw [h11ok .r15 (by decide) (by decide) (by decide), hr15]) hdf11

/-- Split `builtin_tlsAtom` (336 zeroed bytes) into the exact disjoint fields needed by `__copy_tls` and `__init_tp`. -/
private theorem builtin_tls_split (mem : BitVec 64) :
    let tp := mem + 0x18#64
    X86.ptsTo mem .full (List.replicate 336 0#8) ⊢
      X86.ptsTo mem .full (List.replicate 8 0#8) ∗
      X86.ptsTo tp .full (List.replicate 8 0#8) ∗
      X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x10#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x18#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x20#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x30#64) .full (List.replicate 4 0#8) ∗
      X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
      X86.ptsTo (tp + 0x38#64) .full (List.replicate 4 0#8) ∗
      X86.ptsTo (tp + 0x88#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0xa8#64) .full (List.replicate 8 0#8) := by
  intro tp
  have ha : ∀ a b : Nat, mem + BitVec.ofNat 64 a + BitVec.ofNat 64 b = mem + BitVec.ofNat 64 (a + b) := fun a b => bv64_add_ofNat _ _ _
  have h1 : X86.ptsTo mem .full (List.replicate 72 0#8) ⊢
      X86.ptsTo mem .full (List.replicate 8 0#8) ∗ X86.ptsTo tp .full (List.replicate 8 0#8) ∗
      X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗ X86.ptsTo (mem + 40#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (mem + 48#64) .full (List.replicate 8 0#8) ∗ X86.ptsTo (mem + 56#64) .full (List.replicate 8 0#8) := by
    rw [ptsTo_zero_split mem (k := 8) (by omega) (by decide),
        ptsTo_zero_split (mem + 8#64) (k := 16) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 24#64) (k := 8) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 32#64) (k := 8) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 40#64) (k := 8) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 48#64) (k := 8) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 56#64) (k := 8) (by omega) (by decide), ha]
    exact X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo mem .full (List.replicate 8 0#8) ∗ X86.ptsTo tp .full (List.replicate 8 0#8) ∗
       X86.ptsTo (mem + 0x20#64) .full (List.replicate 8 0#8) ∗ X86.ptsTo (mem + 40#64) .full (List.replicate 8 0#8) ∗
       X86.ptsTo (mem + 48#64) .full (List.replicate 8 0#8) ∗ X86.ptsTo (mem + 56#64) .full (List.replicate 8 0#8)) ∗ _)
      (X86.sepConj_elim_left _ _)
  have h2 : X86.ptsTo (mem + 72#64) .full (List.replicate 264 0#8) ⊢
      X86.ptsTo (mem + 72#64) .full (List.replicate 4 0#8) ∗ X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
      X86.ptsTo (mem + 80#64) .full (List.replicate 4 0#8) ∗ X86.ptsTo (mem + 160#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (mem + 192#64) .full (List.replicate 8 0#8) := by
    rw [ptsTo_zero_split (mem + 72#64) (k := 4) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 76#64) (k := 4) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 80#64) (k := 4) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 84#64) (k := 76) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 160#64) (k := 8) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 168#64) (k := 24) (by omega) (by decide), ha,
        ptsTo_zero_split (mem + 192#64) (k := 8) (by omega) (by decide), ha]
    have h032 : X86.ptsTo (mem + 76#64) .full (List.replicate 4 0#8) = X86.ptsToU32 (tp + 0x34#64) .full 0#32 := by
      rw [bv64_add_ofNat]; rfl
    rw [h032]
    exact X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (mem + 72#64) .full (List.replicate 4 0#8) ∗ X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
       X86.ptsTo (mem + 80#64) .full (List.replicate 4 0#8) ∗ X86.ptsTo (mem + 160#64) .full (List.replicate 8 0#8) ∗
       X86.ptsTo (mem + 192#64) .full (List.replicate 8 0#8)) ∗ _) (X86.sepConj_elim_left _ _)
  have htp : ∀ k : Nat, tp + BitVec.ofNat 64 k = mem + BitVec.ofNat 64 (24 + k) := fun k => bv64_add_ofNat _ _ _
  rw [ptsTo_zero_split mem (k := 72) (by omega) (by decide), htp 0x10, htp 0x18, htp 0x20, htp 0x30, htp 0x38, htp 0x88, htp 0xa8]
  exact X86.Entails.trans (X86.sepConj_mono h1 h2) (by sep_perm)

/-- Contract for `__init_tls(aux)`: scans ELF phdrs (no `PT_TLS`), initializes `main_tls` +
    `__libc.{tls_size, tls_align}`, calls `__copy_tls` + `__init_tp`, and delivers
    `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl)`. -/
@[expose] public def initTlsFnSpec (pl : LinkPlacement) (auxPtr phdrAddr : BitVec 64)
    (phnum : Nat) (phdrBytes : List (BitVec 8)) (oldFs sysinfoVal : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 80
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = auxPtr ∧ phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧ phdrBytes.length ≤ 2 ^ 64 ∧
           (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
          X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗
          X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          RWDataAtomInit default_stacksizeAtom pl ∗
          BssDataAtomInit main_tlsAtom pl ∗
          BssDataAtomInit builtin_tlsAtom pl ∗
          X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
          X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
          X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
          X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
          X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
        X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) }

/-- Calls + epilogue of `__init_tls` (`0x164..0x17a`): calls `__copy_tls` + `__init_tp`,
    checks `eax ≥ 0`, restores `rbx`/`r14`/`rbp`, and returns. -/
private theorem init_tls_calls {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslX86TlsPlacement pl) {oldFs sysinfoVal retAddr : BitVec 64} {cap : Nat}
    {rb0 rb13 : X86Regs} {PostExtra : X86.SepProp}
    (halign : X86.rspAlignedEntry (rb0.readReg64 .rsp)) (hdf0 : rb0.rflags.df = false)
    (hcap : 80 ≤ cap) (hcapRsp : cap ≤ (rb0.readReg64 .rsp).toNat) (hcap264 : cap ≤ 2 ^ 64)
    (hbtls32 : (pl.atomAddr builtin_tlsAtomId).toNat < 2 ^ 32)
    (hrdi13 : rb13.readReg64 .rdi = pl.atomAddr builtin_tlsAtomId)
    (hrsp13 : rb13.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64)
    (hr12_13 : rb13.readReg64 .r12 = rb0.readReg64 .r12)
    (hr13_13 : rb13.readReg64 .r13 = rb0.readReg64 .r13)
    (hr15_13 : rb13.readReg64 .r15 = rb0.readReg64 .r15)
    (hdf13 : rb13.rflags.df = false) :
    let cfg := pureMemCfg onExit oom onFault
    let sp1 := rb0.readReg64 .rsp - 8#64
    let sp2 := sp1 - 8#64; let sp3 := sp2 - 8#64
    X86.Reaches cfg (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0x164)
      (CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗ X86.regsOwn rb13 ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗
        X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs ∗ PostExtra)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (PostExtra ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))) := by
  intro cfg sp1 sp2 sp3
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hinitTlsLen := init_tlsAtom_len
  have hnotls := init_tlsAtom_notls
  have hcopyBase : pl.codeTargetBase (.sym "__copy_tls" false) = pl.symAddr "__copy_tls" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.copy_tls_def]
  have htpBase : pl.codeTargetBase (.sym "__init_tp" false) = pl.symAddr "__init_tp" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.init_tp_def]
  let base := pl.atomAddr init_tlsAtom.id
  have hsub3 : sp3.toNat = (rb0.readReg64 .rsp).toNat - 24 := by
    simp only [sp3, sp2, sp1]; rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub]; simp; omega
  have halign3 : X86.rspAligned16 sp3 := by unfold X86.rspAlignedEntry at halign; unfold X86.rspAligned16; omega
  have hrsp3_8 : 8 ≤ sp3.toNat := by omega
  have hbtlsSplit := builtin_tls_split (pl.atomAddr builtin_tlsAtomId)
  change BssDataAtomInit builtin_tlsAtom pl ⊢ _ at hbtlsSplit
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hbtlsSplit)))) ?_
  refine step_reloc_call (r := { offset := 0x165, kind := .plt32, target := .sym "__copy_tls" false, addend := -4 })
    (off := 0x164) (cap := cap - 8 - 8 - 8) (fnSpec := copyTlsZeroFnSpec pl (pl.atomAddr builtin_tlsAtomId))
    hext (by decide) rfl rfl hnotls (by decide) rfl rfl (by rw [hinitTlsLen]; decide)
    rfl (by rw [hrsp13]; exact halign3) (by rw [hrsp13]; exact hrsp3_8) hdf13 (by dsimp [copyTlsZeroFnSpec]; omega)
    (by rw [hcopyBase]; exact copy_tls_zero_fnSpecAt hpl (pl.atomAddr builtin_tlsAtomId))
    (by dsimp only [copyTlsZeroFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
        rw [X86.emp_sepConj, X86.emp_sepConj, hrsp13]
        exact X86.Entails.trans (X86.pure_sepConj_intro_left (And.intro hrdi13 hpl.builtin_tls_align8) (X86.Entails.refl _)) (by sep_perm))
    fun rb14 hrsp14 hpres14 => ?_
  dsimp only [copyTlsZeroFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [X86.emp_sepConj, X86.emp_sepConj]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢
    ⌜[Val.int .w64 (rb14.readReg64 .rax)] = [Val.int .w64 (staticTp pl)]⌝ ∗ _)) ?_
  refine pure_right_elim fun hret14 => ?_
  have hrax14 : rb14.readReg64 .rax = staticTp pl := by injection hret14 with h1; injection h1
  -- 0x169: mov rdi, rax
  have hm169 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x169) (bs := [0x48#8, 0x89#8, 0xc7#8])
    (dst := .rdi) (src := .rax) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hm169
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.regsOwn rb14 ∗ _)) ?_
  refine step_atom_reg (off := 0x169) (nextOff := 0x16c) rfl (by rw [hinitTlsLen]; decide) rfl hm169 ?_
  let rb15 := rb14.writeReg64 .rdi (rb14.readReg64 .rax)
  have hloc14 := hpres14.sysv_gprs (id := ccSysv6) rfl
  have hrsp15 : rb15.readReg64 .rsp = sp3 := by
    simp only [rb15, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]; exact hrsp14.trans hrsp13
  have hdf15 : rb15.rflags.df = false := hpres14.2.1.trans hdf13
  have htpVa : (staticTp pl).toNat < X86_USER_VA_LIMIT.toNat := by
    unfold staticTp X86_USER_VA_LIMIT; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- 0x16c: call __init_tp
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢
    (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl) ∗ X86.regsOwn rb15 ∗ _)) ?_
  refine step_reloc_call (r := { offset := 0x16d, kind := .plt32, target := .sym "__init_tp" false, addend := -4 })
    (off := 0x16c) (cap := cap - 8 - 8 - 8) (fnSpec := initTpFnSpec pl (staticTp pl) oldFs sysinfoVal)
    hext (by decide) rfl rfl hnotls (by decide) rfl rfl (by rw [hinitTlsLen]; decide)
    rfl (by rw [hrsp15]; exact halign3) (by rw [hrsp15]; exact hrsp3_8) hdf15 (by dsimp [initTpFnSpec]; omega)
    (by rw [htpBase, hpl.init_tp_addr]; exact init_tp_fnSpecAt hpl.set_thread_area_addr hpl.set_thread_area_def
          hpl.libc_def hpl.sysinfo_def (staticTp pl) oldFs sysinfoVal)
    (by dsimp only [initTpFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
        rw [X86.emp_sepConj, X86.emp_sepConj, hrsp15, hrsp13]
        have hrdi15 : rb15.readReg64 .rdi = staticTp pl := by simp [rb15, readReg64_writeReg64_self, hrax14]
        refine X86.Entails.trans (X86.pure_sepConj_intro_left (And.intro hrdi15 htpVa) (X86.Entails.refl _)) ?_
        dsimp only [staticTp]; sep_perm)
    fun rb16 hrsp16 hpres16 => ?_
  dsimp only [initTpFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [X86.emp_sepConj, X86.emp_sepConj]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢
    ⌜[Val.int .w64 (rb16.readReg64 .rax)] = [Val.int .w64 0#64]⌝ ∗ _)) ?_
  refine pure_right_elim fun hret16 => ?_
  have hrax16 : rb16.readReg64 .rax = 0#64 := by injection hret16 with h1; injection h1
  have hloc16 := hpres16.sysv_gprs (id := ccSysv6) rfl
  have hrsp16' : rb16.readReg64 .rsp = sp3 := hrsp16.trans hrsp15
  have hdf16 : rb16.rflags.df = false := hpres16.2.1.trans hdf15
  -- 0x171: test eax, eax; 0x173: jns 0x176 (taken since eax = 0)
  have ht171 := step_test32_eax_zero (cfg := cfg) (pc := base + BitVec.ofNat 64 0x171) (rb := rb16) (hext _) hrax16
  rw [bv64_add_ofNat] at ht171
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.regsOwn rb16 ∗ _)) ?_
  refine step_atom_reg_af (off := 0x171) rfl (by rw [hinitTlsLen]; decide) rfl ht171 fun rb17 hag17 => ?_
  have hsf17 : rb17.rflags.sf = false := (hag17.2.2.1.2.2.2.2.1 rfl).symm
  have hj173 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x173) (bs := [0x79#8, 0x01#8])
    (cc := .ns) (disp := 1#64) (rb := rb17) (hext _) (by decide) (by decide) (by decide)
  have h173pc : base + BitVec.ofNat 64 0x173 + BitVec.ofNat 64 2 + 1#64 = base + BitVec.ofNat 64 0x176 := by
    rw [bv64_add_ofNat, bv64_add_ofNat]
  simp only [List.length_cons, List.length_nil, evalCond, hsf17, Bool.not_false, ↓reduceIte, h173pc] at hj173
  refine step_atom_reg (off := 0x173) (nextOff := 0x176) rfl (by rw [hinitTlsLen]; decide) rfl hj173 ?_
  -- 0x176..0x17a: pop rbx; pop r14; pop rbp; ret
  refine step_atom_pop (off := 0x176) (bs := [0x5b#8]) (dst := .rbx) (spOld := sp3) (spNew := sp2) (v := rb0.readReg64 .rbx)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
    (by rw [agreeExcept_af_regs hag17 .rsp]; simp [readReg64_setRFlags, hrsp16']) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := sp2) (v := rb0.readReg64 .rbx) (by omega : 8 ≤ cap - 8 - 8) (by omega)
    (by rw [hrsp15]; sep_perm) ?_
  let rb18 := (rb17.writeReg64 .rsp sp2).writeReg64 .rbx (rb0.readReg64 .rbx)
  refine step_atom_pop (off := 0x177) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (spOld := sp2) (spNew := sp1) (v := rb0.readReg64 .r14)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := sp1) (v := rb0.readReg64 .r14) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  let rb19 := (rb18.writeReg64 .rsp sp1).writeReg64 .r14 (rb0.readReg64 .r14)
  refine step_atom_pop (off := 0x179) (bs := [0x5d#8]) (dst := .rbp) (spOld := sp1) (spNew := rb0.readReg64 .rsp) (v := rb0.readReg64 .rbp)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) (BitVec.sub_add_cancel _ _) (by sep_perm) ?_
  refine reclaim_slot_ctx (sp := rb0.readReg64 .rsp) (v := rb0.readReg64 .rbp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  let rb20 := (rb19.writeReg64 .rsp (rb0.readReg64 .rsp)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hcs20 : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r15 → rb20.readReg64 r = rb0.readReg64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl
    · have h2 := hloc14.2.2.1.trans (by simpa [readReg64_writeReg64_of_ne] using hr12_13)
      have h3 := hloc16.2.2.1.trans (by simpa [rb15, readReg64_writeReg64_of_ne] using h2)
      simpa [rb20, rb19, rb18, readReg64_writeReg64_of_ne, agreeExcept_af_regs hag17 .r12, readReg64_setRFlags] using h3
    · have h2 := hloc14.2.2.2.1.trans (by simpa [readReg64_writeReg64_of_ne] using hr13_13)
      have h3 := hloc16.2.2.2.1.trans (by simpa [rb15, readReg64_writeReg64_of_ne] using h2)
      simpa [rb20, rb19, rb18, readReg64_writeReg64_of_ne, agreeExcept_af_regs hag17 .r13, readReg64_setRFlags] using h3
    · have h2 := hloc14.2.2.2.2.2.trans (by simpa [readReg64_writeReg64_of_ne] using hr15_13)
      have h3 := hloc16.2.2.2.2.2.trans (by simpa [rb15, readReg64_writeReg64_of_ne] using h2)
      simpa [rb20, rb19, rb18, readReg64_writeReg64_of_ne, agreeExcept_af_regs hag17 .r15, readReg64_setRFlags] using h3
  have hdf20 : rb20.rflags.df = rb0.rflags.df := by
    change rb17.rflags.df = rb0.rflags.df; rw [agreeExcept_af_df hag17]; exact hdf16.trans hdf0.symm
  have hRet := step_atom_ret_finish (cfg := cfg) (atom := init_tlsAtom) (pl := pl) (off := 0x17a)
    (cap := cap) (retAddr := retAddr) (rb0 := rb0) (rb := rb20)
    (PostRes := PostExtra ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))
    hext rfl (by rw [hinitTlsLen]; decide) rfl
    (by simp [rb20, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) hdf20
    ⟨by simp [rb20, rb19, rb18, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     by simp [rb20, readReg64_writeReg64_self],
     hcs20 .r12 (Or.inl rfl), hcs20 .r13 (Or.inr (Or.inl rfl)),
     by simp [rb20, rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     hcs20 .r15 (Or.inr (Or.inr rfl))⟩
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm))
    (X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)))))) hRet)

/-- Second half of `__init_tls` post-loop tail (`0x102..0x17a`): writes `main_tls.align := 8`,
    `__libc.{tls_align, tls_size}`, loads `builtin_tls`, and delegates to `init_tls_calls`. -/
private theorem init_tls_tail_2 {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslX86TlsPlacement pl) {oldFs sysinfoVal retAddr : BitVec 64} {cap : Nat}
    {rb0 rb6 : X86Regs} {PostExtra : X86.SepProp}
    (halign : X86.rspAlignedEntry (rb0.readReg64 .rsp)) (hdf0 : rb0.rflags.df = false)
    (hcap : 80 ≤ cap) (hcapRsp : cap ≤ (rb0.readReg64 .rsp).toNat) (hcap264 : cap ≤ 2 ^ 64)
    (hrdx6 : rb6.readReg64 .rdx = 0#64) (hrcx6 : rb6.readReg64 .rcx = 0#64)
    (hrsp6 : rb6.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64)
    (hr12_6 : rb6.readReg64 .r12 = rb0.readReg64 .r12) (hr13_6 : rb6.readReg64 .r13 = rb0.readReg64 .r13)
    (hr15_6 : rb6.readReg64 .r15 = rb0.readReg64 .r15) (hdf6 : rb6.rflags.df = false) :
    let cfg := pureMemCfg onExit oom onFault
    let sp1 := rb0.readReg64 .rsp - 8#64
    let sp2 := sp1 - 8#64; let sp3 := sp2 - 8#64
    X86.Reaches cfg (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0x102)
      (CodeAtomLoaded init_tlsAtom pl ∗ X86.regsOwn rb6 ∗
        X86.ptsToU64 (pl.atomAddr main_tlsAtomId + 0x20#64) .full 0#64 ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs ∗ PostExtra)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (PostExtra ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))) := by
  intro cfg sp1 sp2 sp3
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hinitTlsLen := init_tlsAtom_len
  have hnotls := init_tlsAtom_notls
  have hsimple := init_tlsAtom_simple
  have hlibcBase : pl.codeTargetBase (.sym "__libc" false) = pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.libc_def]
  have hmainBase : pl.codeTargetBase (.atom main_tlsAtomId 0) = pl.atomAddr main_tlsAtomId := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase]
  have hbtlsBase : pl.codeTargetBase (.atom builtin_tlsAtomId 0) = pl.atomAddr builtin_tlsAtomId := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase]
  let base := pl.atomAddr init_tlsAtom.id
  let Rest : X86.SepProp :=
    CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
    X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗ BssDataAtomInit builtin_tlsAtom pl ∗
    X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
    X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
    X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
    X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs ∗ PostExtra
  -- 0x102: cmp rcx, 7; 0x106: ja 0x118 (not taken since rcx = 0)
  have hc102 := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x102) (imm := 7#64)
    (bs := [0x48#8, 0x83#8, 0xf9#8, 0x07#8]) (r := .rcx) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hc102
  refine step_atom_reg (off := 0x102) (nextOff := 0x106) rfl (by rw [hinitTlsLen]; decide) rfl hc102 ?_
  refine abstr_regs fun rb7 hrb7 => ?_
  have hja106 : evalCond .a rb7.rflags = false := by
    rw [hrb7]; change evalCond .a (computeSub .Q64 (rb6.readReg64 .rcx) 7#64 false rb6.rflags.df).2 = false
    rw [hrcx6, hdf6]; decide
  have hj106 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x106) (bs := [0x77#8, 0x10#8])
    (cc := .a) (disp := 0x10#64) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, hja106, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat] at hj106
  refine step_atom_reg (off := 0x106) (nextOff := 0x108) rfl (by rw [hinitTlsLen]; decide) rfl hj106 ?_
  -- 0x108: mov QWORD PTR [main_tls+0x20], 8; 0x113: mov ecx, 8; 0x118: mov [__libc+0x20], rcx
  refine step_reloc_st (r := { offset := 0x10b, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 24 })
    (off := 0x108) (vaOff := 0x20) (pre := [0x48#8, 0xc7#8, 0x05#8]) (suf := [0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (oldBs := AsmCore.leBytes64 0#64) (newBs := AsmCore.leBytes64 8#64)
    (sz := .Q64) (src := .imm 8#64) (val := 8#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl rfl rfl
    (by rw [hinitTlsLen]; decide) (by decide) (by decide) decode_mov_rip64_imm8
    (by decide) (by decide)
    (fun _ _ => by dsimp [readOperand, opSizeMask])
    (fun m hcw => by dsimp [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]; simp [mem_write64_eq_writeBytes])
    (by rw [hmainBase]; sep_perm) ?_
  have hm113 := step_mov_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x113) (imm := 8#64)
    (bs := [0xb9#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hm113
  refine step_atom_reg (off := 0x113) (nextOff := 0x118) rfl (by rw [hinitTlsLen]; decide) rfl hm113 ?_
  let rb8 := rb7.writeReg64 .rcx (((8#64 : BitVec 64).truncate 32).zeroExtend 64)
  refine step_reloc_st (r := { offset := 0x11b, kind := .pc32, target := .sym "__libc" false, addend := 28 })
    (off := 0x118) (vaOff := 0x20) (pre := [0x48#8, 0x89#8, 0x0d#8]) (suf := [])
    (oldBs := List.replicate 8 0#8) (newBs := AsmCore.leBytes64 8#64)
    (sz := .Q64) (src := .reg .rcx) (val := 8#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl rfl rfl
    (by rw [hinitTlsLen]; decide) (by decide) (by decide) decode_mov_rip64_rcx
    (by decide) (by decide)
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; rfl)
    (fun m hcw => by dsimp [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]; simp [mem_write64_eq_writeBytes])
    (by rw [hlibcBase]; sep_perm) ?_
  -- 0x11f: lea rsi, [rdx+rcx*1] (=8); 0x123: add rsi, 0xdf (=0xe7); 0x12a: and rsi, -8 (=0xe0); 0x12e: mov [__libc+0x18], rsi
  have hl11f : X86.Reaches cfg (base + BitVec.ofNat 64 0x11f)
      (X86.codeAt (base + BitVec.ofNat 64 0x11f) [0x48#8, 0x8d#8, 0x34#8, 0x0a#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 0x123⌝ ∗ X86.regsOwn (rb8.writeReg64 .rsi 8#64)) := by
    have hdec11f : X86.decode [0x48#8, 0x8d#8, 0x34#8, 0x0a#8] =
        some (.lea .Q64 .rsi { base := some .rdx, index := some (.rcx, .s1), disp := 0#64 }, 4) := by decide
    refine X86.Reaches.step_pure_det (nextPc := base + BitVec.ofNat 64 0x123)
      (rb' := rb8.writeReg64 .rsi 8#64) (hext _) (by decide) (by decide) hdec11f fun s hrun hrip hrb => ?_
    have hrdx8 : s.readReg64 .rdx = 0#64 := by
      rw [state_readReg64 hrb]; simp only [rb8, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hrb7, readReg64_setRFlags]; exact hrdx6
    have hrcx8 : s.readReg64 .rcx = 8#64 := by
      rw [state_readReg64 hrb]; simp [rb8, readReg64_writeReg64_self]
    dsimp only [execInstPure, execInstWithSvc, evalAddr, evalEffectiveOffset, CpuState.writeRegSize]
    rw [hrdx8, hrcx8, hrip]; simp only [Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat]
    exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine step_atom_reg (off := 0x11f) (nextOff := 0x123) rfl (by rw [hinitTlsLen]; decide) rfl hl11f ?_
  let rb9 := rb8.writeReg64 .rsi 8#64
  have ha123 := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x123)
    (bs := [0x48#8, 0x81#8, 0xc6#8, 0xdf#8, 0x00#8, 0x00#8, 0x00#8]) (imm := 0xdf#64)
    (r := .rsi) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at ha123
  refine step_atom_reg (off := 0x123) (nextOff := 0x12a) rfl (by rw [hinitTlsLen]; decide) rfl ha123 ?_
  refine abstr_regs fun rb10 hrb10 => ?_
  have ha12a := step_and_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x12a)
    (bs := [0x48#8, 0x83#8, 0xe6#8, 0xf8#8]) (imm := 0xfffffffffffffff8#64)
    (r := .rsi) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at ha12a
  refine step_atom_reg_af (off := 0x12a) rfl (by rw [hinitTlsLen]; decide) rfl ha12a fun rb11 hag11 => ?_
  have hrsi11 : rb11.readReg64 .rsi = 0xe0#64 := by
    rw [agreeExcept_af_regs hag11 .rsi, readReg64_setRFlags, readReg64_writeReg64_self, hrb10]
    simp [rb9, readReg64_setRFlags, readReg64_writeReg64_self]
  have hdf11 : rb11.rflags.df = false := by
    rw [agreeExcept_af_df hag11, rflags_df_setRFlags, computeLogicFlags_df,
      hrb10, rflags_df_setRFlags, computeAdd_df,
      show rb9.rflags.df = rb7.rflags.df from rfl, hrb7, rflags_df_setRFlags, computeSub_df]
    exact hdf6
  refine step_reloc_st (r := { offset := 0x131, kind := .pc32, target := .sym "__libc" false, addend := 20 })
    (off := 0x12e) (vaOff := 0x18) (pre := [0x48#8, 0x89#8, 0x35#8]) (suf := [])
    (oldBs := List.replicate 8 0#8) (newBs := AsmCore.leBytes64 0xe0#64)
    (sz := .Q64) (src := .reg .rsi) (val := 0xe0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl rfl rfl
    (by rw [hinitTlsLen]; decide) (by decide) (by decide) decode_mov_rip64_rsi
    (by decide) (by decide)
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; exact congrArg Except.ok hrsi11)
    (fun m hcw => by dsimp [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]; simp [mem_write64_eq_writeBytes])
    (by rw [hlibcBase]; sep_perm) ?_
  -- 0x135: mov edi, builtin_tls (abs32 -> rdi = builtin_tls AND builtin_tls < 2^32!)
  refine step_reloc_abs32_mov32 (r := { offset := 0x136, kind := .abs32, target := .atom builtin_tlsAtomId 0, addend := 0 })
    (off := 0x135) (pre := [0xbf#8]) (dst := .rdi) hext hsimple (by decide) rfl rfl
    (by decide) rfl rfl (by rw [hinitTlsLen]; decide) (by decide) decode_mov_edi_imm32 fun hbtls32 => ?_
  rw [hbtlsBase] at hbtls32 ⊢
  let rb12 := rb11.writeReg64 .rdi (pl.atomAddr builtin_tlsAtomId)
  -- 0x13a: cmp rsi, 0x151; 0x141: jb 0x164 (taken since 0xe0 < 0x151)
  have hc13a := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x13a) (imm := 0x151#64)
    (bs := [0x48#8, 0x81#8, 0xfe#8, 0x51#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsi) (rb := rb12)
    (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hc13a
  refine step_atom_reg (off := 0x13a) (nextOff := 0x141) rfl (by rw [hinitTlsLen]; decide) rfl hc13a ?_
  refine abstr_regs fun rb13 hrb13 => ?_
  have hjb141 : evalCond .b rb13.rflags = true := by
    rw [hrb13]; change evalCond .b (computeSub .Q64 (rb12.readReg64 .rsi) 0x151#64 false rb12.rflags.df).2 = true
    rw [show rb12.readReg64 .rsi = 0xe0#64 by simp [rb12, readReg64_writeReg64_of_ne, hrsi11],
      show rb12.rflags.df = false from hdf11]; decide
  have hj141 := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x141) (bs := [0x72#8, 0x21#8])
    (cc := .b) (disp := 0x21#64) (rb := rb13) (hext _) (by decide) (by decide) (by decide)
  have h141pc : base + BitVec.ofNat 64 0x141 + BitVec.ofNat 64 2 + 0x21#64 = base + BitVec.ofNat 64 0x164 := by
    rw [bv64_add_ofNat, bv64_add_ofNat]
  simp only [List.length_cons, List.length_nil, hjb141, ↓reduceIte, h141pc] at hj141
  refine step_atom_reg (off := 0x141) (nextOff := 0x164) rfl (by rw [hinitTlsLen]; decide) rfl hj141 ?_
  have hreg13 : ∀ r, r = .rsp ∨ r = .r12 ∨ r = .r13 ∨ r = .r15 → rb13.readReg64 r = rb6.readReg64 r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      (rw [hrb13]; simp only [rb12, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [agreeExcept_af_regs hag11]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [hrb10]; simp only [rb9, rb8, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [hrb7, readReg64_setRFlags])
  have hrdi13 : rb13.readReg64 .rdi = pl.atomAddr builtin_tlsAtomId := by
    rw [hrb13]; simp [rb12, readReg64_setRFlags, readReg64_writeReg64_self]
  have hc := init_tls_calls (onExit := onExit) (oom := oom) (onFault := onFault) hpl
    (oldFs := oldFs) (sysinfoVal := sysinfoVal) (retAddr := retAddr) (cap := cap) (rb0 := rb0) (rb13 := rb13)
    (PostExtra := PostExtra) halign hdf0 hcap hcapRsp hcap264 hbtls32 hrdi13
    ((hreg13 .rsp (Or.inl rfl)).trans hrsp6)
    ((hreg13 .r12 (Or.inr (Or.inl rfl))).trans hr12_6)
    ((hreg13 .r13 (Or.inr (Or.inr (Or.inl rfl)))).trans hr13_6)
    ((hreg13 .r15 (Or.inr (Or.inr (Or.inr rfl)))).trans hr15_6)
    (by rw [hrb13, rflags_df_setRFlags, computeSub_df, show rb12.rflags.df = false from hdf11])
  dsimp only at hc
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.trans
    (by rw [hlibcBase]; dsimp only [Rest]; sep_perm : _ ⊢
      (CodeAtomLoaded copy_tlsAtom pl ∗ X86.regsOwn rb13 ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗
        X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs ∗ PostExtra) ∗ _)
    (X86.sepConj_elim_left _ _))) hc

/-- Post-loop tail of `__init_tls` (`0xcf..0x17a`): initializes `main_tls`, then delegates
    `0x102..0x17a` to `init_tls_tail_2`. -/
private theorem init_tls_tail {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslX86TlsPlacement pl) {oldFs sysinfoVal retAddr : BitVec 64} {cap : Nat}
    {rb0 rbE : X86Regs} {PostExtra : X86.SepProp}
    (halign : X86.rspAlignedEntry (rb0.readReg64 .rsp)) (hdf0 : rb0.rflags.df = false)
    (hcap : 80 ≤ cap) (hcapRsp : cap ≤ (rb0.readReg64 .rsp).toNat) (hcap264 : cap ≤ 2 ^ 64)
    (hrspE : rbE.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64)
    (hr12E : rbE.readReg64 .r12 = rb0.readReg64 .r12) (hr13E : rbE.readReg64 .r13 = rb0.readReg64 .r13)
    (hr15E : rbE.readReg64 .r15 = rb0.readReg64 .r15) (hdfE : rbE.rflags.df = false) :
    let cfg := pureMemCfg onExit oom onFault
    let sp1 := rb0.readReg64 .rsp - 8#64
    let sp2 := sp1 - 8#64; let sp3 := sp2 - 8#64
    X86.Reaches cfg (pl.atomAddr init_tlsAtom.id + BitVec.ofNat 64 0xcf)
      (CodeAtomLoaded init_tlsAtom pl ∗ X86.regsOwn rbE ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.fsBaseOwn oldFs ∗ PostExtra)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (PostExtra ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))) := by
  intro cfg sp1 sp2 sp3
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hinitTlsLen := init_tlsAtom_len
  have hnotls := init_tlsAtom_notls
  have hsimple := init_tlsAtom_simple
  have hlibcBase : pl.codeTargetBase (.sym "__libc" false) = pl.symAddr "__libc" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.libc_def]
  have hmainBase : pl.codeTargetBase (.atom main_tlsAtomId 0) = pl.atomAddr main_tlsAtomId := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase]
  have hbtlsBase : pl.codeTargetBase (.atom builtin_tlsAtomId 0) = pl.atomAddr builtin_tlsAtomId := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase]
  let base := pl.atomAddr init_tlsAtom.id
  let mt := pl.atomAddr main_tlsAtomId
  -- Split main_tls (48 zeroed bytes) into offsets 0x08, 0x18, 0x20, 0x28
  have hmtSplit : BssDataAtomInit main_tlsAtom pl ⊢
      X86.ptsToU64 (mt + 0x08#64) .full 0#64 ∗ X86.ptsToU64 (mt + 0x18#64) .full 0#64 ∗
      X86.ptsToU64 (mt + 0x20#64) .full 0#64 ∗ X86.ptsToU64 (mt + 0x28#64) .full 0#64 := by
    unfold BssDataAtomInit AtomSep.ObjLink.BssDataAtomInitG
    change X86.ptsTo mt .full (List.replicate 48 0#8) ⊢ _
    rw [ptsTo_zero_split mt (k := 8) (by omega) (by decide),
        ptsTo_zero_split (mt + 8#64) (k := 8) (by omega) (by decide), bv64_add_ofNat,
        ptsTo_zero_split (mt + 16#64) (k := 8) (by omega) (by decide), bv64_add_ofNat,
        ptsTo_zero_split (mt + 24#64) (k := 8) (by omega) (by decide), bv64_add_ofNat,
        ptsTo_zero_split (mt + 32#64) (k := 8) (by omega) (by decide), bv64_add_ofNat]
    exact X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 (mt + 0x08#64) .full 0#64 ∗ X86.ptsToU64 (mt + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (mt + 0x20#64) .full 0#64 ∗ X86.ptsToU64 (mt + 0x28#64) .full 0#64) ∗ _)
      (X86.sepConj_elim_left _ _)
  -- Abstract untouched resources into `Rest` to keep sep_perm tiny!
  let Rest : X86.SepProp :=
    CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
    X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗ BssDataAtomInit builtin_tlsAtom pl ∗
    X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
    X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
    X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
    X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs ∗ PostExtra
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ BssDataAtomInit main_tlsAtom pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗ Rest)
      (X86.sepConj_mono_left _ hmtSplit)))) ?_
  -- 0xcf: mov rcx, [main_tls+0x20] (=0); 0xd6: mov rsi, [main_tls+0x18] (=0); 0xdd: mov rax, [main_tls+0x08] (=0)
  refine step_reloc_ld64 (r := { offset := 0xd2, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 28 })
    (off := 0xcf) (vaOff := 0x20) (pre := [0x48#8, 0x8b#8, 0x0d#8]) (dst := .rcx) (q := .full) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [hinitTlsLen]; decide) (by decide) (by decide)
    decode_mov_rcx_rip64 (by rw [hmainBase]; sep_perm) ?_
  refine step_reloc_ld64 (r := { offset := 0xd9, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 20 })
    (off := 0xd6) (vaOff := 0x18) (pre := [0x48#8, 0x8b#8, 0x35#8]) (dst := .rsi) (q := .full) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [hinitTlsLen]; decide) (by decide) (by decide)
    decode_mov_rsi_rip64 (by rw [hmainBase]; sep_perm) ?_
  refine step_reloc_ld64 (r := { offset := 0xe0, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 4 })
    (off := 0xdd) (vaOff := 0x08) (pre := [0x48#8, 0x8b#8, 0x05#8]) (dst := .rax) (q := .full) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [hinitTlsLen]; decide) (by decide) (by decide)
    decode_mov_rax_rip64 (by rw [hmainBase]; sep_perm) ?_
  refine abstr_regs fun rb1 hrb1 => ?_
  -- 0xe4..0xf1: add rax, rsi; neg rax; lea rdx, [rcx-1]; and rdx, rax; add rdx, rsi (all -> 0)
  have he4 := step_add64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0xe4) (bs := [0x48#8, 0x01#8, 0xf0#8])
    (dst := .rax) (src := .rsi) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at he4
  refine step_atom_reg (off := 0xe4) (nextOff := 0xe7) rfl (by rw [hinitTlsLen]; decide) rfl he4 ?_
  refine abstr_regs fun rb2 hrb2 => ?_
  have he7 := step_neg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0xe7) (bs := [0x48#8, 0xf7#8, 0xd8#8])
    (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at he7
  refine step_atom_reg (off := 0xe7) (nextOff := 0xea) rfl (by rw [hinitTlsLen]; decide) rfl he7 ?_
  refine abstr_regs fun rb3 hrb3 => ?_
  have hea := step_lea_baseDisp (cfg := cfg) (pc := base + BitVec.ofNat 64 0xea) (disp := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0x8d#8, 0x51#8, 0xff#8]) (dst := .rdx) (base := .rcx) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hea
  refine step_atom_reg (off := 0xea) (nextOff := 0xee) rfl (by rw [hinitTlsLen]; decide) rfl hea ?_
  refine abstr_regs fun rb4 hrb4 => ?_
  have hee := step_and64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0xee) (bs := [0x48#8, 0x21#8, 0xc2#8])
    (dst := .rdx) (src := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hee
  refine step_atom_reg_af (off := 0xee) rfl (by rw [hinitTlsLen]; decide) rfl hee fun rb5 hag5 => ?_
  have hf1 := step_add64_rr (cfg := cfg) (pc := base + BitVec.ofNat 64 0xf1) (bs := [0x48#8, 0x01#8, 0xf2#8])
    (dst := .rdx) (src := .rsi) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at hf1
  refine step_atom_reg (off := 0xf1) (nextOff := 0xf4) rfl (by rw [hinitTlsLen]; decide) rfl hf1 ?_
  refine abstr_regs fun rb6 hrb6 => ?_
  have h4eq : ∀ r, r = .rsi ∨ r = .rcx ∨ r = .rsp ∨ r = .r12 ∨ r = .r13 ∨ r = .r15 → rb4.readReg64 r = rb1.readReg64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hrb4]; simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [hrb3]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [hrb2]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
  have h1z : rb1.readReg64 .rax = 0#64 ∧ rb1.readReg64 .rsi = 0#64 ∧ rb1.readReg64 .rcx = 0#64 := by
    rw [hrb1]; simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrdx6 : rb6.readReg64 .rdx = 0#64 := by
    have hrax2 : rb2.readReg64 .rax = 0#64 := by rw [hrb2]; simp [readReg64_setRFlags, readReg64_writeReg64_self, h1z.1, h1z.2.1]
    have hrax4 : rb4.readReg64 .rax = 0#64 := by
      rw [hrb4]; simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hrb3]; simp [readReg64_setRFlags, readReg64_writeReg64_self, hrax2]
    have hrsi5 : rb5.readReg64 .rsi = 0#64 := by
      rw [agreeExcept_af_regs hag5 .rsi]; simp [readReg64_setRFlags, readReg64_writeReg64_of_ne, h4eq .rsi (Or.inl rfl), h1z.2.1]
    have hrdx5 : rb5.readReg64 .rdx = 0#64 := by
      rw [agreeExcept_af_regs hag5 .rdx]; simp [readReg64_setRFlags, readReg64_writeReg64_self, hrax4]
    rw [hrb6]; simp [readReg64_setRFlags, readReg64_writeReg64_self, hrdx5, hrsi5]
  have hrcx6 : rb6.readReg64 .rcx = 0#64 := by
    rw [hrb6]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [agreeExcept_af_regs hag5 .rcx]; simp [readReg64_setRFlags, readReg64_writeReg64_of_ne, h4eq .rcx (Or.inr (Or.inl rfl)), h1z.2.2]
  have hdf6 : rb6.rflags.df = false := by
    rw [hrb6, rflags_df_setRFlags, computeAdd_df,
      agreeExcept_af_df hag5, rflags_df_setRFlags, computeLogicFlags_df,
      hrb4, rflags_df_writeReg64, hrb3, rflags_df_setRFlags, computeSub_df,
      hrb2, rflags_df_setRFlags, computeAdd_df,
      hrb1, rflags_df_writeReg64, rflags_df_writeReg64, rflags_df_writeReg64]
    exact hdfE
  -- 0xf4: mov [main_tls+0x18], rdx; 0xfb: mov [main_tls+0x28], rdx
  refine step_reloc_st (r := { offset := 0xf7, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 20 })
    (off := 0xf4) (vaOff := 0x18) (pre := [0x48#8, 0x89#8, 0x15#8]) (suf := [])
    (oldBs := AsmCore.leBytes64 0#64) (newBs := AsmCore.leBytes64 0#64)
    (sz := .Q64) (src := .reg .rdx) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl rfl rfl
    (by rw [hinitTlsLen]; decide) (by decide) (by decide) decode_mov_rip64_rdx
    (by decide) (by decide)
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; exact congrArg Except.ok hrdx6)
    (fun m hcw => by dsimp [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]; simp [mem_write64_eq_writeBytes])
    (by rw [hmainBase]; sep_perm) ?_
  refine step_reloc_st (r := { offset := 0xfe, kind := .pc32, target := .atom main_tlsAtomId 0, addend := 36 })
    (off := 0xfb) (vaOff := 0x28) (pre := [0x48#8, 0x89#8, 0x15#8]) (suf := [])
    (oldBs := AsmCore.leBytes64 0#64) (newBs := AsmCore.leBytes64 0#64)
    (sz := .Q64) (src := .reg .rdx) (val := 0#64)
    hext (by decide) rfl hnotls (by decide) rfl rfl rfl rfl
    (by rw [hinitTlsLen]; decide) (by decide) (by decide) decode_mov_rip64_rdx
    (by decide) (by decide)
    (fun s hrbS => by dsimp [readOperand, readRmOperand, CpuState.readRegSize]; rw [state_readReg64 hrbS]; exact congrArg Except.ok hrdx6)
    (fun m hcw => by dsimp [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]; simp [mem_write64_eq_writeBytes])
    (by rw [hmainBase]; sep_perm) ?_
  have hreg6 : ∀ r, r = .rsp ∨ r = .r12 ∨ r = .r13 ∨ r = .r15 → rb6.readReg64 r = rbE.readReg64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl <;>
      (rw [hrb6]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [agreeExcept_af_regs hag5]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
       rw [h4eq _ (by simp), hrb1]; simp [readReg64_writeReg64_of_ne])
  have ht2 := init_tls_tail_2 (onExit := onExit) (oom := oom) (onFault := onFault) hpl
    (oldFs := oldFs) (sysinfoVal := sysinfoVal) (retAddr := retAddr) (cap := cap) (rb0 := rb0) (rb6 := rb6)
    (PostExtra := PostExtra) halign hdf0 hcap hcapRsp hcap264 hrdx6 hrcx6
    ((hreg6 .rsp (Or.inl rfl)).trans hrspE)
    ((hreg6 .r12 (Or.inr (Or.inl rfl))).trans hr12E)
    ((hreg6 .r13 (Or.inr (Or.inr (Or.inl rfl)))).trans hr13E)
    ((hreg6 .r15 (Or.inr (Or.inr (Or.inr rfl)))).trans hr15E) hdf6
  dsimp only at ht2
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.Entails.trans
    (by dsimp only [Rest]; sep_perm : _ ⊢
      (X86.ptsToU64 (pl.atomAddr main_tlsAtomId + 0x20#64) .full 0#64 ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
        CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs ∗ PostExtra) ∗ _)
    (X86.sepConj_elim_left _ _)))) ht2

/-- `__init_tls` satisfies `initTlsFnSpec` on static binaries with no `PT_TLS` program header. -/
public theorem init_tls_fnSpecAt
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (hpl : MuslX86TlsPlacement pl)
    (auxPtr phdrAddr : BitVec 64) (phnum : Nat) (phdrBytes : List (BitVec 8))
    (oldFs sysinfoVal : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_tls")
      (initTlsCodeBundle pl) (initTlsFnSpec pl auxPtr phdrAddr phnum phdrBytes oldFs sysinfoVal) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hinitTlsLen := init_tlsAtom_len
  have hnotls := init_tlsAtom_notls
  have hsimple := init_tlsAtom_simple
  have hdefBase : pl.codeTargetBase (.sym "__default_stacksize" false) = pl.symAddr "__default_stacksize" := by
    simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.default_stacksize_def]
  have hdynBase : pl.codeTargetBase (.sym "_DYNAMIC" true) = 0#64 := by
    simp [LinkPlacement.codeTargetBase, hpl.dynamic_undef]
  rw [hpl.init_tls_addr]
  intro rb0 retAddr cap halign hdf0 hcap
  dsimp only [initTlsFnSpec] at hcap
  dsimp only [initTlsFnSpec, initTlsCodeBundle, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [X86.emp_sepConj, X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded init_tlsAtom pl ∗
    ⌜rb0.readReg64 .rdi = auxPtr ∧ phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧ phdrBytes.length ≤ 2 ^ 64 ∧
     (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗ _) ?_
  refine pure_right_elim fun ⟨hrdi0, hphnum, hphlen, hph264, hnoTls⟩ => ?_
  refine stackBytes_bounds_ctx (sp := rb0.readReg64 .rsp) (cap := cap) (by sep_perm) fun hcapRsp hcap264 => ?_
  -- Split 3 push slots (24 B)
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64 - 8#64) (by omega : 8 ≤ cap - 8 - 8) (by omega) (by sep_perm) ?_
  let base := pl.atomAddr init_tlsAtom.id
  let sp1 := rb0.readReg64 .rsp - 8#64; let sp2 := sp1 - 8#64; let sp3 := sp2 - 8#64
  rw [show pl.atomAddr init_tlsAtomId = base + BitVec.ofNat 64 0 from (BitVec.add_zero base).symm]
  -- Bundle everything needed by `init_tls_tail` into `TailFrame` so entry steps stay fast!
  let TailFrame : X86.SepProp :=
    CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes sp3 (cap - 8 - 8 - 8) ∗
    BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
    X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
    X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
    X86.ptsTo (pl.symAddr "__libc" + 0x18#64) .full (List.replicate 8 0#8) ∗
    X86.ptsTo (pl.symAddr "__libc" + 0x20#64) .full (List.replicate 8 0#8) ∗
    X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
    X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗ X86.fsBaseOwn oldFs
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by dsimp only [TailFrame]; sep_perm : _ ⊢
    X86.regsOwn rb0 ∗ X86.ptsToUninit sp1 8 ∗ X86.ptsToUninit sp2 8 ∗ X86.ptsToUninit sp3 8 ∗
    X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗ X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
    X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
    X86.ptsTo phdrAddr .discarded phdrBytes ∗ RWDataAtomInit default_stacksizeAtom pl ∗ TailFrame)) ?_
  -- 0x00..0x06: push rbp; mov rbp, rsp; push r14; push rbx
  refine step_atom_push (off := 0) (bs := [0x55#8]) (src := .rbp) (spNew := sp1) (v := rb0.readReg64 .rbp)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide) rfl rfl (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rsp sp1
  have h1 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 1) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at h1
  refine step_atom_reg (off := 1) (nextOff := 4) rfl (by rw [hinitTlsLen]; decide) rfl h1 ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  refine step_atom_push (off := 4) (bs := [0x41#8, 0x56#8]) (src := .r14) (spNew := sp2) (v := rb0.readReg64 .r14)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [rb1, sp2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
    (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp sp2
  refine step_atom_push (off := 6) (bs := [0x53#8]) (src := .rbx) (spNew := sp3) (v := rb0.readReg64 .rbx)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
    (by simp [sp3, readReg64_writeReg64_self]) (by simp [rb1, readReg64_writeReg64_of_ne]) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp sp3
  have hrdi4 : rb4.readReg64 .rdi = auxPtr := by simp [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, hrdi0]
  -- 0x07: mov rcx, [rdi+0x28] (= phnum); 0x0b: test rcx, rcx; 0x0e: je 0xcf
  refine step_atom_ld64 (off := 7) (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x28#8]) (dst := .rcx) (base := .rdi)
    (disp := 0x28#64) (va := auxPtr + 0x28#64) (val := BitVec.ofNat 64 phnum) (q := .full)
    hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide) (by rw [hrdi4]) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rcx (BitVec.ofNat 64 phnum)
  have ht0b := step_test64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0xb) (bs := [0x48#8, 0x85#8, 0xc9#8])
    (r := .rcx) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
  rw [bv64_add_ofNat] at ht0b
  refine step_atom_reg_af (off := 0xb) rfl (by rw [hinitTlsLen]; decide) rfl ht0b fun rb6 hag6 => ?_
  have hj0e := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0xe)
    (bs := [0x0f#8, 0x84#8, 0xbb#8, 0x00#8, 0x00#8, 0x00#8])
    (cc := .e) (disp := 0xbb#64) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
  have hzf6 : rb6.rflags.zf = decide (phnum = 0) := by
    have hz := (hag6.2.2.1.2.2.2.1 rfl).symm; rw [hz]
    simp only [rb5, X86Regs.setRFlags, readReg64_writeReg64_self, computeLogicFlags, opSizeMask, bv64_and_mask64]
    change decide (BitVec.ofNat 64 phnum = 0#64) = decide (phnum = 0)
    by_cases h0 : phnum = 0
    · rw [h0]; decide
    · simp only [h0, decide_false, decide_eq_false_iff_not]
      intro hEq; have htn := congrArg BitVec.toNat hEq; simp [BitVec.toNat_ofNat] at htn; omega
  have htailCall : ∀ (rbE : X86Regs) (Drop : X86.SepProp),
      rbE.readReg64 .rsp = sp3 → rbE.readReg64 .r12 = rb0.readReg64 .r12 →
      rbE.readReg64 .r13 = rb0.readReg64 .r13 → rbE.readReg64 .r15 = rb0.readReg64 .r15 →
      rbE.rflags.df = false →
      X86.Reaches cfg (base + BitVec.ofNat 64 0xcf)
        (CodeAtomLoaded init_tlsAtom pl ∗ X86.regsOwn rbE ∗ Drop ∗
          X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗ X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
          X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗ TailFrame)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          (X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗ X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
           X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗
           X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl))) := by
    intro rbE Drop hrspE hr12E hr13E hr15E hdfE
    have ht := init_tls_tail (onExit := onExit) (oom := oom) (onFault := onFault) hpl
      (oldFs := oldFs) (sysinfoVal := sysinfoVal) (retAddr := retAddr) (cap := cap) (rb0 := rb0) (rbE := rbE)
      (PostExtra := X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗
        X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗ X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum))
      halign hdf0 hcap hcapRsp hcap264 hrspE hr12E hr13E hr15E hdfE
    dsimp only at ht
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_elim_right Drop _) (by dsimp only [TailFrame]; sep_perm))))
      (X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
        X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (by sep_perm)))))) ht)
  by_cases hph0 : phnum = 0
  · have h0epc : base + BitVec.ofNat 64 0xe + BitVec.ofNat 64 6 + 0xbb#64 = base + BitVec.ofNat 64 0xcf := by
      rw [bv64_add_ofNat, bv64_add_ofNat]
    simp only [List.length_cons, List.length_nil, evalCond, hzf6, hph0, decide_true, ↓reduceIte, h0epc] at hj0e
    refine step_atom_reg (off := 0xe) (nextOff := 0xcf) rfl (by rw [hinitTlsLen]; decide) rfl hj0e ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (by sep_perm : _ ⊢ (X86.ptsTo phdrAddr .discarded phdrBytes ∗ RWDataAtomInit default_stacksizeAtom pl) ∗
        X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗ X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
        X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗ TailFrame))) ?_
    refine htailCall rb6 (X86.ptsTo phdrAddr .discarded phdrBytes ∗ RWDataAtomInit default_stacksizeAtom pl)
      (by rw [agreeExcept_af_regs hag6 .rsp]; simp [rb5, rb4, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by rw [agreeExcept_af_regs hag6 .r12]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
      (by rw [agreeExcept_af_regs hag6 .r13]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
      (by rw [agreeExcept_af_regs hag6 .r15]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
      (by rw [agreeExcept_af_df hag6]; exact hdf0)
  · simp only [List.length_cons, List.length_nil, evalCond, hzf6, hph0, decide_false, Bool.false_eq_true, ↓reduceIte, bv64_add_ofNat] at hj0e
    refine step_atom_reg (off := 0xe) (nextOff := 0x14) rfl (by rw [hinitTlsLen]; decide) rfl hj0e ?_
    have hrdi6 : rb6.readReg64 .rdi = auxPtr := by
      rw [agreeExcept_af_regs hag6 .rdi]; simp [rb5, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdi4]
    have hdefInit : RWDataAtomInit default_stacksizeAtom pl ⊢
        X86.ptsToU32 (pl.symAddr "__default_stacksize") .full 0x20000#32 := by
      unfold RWDataAtomInit AtomSep.ObjLink.RWDataAtomInitG
      refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
      obtain ⟨hlen, hget⟩ := dataAtomRealizesSlice_noRelocs hreal rfl
      have hsl : slice = AsmCore.leBytes32 0x20000#32 := by
        refine List.ext_getElem (by rw [hlen]; decide) fun j hj1 hj2 => ?_
        have hj : j < 4 := by simpa [hlen, default_stacksizeAtom] using hj1
        rw [hget j hj]; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      rw [hsl, show pl.atomAddr default_stacksizeAtom.id = pl.symAddr "__default_stacksize" from hpl.default_stacksize_addr.symm]
      exact X86.Entails.rfl
    -- 0x14: mov rsi, [rdi+0x18]; 0x18: mov r9d, [__default_stacksize]; 0x1f: mov rdi, [rdi+0x20]
    refine step_atom_ld64 (off := 0x14) (bs := [0x48#8, 0x8b#8, 0x77#8, 0x18#8]) (dst := .rsi) (base := .rdi)
      (disp := 0x18#64) (va := auxPtr + 0x18#64) (val := phdrAddr) (q := .full)
      hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide) (by rw [hrdi6]) (by sep_perm) ?_
    let rb7 := rb6.writeReg64 .rsi phdrAddr
    refine step_reloc_ld32 (r := { offset := 0x1b, kind := .pc32, target := .sym "__default_stacksize" false, addend := -4 })
      (off := 0x18) (vaOff := 0) (pre := [0x44#8, 0x8b#8, 0x0d#8]) (dst := .r9) (q := .full) (val := 0x20000#32)
      hext (by decide) rfl hnotls (by decide) rfl rfl (by rw [hinitTlsLen]; decide) (by decide) (by decide)
      decode_mov_r9d_rip32
      (X86.Entails.trans (by sep_perm : _ ⊢ RWDataAtomInit default_stacksizeAtom pl ∗ _)
        (X86.sepConj_mono_left _ (by rw [hdefBase, BitVec.add_zero]; exact hdefInit))) ?_
    let rb8 := rb7.writeReg64 .r9 ((0x20000#32 : BitVec 32).zeroExtend 64)
    refine step_atom_ld64 (off := 0x1f) (bs := [0x48#8, 0x8b#8, 0x7f#8, 0x20#8]) (dst := .rdi) (base := .rdi)
      (disp := 0x20#64) (va := auxPtr + 0x20#64) (val := 56#64) (q := .full)
      hext rfl (by rw [hinitTlsLen]; decide) rfl (by decide) (by decide) (by decide)
      (by simp [readReg64_writeReg64_of_ne, hrdi6]) (by sep_perm) ?_
    let rb9 := rb8.writeReg64 .rdi 56#64
    -- 0x23: xor eax, eax; 0x25: mov r8d, _DYNAMIC (=0); 0x2b: mov r10d, 0x800000; 0x31: xor edx, edx; 0x33: mov r11, rsi
    have hx23 := step_xor_reg32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x23) (bs := [0x31#8, 0xc0#8])
      (r := .rax) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hx23
    refine step_atom_reg_af (off := 0x23) rfl (by rw [hinitTlsLen]; decide) rfl hx23 fun rb10 hag10 => ?_
    refine step_reloc_abs32_mov32 (r := { offset := 0x27, kind := .abs32, target := .sym "_DYNAMIC" true, addend := 0 })
      (off := 0x25) (pre := [0x41#8, 0xb8#8]) (dst := .r8) hext hsimple (by decide) rfl rfl
      (by decide) rfl rfl (by rw [hinitTlsLen]; decide) (by decide) decode_mov_r8d_imm32 fun _ => ?_
    rw [hdynBase]
    let rb11 := rb10.writeReg64 .r8 0#64
    have hm2b := step_mov_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x2b) (imm := 0x800000#64)
      (bs := [0x41#8, 0xba#8, 0x00#8, 0x00#8, 0x80#8, 0x00#8]) (dst := .r10) (rb := rb11)
      (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hm2b
    refine step_atom_reg (off := 0x2b) (nextOff := 0x31) rfl (by rw [hinitTlsLen]; decide) rfl hm2b ?_
    let rb12 := rb11.writeReg64 .r10 (((0x800000#64 : BitVec 64).truncate 32).zeroExtend 64)
    have hx31 := step_xor_reg32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x31) (bs := [0x31#8, 0xd2#8])
      (r := .rdx) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hx31
    refine step_atom_reg_af (off := 0x31) rfl (by rw [hinitTlsLen]; decide) rfl hx31 fun rb13 hag13 => ?_
    have hm33 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x33) (bs := [0x49#8, 0x89#8, 0xf3#8])
      (dst := .r11) (src := .rsi) (rb := rb13) (hext _) (by decide) (by decide) (by decide)
    rw [bv64_add_ofNat] at hm33
    refine step_atom_reg (off := 0x33) (nextOff := 0x36) rfl (by rw [hinitTlsLen]; decide) rfl hm33 ?_
    let rb14 := rb13.writeReg64 .r11 (rb13.readReg64 .rsi)
    have hreg14 : ∀ r, r = .rcx ∨ r = .rdi ∨ r = .r9 ∨ r = .rsp ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r15 →
        rb14.readReg64 r = rb9.readReg64 r := by
      intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [rb14, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
         rw [agreeExcept_af_regs hag13]; simp only [rb12, rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true];
         rw [agreeExcept_af_regs hag10]; simp only [readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    have hdf14 : rb14.rflags.df = false := by
      change rb13.rflags.df = false; rw [agreeExcept_af_df hag13]
      change rb10.rflags.df = false; rw [agreeExcept_af_df hag10]
      change rb6.rflags.df = false; rw [agreeExcept_af_df hag6]; exact hdf0
    let LoopFrame : X86.SepProp :=
      X86.ptsToU64 sp1 .full (rb0.readReg64 .rbp) ∗ X86.ptsToU64 sp2 .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 sp3 .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (auxPtr + 0x18#64) .full phdrAddr ∗ X86.ptsToU64 (auxPtr + 0x20#64) .full 56#64 ∗
      X86.ptsToU64 (auxPtr + 0x28#64) .full (BitVec.ofNat 64 phnum) ∗ TailFrame
    refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (by rw [hdefBase, BitVec.add_zero]; dsimp only [LoopFrame]; sep_perm : _ ⊢
        X86.ptsToU32 (pl.symAddr "__default_stacksize") .full 0x20000#32 ∗
        X86.ptsTo phdrAddr .discarded phdrBytes ∗ LoopFrame))) ?_
    refine init_tls_phdr_loop (Frame := LoopFrame) hext hnotls hdefBase hphnum hphlen hph264 hnoTls
      sp3 sp1 (rb0.readReg64 .r12) (rb0.readReg64 .r13) (rb0.readReg64 .r15)
      (fun rbE defStack' hrspE _ hr12E hr13E hr15E hdfE =>
        X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (by dsimp only [LoopFrame]; sep_perm : _ ⊢
            (X86.ptsToU32 (pl.symAddr "__default_stacksize") .full defStack' ∗ X86.ptsTo phdrAddr .discarded phdrBytes) ∗ _)))
          (htailCall rbE _ hrspE hr12E hr13E hr15E hdfE))
      phnum 0 rb14 0x20000#32 (by omega) (by omega)
      (by simp only [rb14, readReg64_writeReg64_self, Nat.mul_zero, BitVec.add_zero]
          rw [agreeExcept_af_regs hag13 .rsi]; simp only [rb12, rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag10 .rsi]; simp [rb9, rb8, rb7, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by rw [hreg14 .rcx (Or.inl rfl)]; simp only [rb9, rb8, rb7, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag6 .rcx]; simp [rb5, readReg64_setRFlags, readReg64_writeReg64_self])
      (by rw [hreg14 .rdi (Or.inr (Or.inl rfl))]; simp [rb9, readReg64_writeReg64_self])
      (by simp only [rb14, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag13 .rdx]; simp [readReg64_setRFlags, readReg64_writeReg64_self])
      (by simp only [rb14, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag13 .r8]; simp [rb12, rb11, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp only [rb14, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag13 .r10]; simp [rb12, readReg64_setRFlags]; rfl)
      (by rw [hreg14 .r9 (Or.inr (Or.inr (Or.inl rfl)))]; simp [rb9, rb8, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by rw [hreg14 .rsp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; simp only [rb9, rb8, rb7, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag6 .rsp]; simp [rb5, rb4, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by rw [hreg14 .rbp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; simp only [rb9, rb8, rb7, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag6 .rbp]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by rw [hreg14 .r12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; simp only [rb9, rb8, rb7, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag6 .r12]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
      (by rw [hreg14 .r13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; simp only [rb9, rb8, rb7, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag6 .r13]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
      (by rw [hreg14 .r15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]; simp only [rb9, rb8, rb7, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [agreeExcept_af_regs hag6 .r15]; simp [rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne])
      hdf14


end VerifiedLibraries.MuslX86
