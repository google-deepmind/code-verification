/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves

/-!
# Musl x86-64 `__syscall_cp` / `__syscall_cp_c` Proofs (`VerifiedLibraries.MuslX86.Proofs.SyscallCp`)

Proves generic syscall-marshaling specs for `syscall_cp_cAtom` (`sccp`) and
`syscall_cpAtom` (`__syscall_cp`), plus shared arithmetic/stepping helpers used by
`Write.lean` and `ReadWrite.lean`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Shared Stepping & Stack-Reclamation Helpers -/

theorem step_mov64_eq {cfg : RunCfg} {pc pcNext val : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length))
    (hpc : pc + BitVec.ofNat 64 bs.length = pcNext)
    (hval : rb.readReg64 src = val)
    (hrb : rb' = rb.writeReg64 dst val) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pcNext⌝ ∗ X86.regsOwn rb') := by
  subst hpc; subst hrb; rw [← hval]
  exact step_mov_reg64_reg64 hext hpos hle15 hdec

theorem bv64_sub8_add16 (x : BitVec 64) : (x - 8#64) + 0x10#64 = x + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_sub_sub_8 (x : BitVec 64) (k : Nat) :
    x - BitVec.ofNat 64 k - 8#64 = x - BitVec.ofNat 64 (k + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_sub24_add16 (x : BitVec 64) : (x - 24#64) + 0x10#64 = x - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_sub32_add8 (x : BitVec 64) : (x - 32#64) + 8#64 = x - 24#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem truncate32_signExtend64 (v : BitVec 32) :
    (v.signExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.signExtend 64 v)).getLsbD i = v.getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have hi64 : i < 64 := by omega
  simp [hi, hi64]

theorem ofNat64_lt_errThreshold {n : Nat} (hle : n ≤ AsmCore.MAX_RW_COUNT) :
    BitVec.ofNat 64 n < 0xfffffffffffff001#64 := by
  have hmax : AsmCore.MAX_RW_COUNT = 0x7ffff000 := rfl
  change (BitVec.ofNat 64 n).toNat < (0xfffffffffffff001#64).toNat
  simp only [BitVec.toNat_ofNat]
  omega

theorem join_uninit_slot {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hpre : P ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ F)
    (hk : X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ F) post) :
    X86.Reaches cfg pc P post := by
  refine X86.Reaches.mono_pre (X86.Entails.trans hpre ?_) hk
  rw [← X86.stackBytes_split_eq h8 h264]
  exact X86.Entails.rfl

/-- Loaded code bundle required by `readAtom` and `writeAtom`. -/
@[expose] def ioCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance sepPersistent_ioCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (ioCodeBundle pl) := by
  unfold ioCodeBundle; infer_instance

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

/-! ## 2. Generic `__syscall_cp_c` (`sccp`) & `__syscall_cp` Rules -/

/-- Generic stepping proof for `syscall_cp_cAtom` (`sccp`): marshals the 6 register args
    plus 7th stack argument `[rsp + 8]` into Linux x86-64 syscall registers, executes
    `hsys` at `base + 29`, restores `rbp`, reclaims its 8-byte stack slot, and returns
    `retVal` in `rax`. -/
theorem syscall_cp_c_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr arg7 retVal : BitVec 64} {cap : Nat} {q7 : Dfrac}
    {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcap : 8 ≤ cap)
    (hsys : ∀ rbSys : X86Regs,
      rbSys.regs.get .rax = rb.readReg64 .rdi →
      rbSys.regs.get .rdi = rb.readReg64 .rsi →
      rbSys.regs.get .rsi = rb.readReg64 .rdx →
      rbSys.regs.get .rdx = rb.readReg64 .rcx →
      rbSys.regs.get .r10 = rb.readReg64 .r8 →
      rbSys.regs.get .r8  = rb.readReg64 .r9 →
      rbSys.regs.get .r9  = arg7 →
      X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 29#64)
        (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 29#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 31#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys retVal ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId)
      (CodeAtomLoaded syscall_cp_cAtom pl ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) q7 arg7 ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rax = retVal ∧ SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) q7 arg7 ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr syscall_cp_cAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  have hcodeAll : CodeAtomLoaded syscall_cp_cAtom pl ⊢ X86.codeAt base syscall_cp_cAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes)
      (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 4#64) [0x4d#8, 0x89#8, 0xcb#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 4) (len := 3) (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x89#8, 0xf8#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 7) (len := 3) (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 10#64) [0x4c#8, 0x8b#8, 0x4d#8, 0x10#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 10) (len := 4) (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 14#64) [0x48#8, 0x89#8, 0xf7#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 14) (len := 3) (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 17#64) [0x48#8, 0x89#8, 0xd6#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 17) (len := 3) (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x89#8, 0xca#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 20) (len := 3) (by decide) (by decide) (by decide)
  have hc23 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 23#64) [0x4d#8, 0x89#8, 0xc2#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 23) (len := 3) (by decide) (by decide) (by decide)
  have hc26 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 26#64) [0x4d#8, 0x89#8, 0xd8#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 26) (len := 3) (by decide) (by decide) (by decide)
  have hc29 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 29#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 29) (len := 2) (by decide) (by decide) (by decide)
  have hc31 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 31#64) [0x5d#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 31) (len := 1) (by decide) (by decide) (by decide)
  have hc32 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 32#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 32) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
  refine split_stackBytes_pre hcap h264 ?_
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov rbp, rsp
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 4: mov r11, r9
  let rb3 := rb2.writeReg64 .r11 (rb.readReg64 .r9)
  refine step_bind hc4 (step_mov64_eq (cfg := cfg) (pc := base + 4#64) (pcNext := base + 7#64)
    (bs := [0x4d#8, 0x89#8, 0xcb#8]) (dst := .r11) (src := .r9) (rb := rb2) (rb' := rb3)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 7: mov rax, rdi
  let rb4 := rb3.writeReg64 .rax (rb.readReg64 .rdi)
  refine step_bind hc7 (step_mov64_eq (cfg := cfg) (pc := base + 7#64) (pcNext := base + 10#64)
    (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb3) (rb' := rb4)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 10: mov r9, [rbp+0x10]
  let rb5 := rb4.writeReg64 .r9 arg7
  have hs10 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0x4c#8, 0x8b#8, 0x4d#8, 0x10#8] ∗ X86.regsOwn rb4 ∗
        X86.ptsToU64 (rsp + 8#64) q7 arg7)
      (fun pc' => ⌜pc' = base + 14#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 (rsp + 8#64) q7 arg7) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 10#64) (disp := 0x10#64)
      (bs := [0x4c#8, 0x8b#8, 0x4d#8, 0x10#8]) (dst := .r9) (base := .rbp) (rb := rb4) (q := q7) (v := arg7)
      (hext _) (by decide) (by decide) (by decide)
    have haddr : rb4.readReg64 .rbp + 0x10#64 = rsp + 8#64 := by
      change rsp1 + 0x10#64 = rsp + 8#64; exact bv64_sub8_add16 rsp
    dsimp only at h; rw [haddr] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc10 hs10 (by sep_perm) ?_
  -- 14..26: marshal rdi, rsi, rdx, r10, r8
  let rb6 := rb5.writeReg64 .rdi (rb.readReg64 .rsi)
  refine step_bind hc14 (step_mov64_eq (cfg := cfg) (pc := base + 14#64) (pcNext := base + 17#64)
    (bs := [0x48#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rb5) (rb' := rb6)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rsi (rb.readReg64 .rdx)
  refine step_bind hc17 (step_mov64_eq (cfg := cfg) (pc := base + 17#64) (pcNext := base + 20#64)
    (bs := [0x48#8, 0x89#8, 0xd6#8]) (dst := .rsi) (src := .rdx) (rb := rb6) (rb' := rb7)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rdx (rb.readReg64 .rcx)
  refine step_bind hc20 (step_mov64_eq (cfg := cfg) (pc := base + 20#64) (pcNext := base + 23#64)
    (bs := [0x48#8, 0x89#8, 0xca#8]) (dst := .rdx) (src := .rcx) (rb := rb7) (rb' := rb8)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .r10 (rb.readReg64 .r8)
  refine step_bind hc23 (step_mov64_eq (cfg := cfg) (pc := base + 23#64) (pcNext := base + 26#64)
    (bs := [0x4d#8, 0x89#8, 0xc2#8]) (dst := .r10) (src := .r8) (rb := rb8) (rb' := rb9)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .r8 (rb.readReg64 .r9)
  refine step_bind hc26 (step_mov64_eq (cfg := cfg) (pc := base + 26#64) (pcNext := base + 29#64)
    (bs := [0x4d#8, 0x89#8, 0xd8#8]) (dst := .r8) (src := .r11) (rb := rb9) (rb' := rb10)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 29: syscall
  have hsSys : X86.Reaches cfg (base + 29#64)
      (X86.codeAt (base + 29#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rb10 ∗ P)
      (fun pc' => ⌜pc' = base + 31#64⌝ ∗ X86.Reaches.afterSyscallRegsOwn rb10 retVal ∗ Q) :=
    hsys rb10 rfl rfl rfl rfl rfl rfl rfl
  refine step_bind hc29 hsSys (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb11 := X86.Reaches.afterSyscallRegs rb10 rcx' r11' retVal
  -- 31: pop rbp
  let rb12 := (rb11.writeReg64 .rsp (rsp1 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hrsp_back : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; rw [BitVec.sub_add_cancel]
  have hs31 : X86.Reaches cfg (base + 31#64)
      (X86.codeAt (base + 31#64) [0x5d#8] ∗ X86.regsOwn rb11 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 32#64⌝ ∗ X86.regsOwn rb12 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr11 : rb11.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 31#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb11) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    rw [hr11] at h; simpa [rb12, bv64_add_ofNat] using h
  refine step_bind hc31 hs31 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) hcap h264 (by sep_perm) ?_
  -- 32: ret
  let rb13 := rb12.writeReg64 .rsp (rsp + 8#64)
  have hsRet : X86.Reaches cfg (base + 32#64)
      (X86.codeAt (base + 32#64) [0xc3#8] ∗ X86.regsOwn rb12 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr) := by
    have hr12 : rb12.readReg64 .rsp = rsp := by
      simp [rb12, hrsp_back, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
    have h := step_ret (cfg := cfg) (pc := base + 32#64) (retAddr := retAddr) (rb := rb12) (q := .full) (hext _)
    rw [hr12] at h; simpa [rb13, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ X86.ptsToU64 (rsp + 8#64) q7 arg7 ∗ Q)
      (step_with_code hc32 hsRet))
  have hrax13 : rb13.readReg64 .rax = retVal := rfl
  have hpres : SysvPreserved sysv6Cc rb rb13 := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, rsp,
        X86.Reaches.afterSyscallRegs, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsToU64 (rsp + 8#64) q7 arg7 ∗ Q) ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb13)
  exact X86.pure_sepConj_intro_left ⟨hrax13, hpres⟩ X86.Entails.rfl

/-- Generic stepping proof for `syscall_cpAtom` (`__syscall_cp`): frame-stub tail-call to
    `syscall_cp_cAtom` (`__syscall_cp_c`). -/
theorem syscall_cp_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr arg7 retVal : BitVec 64} {cap : Nat} {q7 : Dfrac}
    {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslX86IoPlacement pl)
    (hcap : 8 ≤ cap)
    (hsys : ∀ rbSys : X86Regs,
      rbSys.regs.get .rax = rb.readReg64 .rdi →
      rbSys.regs.get .rdi = rb.readReg64 .rsi →
      rbSys.regs.get .rsi = rb.readReg64 .rdx →
      rbSys.regs.get .rdx = rb.readReg64 .rcx →
      rbSys.regs.get .r10 = rb.readReg64 .r8 →
      rbSys.regs.get .r8  = rb.readReg64 .r9 →
      rbSys.regs.get .r9  = arg7 →
      X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 29#64)
        (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 29#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 31#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys retVal ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr syscall_cpAtomId)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) q7 arg7 ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rax = retVal ∧ SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) q7 arg7 ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr syscall_cpAtom.id
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have h10 : slice.length = 10 := hb.1
  have hTgt : (base + BitVec.ofNat 64 10) + (X86.Obj.word32OfBytesLE slice 6).signExtend 64 =
      pl.atomAddr syscall_cp_cAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x6, kind := .plt32, target := .sym "__syscall_cp_c" true, addend := -4 })
      (by simp [syscall_cpAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [syscall_cpAtom] at hr1; rcases hr1 with rfl; decide)
      hpl.syscall_cp_c_def 10
    simpa [base, LinkPlacement.targetBase, hpl.syscall_cp_c_addr] using h
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 6) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 1) (by decide) (by decide) (by decide)
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0xe9#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 5) (len := 5) (by decide)
    have hsplit : (slice.drop 5).take 5 = (slice.drop 5).take 1 ++ (slice.drop 6).take 4 := list_take_split slice 5 1 4
    have hop : (slice.drop 5).take 1 = [0xe9#8] := by
      simpa [syscall_cpAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 5) (len := 1) (by decide)
    rw [hsplit, hop, hABs] at h; simpa [base] using h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
  refine split_stackBytes_pre hcap h264 ?_
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov rbp, rsp
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 4: pop rbp
  let rb3 := (rb2.writeReg64 .rsp (rsp1 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hrsp_back : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; rw [BitVec.sub_add_cancel]
  have hrb3Eq : rb3 = rb := by
    cases rb with | mk regs xmms rflags mxcsr =>
    simp only [rb3, rb2, rb1, hrsp_back, rsp, X86Regs.writeReg64, X86Regs.readReg64]
    cases regs; simp [RegFile.get, RegFile.set]
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x5d#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr2 : rb2.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb2) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    rw [hr2] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  rw [hrb3Eq]
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) hcap h264 (by sep_perm) ?_
  -- 5: jmp __syscall_cp_c
  have hs5 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0xe9#8, a0, a1, a2, a3] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId⌝ ∗ X86.regsOwn rb) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 5#64) (rb := rb)
      (hext _) (by simp) (by simp) (decode_jmpRel_5 a0 a1 a2 a3)
    have htgt : base + 5#64 + BitVec.ofNat 64 [0xe9#8, a0, a1, a2, a3].length +
        (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = pl.atomAddr syscall_cp_cAtomId := by
      simp only [List.length_cons, List.length_nil, hAW, bv64_add_ofNat]; exact hTgt
    rw [htgt] at h; exact h
  refine step_bind hc5 hs5 (by sep_perm) ?_
  have hTail := syscall_cp_c_generic (cfg := cfg) (pl := pl) (rb := rb) (retAddr := retAddr)
    (arg7 := arg7) (retVal := retVal) (cap := cap) (q7 := q7) (P := P) (Q := Q) hprog hcap hsys
  refine X86.Reaches.mono_pre ?_ hTail
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((CodeAtomLoaded syscall_cp_cAtom pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ X86.ptsToU64 (rsp + 8#64) q7 arg7 ∗ P) ∗ _)) ?_
  exact X86.sepConj_elim_left _ _

end VerifiedLibraries.MuslX86

end
