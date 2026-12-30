/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaEpilogue

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSteps

/-!
# Anonymous `PROT_NONE` `mmap` Fallback for `__malloc_alloc_meta` (`AllocMetaMmap`)

Proves `allocMeta_mmap_12e_cont` (`0x12e..0x18f -> 0x297`), parameterized over `hMprotect297`
so it compiles in parallel with `AllocMetaLink` and `AllocMetaBrk`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocMetaSlow

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSteps hiding step_bind
open scoped X86.SepNotation

/-! ## Stage 1: Prepare `__mmap` Arguments (`0x12e..0x156`) -/

private theorem allocMeta_mmap_12e_to_156
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {shift : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hsh23 : shift ≤ 23) (hwf : AllocMetaRegsWf rb0 rb)
    (hCont : ∀ rbF : X86Regs,
      AllocMetaRegsWf rb0 rbF →
      rbF.readReg64 .rbp = BitVec.ofNat 64 (2 ^ (shift + 1)) →
      rbF.readReg64 .rsi = BitVec.ofNat 64 (4096 * 2 ^ (shift + 1)) →
      rbF.readReg64 .rdx = 0#64 →
      rbF.readReg64 .rcx = 0x22#64 →
      rbF.readReg64 .r9 = 0#64 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr malloc_alloc_metaAtomId + 0x156#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbF ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT)
           .full (BitVec.ofNat 64 shift) ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr malloc_alloc_metaAtomId + 0x12e#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT)
         .full (BitVec.ofNat 64 shift) ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let nPages : Nat := 2 ^ (shift + 1)
  have hnPages_le : nPages ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  -- `0x12e`: `mov META_ALLOC_SHIFT(%rip), %rcx` (7B, reloc `0x131`, addend `0x2c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x12e) (relocOff := 0x131) (len := 7) (addend := 0x2c)
    (pfx := [0x48#8, 0x8b#8, 0x0d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨b0, b1, b2, b3, hc12e, ha12e⟩
  have hdec12e : X86.decode [0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rcx) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs12e := step_mov_load64 (cfg := cfg) (pc := base + 0x12e#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT)
    (bs := [0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3]) (dst := .rcx) (rb := rb) (q := .full)
    (v := BitVec.ofNat 64 shift) rfl (by simp) (by simp) hdec12e
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x12e#64 + 7#64 = base + BitVec.ofNat 64 (0x12e + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha12e]; rfl)
  refine step_bind (by simpa using hc12e) hs12e (by sep_perm) ?_
  rw [show base + 0x12e#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x135#64 by rw [BitVec.add_assoc]; rfl]
  let rb135 := rb.writeReg64 .rcx (BitVec.ofNat 64 shift)
  -- `0x135`: `mov $2, %ebp` (5B)
  have hc135 := allocMeta_noReloc (off := 0x135) (len := 5) (bs := [0xbd#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc135 (step_mov_r32_imm (bs := [0xbd#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rbp) (imm := 2#64) (rb := rb135) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  rw [show base + 0x135#64 + BitVec.ofNat 64 [0xbd#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x13a#64 by rw [BitVec.add_assoc]; rfl]
  let rb13a := rb135.writeReg64 .rbp ((2#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x13a`: `xor %edx, %edx` (2B)
  have hc13a := allocMeta_noReloc (off := 0x13a) (len := 2) (bs := [0x31#8, 0xd2#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc13a (step_xor_r32_self (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb13a)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x13a#64 + BitVec.ofNat 64 [0x31#8, 0xd2#8].length = base + 0x13c#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbA => reaches_step_pure_elim fun hagA => ?_
  obtain ⟨hregsA, _, _, hdfA, _, _, _, _⟩ := agreeExcept_af_preserves hagA
  -- `0x13c`: `xor %edi, %edi` (2B)
  have hc13c := allocMeta_noReloc (off := 0x13c) (len := 2) (bs := [0x31#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc13c (step_xor_r32_self (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rbA)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x13c#64 + BitVec.ofNat 64 [0x31#8, 0xff#8].length = base + 0x13e#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbB => reaches_step_pure_elim fun hagB => ?_
  obtain ⟨hregsB, _, _, hdfB, _, _, _, _⟩ := agreeExcept_af_preserves hagB
  -- `0x13e`: `xor %r9d, %r9d` (3B)
  have hc13e := allocMeta_noReloc (off := 0x13e) (len := 3) (bs := [0x45#8, 0x31#8, 0xc9#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc13e (step_xor_r32_self (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rbB)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x13e#64 + BitVec.ofNat 64 [0x45#8, 0x31#8, 0xc9#8].length = base + 0x141#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbC => reaches_step_pure_elim fun hagC => ?_
  obtain ⟨hregsC, _, _, hdfC, _, _, _, _⟩ := agreeExcept_af_preserves hagC
  -- `0x141`: `mov $0xffffffff, %r8d` (6B)
  have hc141 := allocMeta_noReloc (off := 0x141) (len := 6) (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc141 (step_mov_r32_imm (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .r8) (imm := 0xffffffff#64) (rb := rbC)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x141#64 + BitVec.ofNat 64 [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8].length =
      base + 0x147#64 by rw [BitVec.add_assoc]; rfl]
  let rbD := rbC.writeReg64 .r8 ((0xffffffff#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  have hclVal : ((rbD.readReg8 .cl).toNat &&& 63) = shift := by
    have hrcx : rbD.readReg64 .rcx = BitVec.ofNat 64 shift := by
      dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .rcx = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 .rcx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbB.regs.get .rcx = _; rw [hregsB]
      change (rbA.writeReg64 .rdi 0#64).readReg64 .rcx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbA.regs.get .rcx = _; rw [hregsA]
      change (((rb.writeReg64 .rcx _).writeReg64 .rbp _).writeReg64 .rdx 0#64).readReg64 .rcx = _
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self]
    have hcl : (rbD.readReg8 .cl).toNat = shift := by
      have hclEq : rbD.readReg8 .cl = (rbD.readReg64 .rcx).truncate 8 := rfl
      rw [hclEq, hrcx, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hcl]
    have : shift % 64 = shift := Nat.mod_eq_of_lt (by omega)
    simpa [Nat.and_two_pow_sub_one_eq_mod _ 6] using this
  have hrbpD : rbD.readReg64 .rbp = 2#64 := by
    dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rbC.regs.get .rbp = _; rw [hregsC]
    change (rbB.writeReg64 .r9 0#64).readReg64 .rbp = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rbB.regs.get .rbp = _; rw [hregsB]
    change (rbA.writeReg64 .rdi 0#64).readReg64 .rbp = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rbA.regs.get .rbp = _; rw [hregsA]
    change (((rb.writeReg64 .rcx _).writeReg64 .rbp _).writeReg64 .rdx 0#64).readReg64 .rbp = _
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
  have hwfD : AllocMetaRegsWf rb0 rbD ∧ rbD.readReg64 .rdx = 0#64 ∧
      rbD.readReg64 .rdi = 0#64 ∧ rbD.readReg64 .r9 = 0#64 := by
    have hreg : ∀ r, r ≠ .rcx → r ≠ .rbp → r ≠ .rdx → r ≠ .rdi → r ≠ .r9 → r ≠ .r8 →
        rbD.readReg64 r = rb.readReg64 r := by
      intro r h1 h2 h3 h4 h5 h6
      dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ h6.symm]
      change rbC.regs.get r = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h5.symm]
      change rbB.regs.get r = _; rw [hregsB]
      change (rbA.writeReg64 .rdi 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h4.symm]
      change rbA.regs.get r = _; rw [hregsA]
      change (((rb.writeReg64 .rcx _).writeReg64 .rbp _).writeReg64 .rdx 0#64).readReg64 r = _
      rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
          readReg64_writeReg64_of_ne _ h1.symm]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩, ?_, ?_, ?_⟩
    · rw [hreg .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.1
    · rw [hreg .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.1
    · rw [hreg .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.2.1
    · rw [hreg .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.2.2.1
    · dsimp only [rbD]; change rbC.rflags.df = false; rw [hdfC]
      change rbB.rflags.df = false; rw [hdfB]; change rbA.rflags.df = false; rw [hdfA]
      exact hwf.2.2.2.2.1
    · dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .rdx = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 .rdx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbB.regs.get .rdx = _; rw [hregsB]
      change (rbA.writeReg64 .rdi 0#64).readReg64 .rdx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbA.regs.get .rdx = _; rw [hregsA]
      exact readReg64_writeReg64_self _ .rdx 0#64
    · dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .rdi = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 .rdi = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbB.regs.get .rdi = _; rw [hregsB]
      exact readReg64_writeReg64_self _ .rdi 0#64
    · dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .r9 = _; rw [hregsC]
      exact readReg64_writeReg64_self _ .r9 0#64
  -- Join at `0x14a..0x156`
  have hAfterShl : ∀ rbE : X86Regs,
      AllocMetaRegsWf rb0 rbE →
      rbE.readReg64 .rbp = BitVec.ofNat 64 nPages →
      rbE.readReg64 .rdx = 0#64 →
      rbE.readReg64 .rdi = 0#64 →
      rbE.readReg64 .r9 = 0#64 →
      X86.Reaches cfg (base + 0x14a#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbE ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 shift) ∗ F)
        post := by
    intro rbE hwfE hrbpE hrdxE _ hr9E
    -- `0x14a`: `mov $0x22, %ecx` (5B)
    have hc14a := allocMeta_noReloc (off := 0x14a) (len := 5) (bs := [0xb9#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine step_bind hc14a (step_mov_r32_imm (bs := [0xb9#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8])
      (dst := .rcx) (imm := 0x22#64) (rb := rbE)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show base + 0x14a#64 + BitVec.ofNat 64 [0xb9#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8].length =
        base + 0x14f#64 by rw [BitVec.add_assoc]; rfl]
    let rbE1 := rbE.writeReg64 .rcx ((0x22#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
    -- `0x14f`: `mov %rbp, %rsi` (3B)
    have hc14f := allocMeta_noReloc (off := 0x14f) (len := 3) (bs := [0x48#8, 0x89#8, 0xee#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine step_bind hc14f (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xee#8])
      (dst := .rsi) (src := .rbp) (rb := rbE1) rfl (by decide) (by decide) (by decide))
      (by sep_perm) ?_
    rw [show base + 0x14f#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xee#8].length =
        base + 0x152#64 by rw [BitVec.add_assoc]; rfl]
    let rbE2 := rbE1.writeReg64 .rsi (rbE1.readReg64 .rbp)
    -- `0x152`: `shl $0xc, %rsi` (4B)
    have hc152 := allocMeta_noReloc (off := 0x152) (len := 4) (bs := [0x48#8, 0xc1#8, 0xe6#8, 0x0c#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine step_bind hc152 (step_shl_r64_imm (bs := [0x48#8, 0xc1#8, 0xe6#8, 0x0c#8])
      (r := .rsi) (cnt := 12#8) (rb := rbE2) (by decide)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [show base + 0x152#64 + BitVec.ofNat 64 [0x48#8, 0xc1#8, 0xe6#8, 0x0c#8].length =
        base + 0x156#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_step_exists_elim fun rbF => reaches_step_pure_elim fun ⟨hregsF, hdfF⟩ => ?_
    have hregF : ∀ r, r ≠ .rcx → r ≠ .rsi → rbF.readReg64 r = rbE.readReg64 r := by
      intro r h1 h2
      change rbF.regs.get r = _; rw [hregsF]
      change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 r = _
      rw [readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h2.symm,
          readReg64_writeReg64_of_ne _ h1.symm]
    have hwfF : AllocMetaRegsWf rb0 rbF :=
      ⟨by rw [hregF .rsp (by decide) (by decide)]; exact hwfE.1,
       by rw [hregF .r13 (by decide) (by decide)]; exact hwfE.2.1,
       by rw [hregF .r14 (by decide) (by decide)]; exact hwfE.2.2.1,
       by rw [hregF .r15 (by decide) (by decide)]; exact hwfE.2.2.2.1,
       by rw [hdfF]; exact hwfE.2.2.2.2.1, hwfE.2.2.2.2.2⟩
    have hrbpF : rbF.readReg64 .rbp = BitVec.ofNat 64 nPages := by
      rw [hregF .rbp (by decide) (by decide)]; exact hrbpE
    have hrsiF : rbF.readReg64 .rsi = BitVec.ofNat 64 (4096 * nPages) := by
      change rbF.regs.get .rsi = _; rw [hregsF]
      change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rsi = _
      rw [readReg64_writeReg64_self, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hrbpE]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (12#8 : BitVec 8).toNat = 12 from rfl]
      have hpow24 : (2 : Nat) ^ 24 = 16777216 := by decide
      have hlt1 : nPages < 2 ^ 64 := by omega
      have hlt2 : 4096 * nPages < 2 ^ 64 := by omega
      have hsh : nPages <<< 12 = 4096 * nPages := by rw [Nat.shiftLeft_eq]; omega
      rw [Nat.mod_eq_of_lt hlt1, hsh, Nat.mod_eq_of_lt hlt2]
    have hrcxF : rbF.readReg64 .rcx = 0x22#64 := by
      change rbF.regs.get .rcx = _; rw [hregsF]
      change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rcx = _
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self]; rfl
    exact X86.Reaches.mono_pre (by sep_perm)
      (hCont rbF hwfF hrbpF hrsiF
        (by rw [hregF .rdx (by decide) (by decide)]; exact hrdxE)
        hrcxF
        (by rw [hregF .r9 (by decide) (by decide)]; exact hr9E))
  -- `0x147`: `shl %cl, %rbp` (3B: `48 d3 e5`)
  have hc147 := allocMeta_noReloc (off := 0x147) (len := 3) (bs := [0x48#8, 0xd3#8, 0xe5#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases hSh0 : shift = 0
  · have hcnt0 : ((rbD.readReg8 .cl).toNat &&& 63) = 0 := by rw [hclVal, hSh0]
    have hs147 := X86.step_shl64_reg_cl_zero (cfg := cfg) (pc := base + 0x147#64)
      (bs := [0x48#8, 0xd3#8, 0xe5#8]) (dst := .rbp) (rb := rbD) rfl (by decide) (by decide) (by decide) hcnt0
    refine step_bind hc147 hs147 (by sep_perm) ?_
    rw [show base + 0x147#64 + BitVec.ofNat 64 [0x48#8, 0xd3#8, 0xe5#8].length =
        base + 0x14a#64 by rw [BitVec.add_assoc]; rfl]
    have hrbpEq : rbD.readReg64 .rbp = BitVec.ofNat 64 nPages := by
      rw [hrbpD]; dsimp only [nPages]; rw [hSh0]
    exact X86.Reaches.mono_pre (by sep_perm) (hAfterShl rbD hwfD.1 hrbpEq hwfD.2.1 hwfD.2.2.1 hwfD.2.2.2)
  · have hcntNz : ((rbD.readReg8 .cl).toNat &&& 63) ≠ 0 := by rw [hclVal]; exact hSh0
    have hs147 := X86.step_shl64_reg_cl_nonzero (cfg := cfg) (pc := base + 0x147#64)
      (bs := [0x48#8, 0xd3#8, 0xe5#8]) (dst := .rbp) (rb := rbD) rfl (by decide) (by decide) (by decide) hcntNz
    refine step_bind hc147 hs147 (by sep_perm) ?_
    rw [show base + 0x147#64 + BitVec.ofNat 64 [0x48#8, 0xd3#8, 0xe5#8].length =
        base + 0x14a#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_step_exists_elim fun rbE => reaches_step_pure_elim fun hagE => ?_
    have hregE : ∀ r, rbE.readReg64 r = (rbD.writeReg64 .rbp ((rbD.readReg64 .rbp) <<< shift)).readReg64 r := by
      intro r
      have h0 : (0#16 : BitVec 16).getLsbD r.toNat = false := by cases r <;> decide
      change rbE.regs.get r = _
      have h := (hagE.1 r h0).symm
      rw [regs_setRFlags] at h
      have hVal : (if ((rbD.readReg8 .cl).toNat &&& 63) ≥ 64 then 0#64
          else (rbD.readReg64 .rbp <<< ((rbD.readReg8 .cl).toNat &&& 63)) &&& opSizeMask .Q64) =
          rbD.readReg64 .rbp <<< shift := by
        rw [hclVal, ite_eq_right (fun h => absurd h (by omega)), opSizeMask, bv64_and_mask64]
      rw [hVal] at h
      exact h
    have hwfE : AllocMetaRegsWf rb0 rbE :=
      ⟨by rw [hregE .rsp, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.1,
       by rw [hregE .r13, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.2.1,
       by rw [hregE .r14, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.2.2.1,
       by rw [hregE .r15, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.2.2.2.1,
       by rw [hagE.2.2.1.2.2.2.2.2.2.symm]; exact hwfD.1.2.2.2.2.1, hwfD.1.2.2.2.2.2⟩
    have hrbpE : rbE.readReg64 .rbp = BitVec.ofNat 64 nPages := by
      rw [hregE .rbp, readReg64_writeReg64_self, hrbpD]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      dsimp only [nPages]
      rw [show 2 * 2 ^ shift = 2 ^ (shift + 1) by rw [Nat.pow_succ]; omega]
    exact X86.Reaches.mono_pre (by sep_perm)
      (hAfterShl rbE hwfE hrbpE
        (by rw [hregE .rdx, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.2.1)
        (by rw [hregE .rdi, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.2.2.1)
        (by rw [hregE .r9, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.2.2.2))

/-! ## Stage 2: Post-`__mmap` Bookkeeping (`0x15b..0x18f -> 0x297`) -/

private theorem allocMeta_mmap_15b_to_297
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rbOut : X86Regs} {shift nPages : Nat}
    {mmapBase oldAvBrk : BitVec 64} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hnPages_ge2 : 2 ≤ nPages)
    (hmPg : mmapBase.toNat % AsmCore.PAGE_SIZE = 0)
    (hmLim : mmapBase.toNat + 4096 * nPages ≤ X86_USER_VA_LIMIT.toNat)
    (hwfOut : AllocMetaRegsWf rb0 rbOut)
    (hRaxMmap : rbOut.readReg64 .rax = mmapBase)
    (hrbpOut : rbOut.readReg64 .rbp = BitVec.ofNat 64 nPages)
    (hCont : ∀ rbH : X86Regs,
      AllocMetaRegsWf rb0 rbH →
      rbH.readReg64 .rbx = mmapBase + 4096#64 →
      rbH.readReg8 .al = 1#8 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr malloc_alloc_metaAtomId + 0x297#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbH ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT)
           .full (BitVec.ofNat 64 (shift + 1)) ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
           .full (mmapBase + 4096#64) ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
           .full (BitVec.ofNat 64 (nPages - 1)) ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ (pl.atomAddr malloc_alloc_metaAtomId + 0x15b#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbOut ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT)
         .full (BitVec.ofNat 64 shift) ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
         .full oldAvBrk ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
         .full 0#64 ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x15b`: `cmp $-1, %rax` (4B)
  have hc15b := allocMeta_noReloc (off := 0x15b) (len := 4) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc15b (step_cmp_r64_imm (cfg := cfg) (pc := base + 0x15b#64) (imm := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (lhs := .rax) (rb := rbOut)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x15b#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xf8#8, 0xff#8].length =
      base + 0x15f#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x15f`: `je 0x27b` (6B, NOT taken)
  have hmNeNeg1 : mmapBase ≠ 0xffffffffffffffff#64 := fun heq => by
    subst heq
    have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
    have hff : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hzf15f : (computeSub .Q64 (rbOut.readReg64 .rax) 0xffffffffffffffff#64 false rbOut.rflags.df).2.zf = false := by
    rw [computeSub_Q64_zf, hRaxMmap, beq_false_of_ne hmNeNeg1]
  have hdf15f : (computeSub .Q64 (rbOut.readReg64 .rax) 0xffffffffffffffff#64 false rbOut.rflags.df).2.df = false :=
    hwfOut.2.2.2.2.1
  generalize (computeSub .Q64 (rbOut.readReg64 .rax) 0xffffffffffffffff#64 false rbOut.rflags.df).2 = rf15f at hzf15f hdf15f ⊢
  let rb15f := rbOut.setRFlags rf15f
  have hc15f := allocMeta_noReloc (off := 0x15f) (len := 6)
    (bs := [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc15f (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8])
    (cc := .e) (disp := 0x116#64) (rb := rb15f)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc165 : (if evalCond .e rb15f.rflags = true then
        base + 0x15f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8].length + 0x116#64
      else base + 0x15f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8].length) =
      base + 0x165#64 := by
    have hrf : rb15f.rflags.zf = false := hzf15f
    dsimp only [evalCond]; simp only [hrf, Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
  rw [hpc165]
  -- `0x165`: `lea 0x1000(%rax), %rbx` (7B)
  have hc165 := allocMeta_noReloc (off := 0x165) (len := 7)
    (bs := [0x48#8, 0x8d#8, 0x98#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc165 (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0x98#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    (dst := .rbx) (rb := rb15f)
    (ma := { seg := .none, base := some .rax, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x165#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x98#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x16c#64 by rw [BitVec.add_assoc]; rfl]
  let rb165 := rb15f.writeReg64 .rbx (evalAddrRegs (base + 0x165#64) 7 rb15f
    { seg := .none, base := some .rax, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
  -- `0x16c`: `sub $1, %rbp` (4B)
  have hc16c := allocMeta_noReloc (off := 0x16c) (len := 4) (bs := [0x48#8, 0x83#8, 0xed#8, 0x01#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc16c (step_addsub_r64_imm (bs := [0x48#8, 0x83#8, 0xed#8, 0x01#8])
    (op := .sub) (r := .rbp) (imm := 1#64) (rb := rb165) (Or.inr rfl)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x16c#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xed#8, 0x01#8].length =
      base + 0x170#64 by rw [BitVec.add_assoc]; rfl]
  have hSubRbp : (if AluOp.sub = AluOp.add then rb165.readReg64 .rbp + 1#64 else rb165.readReg64 .rbp - 1#64) =
      BitVec.ofNat 64 (nPages - 1) := by
    simp only [reduceCtorEq, ↓reduceIte]
    dsimp only [rb165, rb15f]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags, hrbpOut]
    rw [show BitVec.ofNat 64 nPages = BitVec.ofNat 64 (nPages - 1) + 1#64 by
      have : nPages = (nPages - 1) + 1 := by omega
      rw [this, BitVec.ofNat_add]; rfl, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (1#64 : BitVec 64) + -1#64 = 0#64 from rfl, BitVec.add_zero]
  rw [hSubRbp]
  have hdf170 : (match AluOp.sub with
      | .add => computeAdd .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df
      | _ => computeSub .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df).2.df = false :=
    hdf15f
  generalize (match AluOp.sub with
      | .add => computeAdd .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df
      | _ => computeSub .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df).2 = rf170 at hdf170 ⊢
  let rb170 := (rb165.writeReg64 .rbp (BitVec.ofNat 64 (nPages - 1))).setRFlags rf170
  -- `0x170`: `addq $1, META_ALLOC_SHIFT(%rip)` (8B, reloc `0x173`, addend `0x2b`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x170) (relocOff := 0x173) (len := 8) (addend := 0x2b)
    (pfx := [0x48#8, 0x83#8, 0x05#8]) (sfx := [0x01#8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨s0, s1, s2, s3, hc170, ha170⟩
  have hdec170 : X86.decode [0x48#8, 0x83#8, 0x05#8, s0, s1, s2, s3, 0x01#8] =
      some (.alu .add .Q64 (.mem (ripRelAddr s0 s1 s2 s3)) (.imm 1#64), 8) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs170 := step_addsub_mem64_imm (cfg := cfg) (pc := base + 0x170#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) (imm := 1#64) (op := .add)
    (bs := [0x48#8, 0x83#8, 0x05#8, s0, s1, s2, s3, 0x01#8]) (rb := rb170)
    (oldVal := BitVec.ofNat 64 shift) (Or.inl rfl) rfl (by simp) (by simp) hdec170
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x170#64 + 8#64 = base + BitVec.ofNat 64 (0x170 + 8) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha170]; rfl)
  refine step_bind (by simpa using hc170) hs170 (by sep_perm) ?_
  rw [show base + 0x170#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x05#8, s0, s1, s2, s3, 0x01#8] : List (BitVec 8)).length =
      base + 0x178#64 by rw [BitVec.add_assoc]; rfl]
  have hAddSh : (if AluOp.add = AluOp.add then BitVec.ofNat 64 shift + 1#64
      else BitVec.ofNat 64 shift - 1#64) = BitVec.ofNat 64 (shift + 1) := by
    simp only [↓reduceIte, BitVec.ofNat_add]
  rw [hAddSh]
  have hdf178 : (match AluOp.add with
      | .add => computeAdd .Q64 (BitVec.ofNat 64 shift) 1#64 false rb170.rflags.df
      | _ => computeSub .Q64 (BitVec.ofNat 64 shift) 1#64 false rb170.rflags.df).2.df = false :=
    hdf170
  generalize (match AluOp.add with
      | .add => computeAdd .Q64 (BitVec.ofNat 64 shift) 1#64 false rb170.rflags.df
      | _ => computeSub .Q64 (BitVec.ofNat 64 shift) 1#64 false rb170.rflags.df).2 = rf178 at hdf178 ⊢
  let rb178 := rb170.setRFlags rf178
  -- `0x178`: `test $0xfff, %ebx` (6B)
  have hc178 := allocMeta_noReloc (off := 0x178) (len := 6)
    (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc178 (step_test_r32_imm (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    (r := .rbx) (imm := 0xfff#64) (rb := rb178)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x178#64 + BitVec.ofNat 64 [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length =
      base + 0x17e#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbG => reaches_step_pure_elim fun hagG => ?_
  obtain ⟨hregsG, _, _, hdfG, hzfG, _, _, _⟩ := agreeExcept_af_preserves hagG
  let p := mmapBase + 4096#64
  have hrbx178_eq : rb178.readReg64 .rbx = p := by
    dsimp only [rb178, rb170, rb165, rb15f]
    rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [readReg64_setRFlags, hRaxMmap]
  have hrbxG : rbG.readReg64 .rbx = p := by
    change rbG.regs.get .rbx = p; rw [hregsG, regs_setRFlags]; exact hrbx178_eq
  have hrbpG : rbG.readReg64 .rbp = BitVec.ofNat 64 (nPages - 1) := by
    change rbG.regs.get .rbp = _; rw [hregsG, regs_setRFlags]
    change rb178.readReg64 .rbp = _
    dsimp only [rb178, rb170]
    rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_self]
  have hp_toNat : p.toNat = mmapBase.toNat + 4096 := by
    have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    dsimp only [p]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp_pg : p.toNat % 4096 = 0 := by
    unfold AsmCore.PAGE_SIZE at hmPg; omega
  have hpLow0 : (p.truncate 32 &&& (0xfff#64 : BitVec 64).truncate 32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (p.truncate 32).toNat % 4096 = 0 := by
      rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]; exact hp_pg
    have h2 : (p.truncate 32 &&& 4095#32).toNat = (p.truncate 32).toNat % 4096 := by
      simp [Nat.and_two_pow_sub_one_eq_mod _ 12]
    have h3 : (0xfff#64 : BitVec 64).truncate 32 = 4095#32 := rfl
    rw [h3, h2, h1]; rfl
  have hzfG_true : rbG.rflags.zf = true := by
    rw [hzfG]
    change (computeLogicFlags .D32 ((rb178.readReg32 .rbx &&& (0xfff#64 : BitVec 64).truncate 32).zeroExtend 64) rb178.rflags.df).1.zf = true
    rw [computeLogicFlags_D32_zf]
    have hrbx178 : rb178.readReg32 .rbx = p.truncate 32 := by
      change (rb178.readReg64 .rbx).truncate 32 = p.truncate 32; rw [hrbx178_eq]
    rw [hrbx178, hpLow0]; decide
  -- `0x17e`: `mov %rbx, AVAIL_META_AREA_BRK(%rip)` (7B, reloc `0x181`, addend `0x44`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x17e) (relocOff := 0x181) (len := 7) (addend := 0x44)
    (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨u0, u1, u2, u3, hc17e, ha17e⟩
  have hdec17e : X86.decode [0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3] =
      some (.mov .Q64 (.mem (ripRelAddr u0 u1 u2 u3)) (.reg .rbx), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs17e := step_mov_store64_full (cfg := cfg) (pc := base + 0x17e#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
    (bs := [0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3]) (rb := rbG)
    (oldVal := oldAvBrk) (newVal := p) rfl (by simp) (by simp) hdec17e
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x17e#64 + 7#64 = base + BitVec.ofNat 64 (0x17e + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha17e]; rfl)
    hrbxG (Or.inl ⟨.rbx, rfl⟩)
  refine step_bind (by simpa using hc17e) hs17e (by sep_perm) ?_
  rw [show base + 0x17e#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3] : List (BitVec 8)).length =
      base + 0x185#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x185`: `mov %rbp, AVAIL_META_AREAS(%rip)` (7B, reloc `0x188`, addend `0x24`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x185) (relocOff := 0x188) (len := 7) (addend := 0x24)
    (pfx := [0x48#8, 0x89#8, 0x2d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨v0, v1, v2, v3, hc185, ha185⟩
  have hdec185 : X86.decode [0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3] =
      some (.mov .Q64 (.mem (ripRelAddr v0 v1 v2 v3)) (.reg .rbp), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs185 := step_mov_store64_full (cfg := cfg) (pc := base + 0x185#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
    (bs := [0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3]) (rb := rbG)
    (oldVal := 0#64) (newVal := BitVec.ofNat 64 (nPages - 1)) rfl (by simp) (by simp) hdec185
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x185#64 + 7#64 = base + BitVec.ofNat 64 (0x185 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha185]; rfl)
    hrbpG (Or.inl ⟨.rbp, rfl⟩)
  refine step_bind (by simpa using hc185) hs185 (by sep_perm) ?_
  rw [show base + 0x185#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3] : List (BitVec 8)).length =
      base + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x18c`: `sete %al` (3B)
  have hc18c := allocMeta_noReloc (off := 0x18c) (len := 3) (bs := [0x0f#8, 0x94#8, 0xc0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc18c (step_sete_al (rb := rbG) rfl) (by sep_perm) ?_
  rw [show base + 0x18c#64 + 3#64 = base + 0x18f#64 by rw [BitVec.add_assoc]; rfl]
  let rbH := rbG.writeReg8 .al (if rbG.rflags.zf = true then 1#8 else 0#8)
  -- `0x18f`: `jmp 0x297` (5B)
  have hc18f := allocMeta_noReloc (off := 0x18f) (len := 5) (bs := [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc18f (step_jmp_rel (bs := [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8])
    (disp := 0x103#64) (rb := rbH) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  rw [show base + 0x18f#64 + BitVec.ofNat 64 [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8].length + 0x103#64 =
      base + 0x297#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  have halH : rbH.readReg8 .al = 1#8 := by
    dsimp only [rbH]; rw [hzfG_true]; simp only [↓reduceIte]
    exact readReg8_al_writeReg8_al rbG 1#8
  have hwfH : AllocMetaRegsWf rb0 rbH := by
    have hreg : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rbp → rbH.readReg64 r = rbOut.readReg64 r := by
      intro r h1 h2 h3
      dsimp only [rbH]; rw [readReg64_writeReg8_al_of_ne _ _ h1.symm]
      change rbG.regs.get r = _; rw [hregsG, regs_setRFlags]
      change rb178.readReg64 r = _
      dsimp only [rb178, rb170, rb165, rb15f]
      rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3.symm,
          readReg64_writeReg64_of_ne _ h2.symm, readReg64_setRFlags]
    refine ⟨?_, ?_, ?_, ?_, ?_, hwfOut.2.2.2.2.2⟩
    · rw [hreg .rsp (by decide) (by decide) (by decide)]; exact hwfOut.1
    · rw [hreg .r13 (by decide) (by decide) (by decide)]; exact hwfOut.2.1
    · rw [hreg .r14 (by decide) (by decide) (by decide)]; exact hwfOut.2.2.1
    · rw [hreg .r15 (by decide) (by decide) (by decide)]; exact hwfOut.2.2.2.1
    · dsimp only [rbH]; change rbG.rflags.df = false; rw [hdfG]; exact hdf178
  have hrbxH : rbH.readReg64 .rbx = p := by
    dsimp only [rbH]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]; exact hrbxG
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbH hwfH hrbxH halH)

/-! ## 6. Anonymous `PROT_NONE` `mmap` Fallback (`0x12e..0x18f -> 0x297`) -/

/-- Anonymous `PROT_NONE` `mmap` fallback (`0x12e..0x18f -> allocMeta_mprotect_297`) when
    `avail_meta_areas = 0` and `ctx.brk = -1` (allocates `2 << meta_alloc_shift` pages, reserves
    1 guard page, bumps `meta_alloc_shift`, and unseals page 1 via `mprotect`). -/
public theorem allocMeta_mmap_12e_cont (hMprotect297 : AllocMetaMprotect297Type)
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : st.availMetaAreas = 0 → 4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys4 : 4096 ≤ physAvail) (hSlots2 : 2 ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0) (hav0 : st.availMetaAreas = 0)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x12e#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  have hmprot_lt : Pure.mprotectMetaCount st.metaAreas < 33554382 := by
    have hle := Pure.mprotectMetaCount_le_length st.metaAreas
    unfold X86_MAX_HEAP_PHYS_INIT at hCap0; omega
  have hsh23 : st.metaAllocShift ≤ 23 := Pure.metaAllocShift_le_23_of_avail0 hInv hav0 hmprot_lt
  let nPages : Nat := 2 ^ (st.metaAllocShift + 1)
  have hnPages_ge2 : 2 ≤ nPages := by
    have : 2 ^ 1 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  have hnPages_le : nPages ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  have hBytes_le : 4096 * nPages ≤ 2 ^ 36 := by
    have hpow : (2 : Nat) ^ 24 = 16777216 := by decide
    have hpow36 : (2 : Nat) ^ 36 = 68719476736 := by decide
    omega
  have hBytes_vma : AsmCore.pageAlignUp (4096 * nPages) ≤ vg.maxVmaBytes := by
    have hpa : AsmCore.pageAlignUp (4096 * nPages) = 4096 * nPages := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    rw [hpa]; exact hMetaVma hav0
  -- Stage 1: `0x12e..0x156` under opaque frame `F1`
  let F1 : X86.SepProp :=
    ctxCallee ∗
    AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
      (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail
  refine X86.Reaches.mono_pre (by dsimp only [F1]; sep_perm)
    (allocMeta_mmap_12e_to_156 (shift := st.metaAllocShift) (F := F1) hPl hLh hreal hsh23 hwf
      fun rbF hwfF hrbpF hrsiF hrdxF hrcxF hr9F => ?_)
  -- `0x156`: `call __mmap` (5B, reloc `0x157`)
  rcases allocMeta_reloc_call hreal (off := 0x156) (relocOff := 0x157) (symName := "__mmap")
    hLh.ndef_mmap (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨m0, m1, m2, m3, hc156, htgt156⟩
  rw [hPl.sym_mmap_alias] at htgt156
  have hspAlignCall : rspAlignedEntry (rbF.readReg64 .rsp - 8#64) := by
    unfold rspAlignedEntry at hspAlign0 ⊢
    rw [hwfF.1]
    have h48 : rb0.readReg64 .rsp - 40#64 - 8#64 = rb0.readReg64 .rsp - 48#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    rw [h48, BitVec.toNat_sub, show (48#64 : BitVec 64).toNat = 48 from rfl]
    omega
  have hPoolSplit : SlabPool x86VmResources vg physAvail slotsAvail ⊢
      (X86.vaSlotsAt vg 2 ∗ X86.physMemOwn 4096 ∗
       SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)) := by
    unfold SlabPool VaSlots x86VmResources; dsimp only
    refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_intro _ pe)))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_intro _ se)))
    have hpEq : physAvail + pe = 4096 + (physAvail - 4096 + pe) := by omega
    have hsEq : slotsAvail + se = 2 + (slotsAvail - 2 + se) := by omega
    rw [hpEq, hsEq, X86.physMemOwn_add, X86.vaSlotsAt_add]
    sep_perm
  have hMmapPre :
      (mmapAnonProtNoneFnSpecAt vg (4096 * nPages)).spec.pre
        (readCallConvArgs sysv6Cc (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64))) =
      (⌜(BitVec.ofNat 64 (4096 * nPages)).toNat = 4096 * nPages ∧ 0 < 4096 * nPages ∧
         AsmCore.pageAlignUp (4096 * nPages) ≤ vg.maxVmaBytes ∧
         (0#64 : BitVec 64).truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∧
         ((0x22#64 : BitVec 64).truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON.truncate 32 ∨
          (0x22#64 : BitVec 64).truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK.truncate 32) ∧
         0#64 = 0#64⌝ ∗ X86.vaSlotsAt vg 2) := by
    have hArgsEq : readCallConvArgs sysv6Cc (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)) =
        [.int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rdi),
         .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rsi),
         .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rdx),
         .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rcx),
         .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .r8),
         .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .r9)] :=
      readCallConvArgs_sysv6 _
    rw [hArgsEq]
    dsimp only [mmapAnonProtNoneFnSpecAt]
    have h1 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rsi = BitVec.ofNat 64 (4096 * nPages) := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrsiF
    have h2 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rdx = 0#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrdxF
    have h3 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rcx = 0x22#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrcxF
    have h4 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .r9 = 0#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hr9F
    rw [h1, h2, h3, h4]
  let Fmmap : X86.SepProp :=
    X86.codeAt base slice ∗
    X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    X86.physMemOwn 4096 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)
  refine X86.Reaches.mono_pre
    (by
      dsimp only [F1]; unfold AllocMetaSavedFrame
      have hdupCode : X86.codeAt base slice ⊢ (X86.codeAt base slice ∗ X86.codeAt (base + 0x156#64) [0xe8#8, m0, m1, m2, m3]) :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hc156)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hPoolSplit) ?_
      have hsb : X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) =
          X86.stackBytes (rbF.readReg64 .rsp) (cap - 40) := by rw [hwfF.1]
      rw [hsb, hMmapPre]
      have h36lt64 : (2 : Nat) ^ 36 < 2 ^ 64 := by decide
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left
            ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega),
             by omega, hBytes_vma, by decide, Or.inl (by decide), rfl⟩ X86.Entails.rfl))))))
      dsimp only [Fmmap]; sep_perm)
    (step_call_sysv6 (cfg := cfg) (pc := base + 0x156#64) (target := pl.symAddr "mmap")
      (b0 := m0) (b1 := m1) (b2 := m2) (b3 := m3) (ctx := ctxCallee) (F := Fmmap)
      (rb := rbF) (cap := cap - 40) (spec := mmapAnonProtNoneFnSpecAt vg (4096 * nPages))
      rfl rfl rfl rfl htgt156 (by omega) (by omega) hspAlignCall hwfF.2.2.2.2.1
      (by dsimp only [mmapAnonProtNoneFnSpecAt]; omega) (hSpecs.hMmapProtNone (4096 * nPages))
      fun rbOut hPres => ?_)
  rw [show base + 0x156#64 + 5#64 = base + 0x15b#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [mmapAnonProtNoneFnSpecAt]
  have hPa : AsmCore.pageAlignUp (4096 * nPages) = 4096 * nPages := by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  rw [hPa]
  refine reaches_call_exists_elim fun mmapBase => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 mmapBase] ∧
          AsmCore.MMAP_MIN_ADDR ≤ mmapBase.toNat ∧
          mmapBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
          mmapBase.toNat + 4096 * nPages ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRetMmap, hmMin, hmPg, hmLim⟩ => ?_
  have hRaxMmap : rbOut.readReg64 .rax = mmapBase := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, List.map, x86LocEnv,
      List.cons.injEq, Val.int.injEq, and_true, true_and] at hRetMmap
    exact eq_of_heq hRetMmap
  obtain ⟨hwfOut, _, hrbpOut, _⟩ := allocMetaRegsWf_after_sysv6 hwfF hPres
  rw [hrbpF] at hrbpOut
  -- Stage 2: `0x15b..0x18f -> 0x297` under opaque frame `F2`
  let F2 : X86.SepProp :=
    ctxCallee ∗
    X86.stackBytes (rbF.readReg64 .rsp) (cap - 40) ∗
    X86.protNoneRange mmapBase (4096 * nPages) ∗
    X86.anonRange mmapBase (4096 * nPages) ∗
    X86.mappedPageRange (mmapBase.toNat / AsmCore.PAGE_SIZE) (4096 * nPages / AsmCore.PAGE_SIZE) ∗
    X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    X86.physMemOwn 4096 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)
  refine X86.Reaches.mono_pre (by dsimp only [Fmmap, F2]; sep_perm)
    (allocMeta_mmap_15b_to_297 (shift := st.metaAllocShift) (nPages := nPages)
      (oldAvBrk := st.availMetaAreaBrk) (F := F2) hPl hLh hreal hnPages_ge2 hmPg hmLim hwfOut hRaxMmap hrbpOut
      fun rbH hwfH hrbxH halH => ?_)
  let p := mmapBase + 4096#64
  let newAv := nPages - 2
  have hp_toNat : p.toNat = mmapBase.toNat + 4096 := by
    have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    dsimp only [p]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp_pg : p.toNat % 4096 = 0 := by unfold AsmCore.PAGE_SIZE at hmPg; omega
  have hAvEq : nPages - 1 = newAv + 1 := by omega
  have hProtSplit : X86.protNoneRange mmapBase (4096 * nPages) =
      (X86.protNoneRange mmapBase 4096 ∗ X86.protNoneRange p 4096 ∗
       if 0 < newAv then X86.protNoneRange (p + 4096#64) (4096 * newAv) else X86.emp) := by
    have hlen1 : 4096 + (4096 + 4096 * newAv) ≤ 2 ^ 64 := by
      have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      omega
    have hlen2 : 4096 + 4096 * newAv ≤ 2 ^ 64 := by omega
    rw [show 4096 * nPages = 4096 + (4096 + 4096 * newAv) by omega,
        X86.protNoneRange_add hlen1, X86.protNoneRange_add hlen2]
    by_cases h0 : 0 < newAv
    · simp [h0, p]
    · have : newAv = 0 := by omega
      simp [this, p]
  have hShLbNew : 0 < st.metaAllocShift + 1 →
      2 ^ ((st.metaAllocShift + 1) + 1) - 2 - 2 * (st.metaAllocShift + 1) ≤
        Pure.mprotectMetaCount st.metaAreas + 1 + newAv := by
    intro _
    have hPow : 2 ^ ((st.metaAllocShift + 1) + 1) = 2 ^ (st.metaAllocShift + 1) + nPages := by
      rw [Nat.pow_succ]; dsimp only [nPages]; omega
    by_cases h0 : st.metaAllocShift = 0
    · dsimp only [newAv, nPages]; rw [h0]; omega
    · have hOld := hInv.shift_area_lb (by omega)
      rw [hav0, Nat.add_zero] at hOld
      have hGe2 : 2 * st.metaAllocShift + 2 ≤ nPages := by
        dsimp only [nPages]
        clear hOld hPow hCap0 hBrkLim0 hProtSplit hMmapPre hPoolSplit hBytes_vma hBytes_le
        induction st.metaAllocShift with
        | zero => decide
        | succ k ih =>
          have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          omega
      omega
  have hInvF := inv_allocMeta_facts hInv
  refine X86.Reaches.mono_pre ?_
    (hMprotect297 (physRem := physAvail - 4096) (slotsRem := slotsAvail - 2)
      (newAvailAreas := newAv) (newShift := st.metaAllocShift + 1)
      (newCtxBrk := -1#64) (newBrkCur := st.brkCur) (oldAvailBrk := p)
      hPl hLh hSpecs hreal hcap128 hcap264 hspAlign0 hPhys4
      rfl (Nat.le_refl _) (by omega) hInv hVa hCap0 hBrkLim0 hinit hring havc0 hp_pg
      (by dsimp only [Pure.PURE_MMAP_MIN_ADDR]; dsimp only [AsmCore.MMAP_MIN_ADDR] at hmMin; omega)
      (by omega) (by omega) hInvF.2.2.2.2.1
      (by have := hInvF.2.2.2.2.2.1; omega) hVa.2.2
      (by decide) (fun hne => absurd rfl hne) hShLbNew hwfH hrbxH halH)
  dsimp only [F2]; unfold AllocMetaSavedFrame
  rw [hwfF.1, hAvEq, hProtSplit]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.protNoneRange mmapBase 4096 ∗ X86.anonRange mmapBase (4096 * nPages) ∗
          X86.mappedPageRange (mmapBase.toNat / AsmCore.PAGE_SIZE) (4096 * nPages / AsmCore.PAGE_SIZE)) ∗ _))
    (X86.sepConj_elim_right _ _)

end VerifiedLibraries.MallocngX86.AllocMetaSlow
