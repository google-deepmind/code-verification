/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSpecs

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSteps
import VerifiedLibraries.MallocngX86.Proofs.AllocMetaEpilogue

/-!
# Slow-Path `meta_area` Linking & `mprotect` Unsealing (`AllocMetaLink`)

Proves `allocMeta_link_29f`, `allocMeta_mprotect_297`, and `allocMeta_cached_287` in parallel
with `AllocMetaMmap` and `AllocMetaBrk`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocMetaSlow

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSteps hiding step_bind
open scoped X86.SepNotation

/-! ## Opaque-Framed Stepping Stages -/

/-- `0x29f..0x2bf`: bump `avail_meta_areas` & `avail_meta_area_brk`, load & test `meta_area_tail`. -/
private theorem allocMeta_link_29f_to_2bf
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {newAvailAreas : Nat} {p oldAvailBrk tail : BitVec 64}
    {rb0 rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwf : AllocMetaRegsWf rb0 rb) (hrbx : rb.readReg64 .rbx = p)
    (hCont : ∀ rb4 : X86Regs,
      AllocMetaRegsWf rb0 rb4 →
      rb4.readReg64 .rbx = p →
      rb4.readReg64 .rax = tail →
      rb4.rflags.zf = (tail == 0#64) →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x2bf#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb4 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
           .full (BitVec.ofNat 64 newAvailAreas) ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
           .full (p + 4096#64) ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
           .full tail ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x29f#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
         .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
         .full oldAvailBrk ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
         .full tail ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x29f`: `lea 0x1000(%rbx), %rax` (7B)
  have hc29f := allocMeta_noReloc (off := 0x29f) (len := 7)
    (bs := [0x48#8, 0x8d#8, 0x83#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc29f (step_lea_r64 (cfg := cfg) (pc := base + 0x29f#64)
    (bs := [0x48#8, 0x8d#8, 0x83#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]) (dst := .rax)
    (ma := { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
    (rb := rb) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x29f#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x83#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x2a6#64 by rw [BitVec.add_assoc]; rfl]
  let rb1 := rb.writeReg64 .rax (evalAddrRegs (base + 0x29f#64) 7 rb
    { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
  have hrax1 : rb1.readReg64 .rax = p + 4096#64 := by
    dsimp only [rb1]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, hrbx, BitVec.add_zero]
  -- `0x2a6`: `subq $1, AVAIL_META_AREAS(%rip)` (8B, reloc `0x2a9`, addend `0x23`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2a6) (relocOff := 0x2a9) (len := 8) (addend := 0x23)
    (pfx := [0x48#8, 0x83#8, 0x2d#8]) (sfx := [0x01#8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨b0, b1, b2, b3, hc2a6, ha2a6⟩
  have hdec2a6 : X86.decode [0x48#8, 0x83#8, 0x2d#8, b0, b1, b2, b3, 0x01#8] =
      some (.alu .sub .Q64 (.mem (ripRelAddr b0 b1 b2 b3)) (.imm 1#64), 8) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2a6 := step_addsub_mem64_imm (cfg := cfg) (pc := base + 0x2a6#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
    (imm := 1#64) (op := .sub) (bs := [0x48#8, 0x83#8, 0x2d#8, b0, b1, b2, b3, 0x01#8])
    (rb := rb1) (oldVal := BitVec.ofNat 64 (newAvailAreas + 1)) (Or.inr rfl) rfl (by simp) (by simp) hdec2a6
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2a6#64 + 8#64 = base + BitVec.ofNat 64 (0x2a6 + 8) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha2a6]; rfl)
  refine step_bind (by simpa using hc2a6) hs2a6 (by sep_perm) ?_
  rw [show base + 0x2a6#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x2d#8, b0, b1, b2, b3, 0x01#8] : List (BitVec 8)).length =
      base + 0x2ae#64 by rw [BitVec.add_assoc]; rfl]
  have hSubAv : (if AluOp.sub = AluOp.add then BitVec.ofNat 64 (newAvailAreas + 1) + 1#64
      else BitVec.ofNat 64 (newAvailAreas + 1) - 1#64) = BitVec.ofNat 64 newAvailAreas := by
    simp only [reduceCtorEq, ↓reduceIte]
    rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show BitVec.ofNat 64 1 + -1#64 = 0#64 from rfl, BitVec.add_zero]
  rw [hSubAv]
  have hdf2a6 : (match AluOp.sub with
      | .add => computeAdd .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df
      | _ => computeSub .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df).2.df = false :=
    hwf.2.2.2.2.1
  generalize (match AluOp.sub with
      | .add => computeAdd .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df
      | _ => computeSub .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df).2 = rf2a6 at hdf2a6 ⊢
  -- `0x2ae`: `mov %rax, AVAIL_META_AREA_BRK(%rip)` (7B, reloc `0x2b1`, addend `0x44`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2ae) (relocOff := 0x2b1) (len := 7) (addend := 0x44)
    (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨c0, c1, c2, c3, hc2ae, ha2ae⟩
  have hdec2ae : X86.decode [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] =
      some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.reg .rax), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  let rb2 := rb1.setRFlags rf2a6
  have hrax2 : rb2.readReg64 .rax = p + 4096#64 := by
    dsimp only [rb2]; rw [readReg64_setRFlags]; exact hrax1
  have hs2ae := step_mov_store64_full (cfg := cfg) (pc := base + 0x2ae#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
    (bs := [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3]) (rb := rb2)
    (oldVal := oldAvailBrk) (newVal := p + 4096#64) rfl (by simp) (by simp) hdec2ae
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2ae#64 + 7#64 = base + BitVec.ofNat 64 (0x2ae + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2ae]; rfl)
    hrax2 (Or.inl ⟨.rax, rfl⟩)
  refine step_bind (by simpa using hc2ae) hs2ae (by sep_perm) ?_
  rw [show base + 0x2ae#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length =
      base + 0x2b5#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x2b5`: `mov META_AREA_TAIL(%rip), %rax` (7B, reloc `0x2b8`, addend `0x3c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2b5) (relocOff := 0x2b8) (len := 7) (addend := 0x3c)
    (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨d0, d1, d2, d3, hc2b5, ha2b5⟩
  have hdec2b5 : X86.decode [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr d0 d1 d2 d3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2b5 := step_mov_load64 (cfg := cfg) (pc := base + 0x2b5#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
    (bs := [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3]) (dst := .rax) (rb := rb2) (q := .full) (v := tail)
    rfl (by simp) (by simp) hdec2b5
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2b5#64 + 7#64 = base + BitVec.ofNat 64 (0x2b5 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2b5]; rfl)
  refine step_bind (by simpa using hc2b5) hs2b5 (by sep_perm) ?_
  rw [show base + 0x2b5#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] : List (BitVec 8)).length =
      base + 0x2bc#64 by rw [BitVec.add_assoc]; rfl]
  let rb3 := rb2.writeReg64 .rax tail
  -- `0x2bc`: `test %rax, %rax` (3B)
  have hc2bc := allocMeta_noReloc (off := 0x2bc) (len := 3) (bs := [0x48#8, 0x85#8, 0xc0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc2bc (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb3)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x2bc#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length =
      base + 0x2bf#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rb4 => reaches_step_pure_elim fun hag4 => ?_
  obtain ⟨hregs4, _, _, hdf4, hzf4, _, _, _⟩ := agreeExcept_af_preserves hag4
  have hzf4_eq : rb4.rflags.zf = (tail == 0#64) := by
    rw [hzf4]
    change (computeLogicFlags .Q64 (rb3.readReg64 .rax) rb3.rflags.df).1.zf = (tail == 0#64)
    rw [computeLogicFlags_Q64_zf]; dsimp only [rb3]; rw [readReg64_writeReg64_self]
  have hreg4 : ∀ r, r ≠ .rax → rb4.readReg64 r = rb.readReg64 r := by
    intro r hne
    change rb4.regs.get r = _; rw [hregs4]
    change rb3.readReg64 r = _; dsimp only [rb3, rb2, rb1]
    rw [readReg64_writeReg64_of_ne _ hne.symm, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.symm]
  have hrbx4 : rb4.readReg64 .rbx = p := by rw [hreg4 .rbx (by decide)]; exact hrbx
  have hrax4 : rb4.readReg64 .rax = tail := by
    change rb4.regs.get .rax = _; rw [hregs4]
    change rb3.readReg64 .rax = _; dsimp only [rb3]; exact readReg64_writeReg64_self rb2 .rax _
  have hwf4 : AllocMetaRegsWf rb0 rb4 :=
    ⟨by rw [hreg4 .rsp (by decide)]; exact hwf.1,
     by rw [hreg4 .r13 (by decide)]; exact hwf.2.1,
     by rw [hreg4 .r14 (by decide)]; exact hwf.2.2.1,
     by rw [hreg4 .r15 (by decide)]; exact hwf.2.2.2.1,
     by rw [hdf4]; exact hdf2a6, hwf.2.2.2.2.2⟩
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rb4 hwf4 hrbx4 hrax4 hzf4_eq)

/-- `0x2c9..0x2f8 -> 0x257`: write `meta_area_tail := p`, `p->check := secret`, `p->nslots := 101`,
    set `r12 := p + 24`, `eax := 100`, and jump to `0x257`. -/
private theorem allocMeta_link_2c9_to_257
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {p secret oldTail : BitVec 64}
    {rb0 rbJ : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwfJ : AllocMetaRegsWf rb0 rbJ) (hrbxJ : rbJ.readReg64 .rbx = p)
    (hCont : ∀ rbJ5 : X86Regs,
      AllocMetaRegsWf rb0 rbJ5 →
      rbJ5.readReg64 .r12 = p + 24#64 →
      rbJ5.readReg64 .rax = 100#64 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x257#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbJ5 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full secret ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full p ∗
         X86.ptsToU64 p .full secret ∗
         X86.ptsToU32 (p + 16#64) .full ((0x65#64 : BitVec 64).truncate 32) ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x2c9#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbJ ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full secret ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full oldTail ∗
       X86.ptsToUninit p 8 ∗
       X86.ptsToUninit (p + 16#64) 4 ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x2c9`: `mov SECRET(%rip), %rax` (7B, reloc `0x2cc`, addend `-4`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2c9) (relocOff := 0x2cc) (len := 7) (addend := -4)
    (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨e0, e1, e2, e3, hc2c9, ha2c9⟩
  have hdec2c9 : X86.decode [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr e0 e1 e2 e3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2c9 := step_mov_load64 (cfg := cfg) (pc := base + 0x2c9#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET)
    (bs := [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3]) (dst := .rax) (rb := rbJ) (q := .full) (v := secret)
    rfl (by simp) (by simp) hdec2c9
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2c9#64 + 7#64 = base + BitVec.ofNat 64 (0x2c9 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2c9]; rfl)
  refine step_bind (by simpa using hc2c9) hs2c9 (by sep_perm) ?_
  rw [show base + 0x2c9#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3] : List (BitVec 8)).length =
      base + 0x2d0#64 by rw [BitVec.add_assoc]; rfl]
  let rbJ1 := rbJ.writeReg64 .rax secret
  -- `0x2d0`: `mov %rbx, META_AREA_TAIL(%rip)` (7B, reloc `0x2d3`, addend `0x3c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2d0) (relocOff := 0x2d3) (len := 7) (addend := 0x3c)
    (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨f0, f1, f2, f3, hc2d0, ha2d0⟩
  have hdec2d0 : X86.decode [0x48#8, 0x89#8, 0x1d#8, f0, f1, f2, f3] =
      some (.mov .Q64 (.mem (ripRelAddr f0 f1 f2 f3)) (.reg .rbx), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2d0 := step_mov_store64_full (cfg := cfg) (pc := base + 0x2d0#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
    (bs := [0x48#8, 0x89#8, 0x1d#8, f0, f1, f2, f3]) (rb := rbJ1)
    (oldVal := oldTail) (newVal := p) rfl (by simp) (by simp) hdec2d0
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2d0#64 + 7#64 = base + BitVec.ofNat 64 (0x2d0 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2d0]; rfl)
    (by dsimp only [rbJ1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrbxJ) (Or.inl ⟨.rbx, rfl⟩)
  refine step_bind (by simpa using hc2d0) hs2d0 (by sep_perm) ?_
  rw [show base + 0x2d0#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, f0, f1, f2, f3] : List (BitVec 8)).length =
      base + 0x2d7#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x2d7`: `mov %rax, (%rbx)` (3B)
  have hc2d7 := allocMeta_noReloc (off := 0x2d7) (len := 3) (bs := [0x48#8, 0x89#8, 0x03#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs2d7 := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x2d7#64) (addr := p)
    (ma := { seg := .none, base := some .rbx, index := none, disp := 0#64, ripRel := false, addr32 := false })
    (src := .reg .rax)
    (bs := [0x48#8, 0x89#8, 0x03#8]) (rb := rbJ1) (newVal := secret) rfl (by decide) (by decide) (by decide)
    (by
      dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      dsimp only [rbJ1]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxJ])
    (readReg64_writeReg64_self rbJ .rax secret) (Or.inl ⟨.rax, rfl⟩)
  refine step_bind hc2d7 hs2d7 (by sep_perm) ?_
  rw [show base + 0x2d7#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x03#8].length =
      base + 0x2da#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x2da`: `mov META_AREA_TAIL(%rip), %rax` (7B, reloc `0x2dd`, addend `0x3c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2da) (relocOff := 0x2dd) (len := 7) (addend := 0x3c)
    (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨g0, g1, g2, g3, hc2da, ha2da⟩
  have hdec2da : X86.decode [0x48#8, 0x8b#8, 0x05#8, g0, g1, g2, g3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr g0 g1 g2 g3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2da := step_mov_load64 (cfg := cfg) (pc := base + 0x2da#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
    (bs := [0x48#8, 0x8b#8, 0x05#8, g0, g1, g2, g3]) (dst := .rax) (rb := rbJ1) (q := .full) (v := p)
    rfl (by simp) (by simp) hdec2da
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2da#64 + 7#64 = base + BitVec.ofNat 64 (0x2da + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2da]; rfl)
  refine step_bind (by simpa using hc2da) hs2da (by sep_perm) ?_
  rw [show base + 0x2da#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, g0, g1, g2, g3] : List (BitVec 8)).length =
      base + 0x2e1#64 by rw [BitVec.add_assoc]; rfl]
  let rbJ2 := rbJ1.writeReg64 .rax p
  -- `0x2e1`: `movl $0x65, 0x10(%rax)` (7B)
  have hc2e1 := allocMeta_noReloc (off := 0x2e1) (len := 7)
    (bs := [0xc7#8, 0x40#8, 0x10#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs2e1 := step_mov_store32_imm_uninit (cfg := cfg) (pc := base + 0x2e1#64) (addr := p + 16#64)
    (ma := { seg := .none, base := some .rax, index := none, disp := 0x10#64, ripRel := false, addr32 := false })
    (imm := 0x65#64) (bs := [0xc7#8, 0x40#8, 0x10#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbJ2)
    rfl (by decide) (by decide) (by decide)
    (by
      dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      dsimp only [rbJ2]; rw [readReg64_writeReg64_self])
  refine step_bind hc2e1 hs2e1 (by sep_perm) ?_
  rw [show base + 0x2e1#64 + BitVec.ofNat 64 [0xc7#8, 0x40#8, 0x10#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x2e8#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x2e8`: `mov META_AREA_TAIL(%rip), %rax` (7B, reloc `0x2eb`, addend `0x3c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2e8) (relocOff := 0x2eb) (len := 7) (addend := 0x3c)
    (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨h0, h1, h2, h3, hc2e8, ha2e8⟩
  have hdec2e8 : X86.decode [0x48#8, 0x8b#8, 0x05#8, h0, h1, h2, h3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr h0 h1 h2 h3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2e8 := step_mov_load64 (cfg := cfg) (pc := base + 0x2e8#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
    (bs := [0x48#8, 0x8b#8, 0x05#8, h0, h1, h2, h3]) (dst := .rax) (rb := rbJ2) (q := .full) (v := p)
    rfl (by simp) (by simp) hdec2e8
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2e8#64 + 7#64 = base + BitVec.ofNat 64 (0x2e8 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2e8]; rfl)
  refine step_bind (by simpa using hc2e8) hs2e8 (by sep_perm) ?_
  rw [show base + 0x2e8#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, h0, h1, h2, h3] : List (BitVec 8)).length =
      base + 0x2ef#64 by rw [BitVec.add_assoc]; rfl]
  let rbJ3 := rbJ2.writeReg64 .rax p
  -- `0x2ef`: `lea 0x18(%rax), %r12` (4B)
  have hc2ef := allocMeta_noReloc (off := 0x2ef) (len := 4) (bs := [0x4c#8, 0x8d#8, 0x60#8, 0x18#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc2ef (step_lea_r64 (cfg := cfg) (pc := base + 0x2ef#64) (bs := [0x4c#8, 0x8d#8, 0x60#8, 0x18#8])
    (dst := .r12)
    (ma := { seg := .none, base := some .rax, index := none, disp := 0x18#64, ripRel := false, addr32 := false })
    (rb := rbJ3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x2ef#64 + BitVec.ofNat 64 [0x4c#8, 0x8d#8, 0x60#8, 0x18#8].length =
      base + 0x2f3#64 by rw [BitVec.add_assoc]; rfl]
  let rbJ4 := rbJ3.writeReg64 .r12 (evalAddrRegs (base + 0x2ef#64) 4 rbJ3
    { seg := .none, base := some .rax, index := none, disp := 0x18#64, ripRel := false, addr32 := false })
  -- `0x2f3`: `mov $0x64, %eax` (5B)
  have hc2f3 := allocMeta_noReloc (off := 0x2f3) (len := 5) (bs := [0xb8#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc2f3 (step_mov_r32_imm (cfg := cfg) (pc := base + 0x2f3#64) (imm := 0x64#64)
    (bs := [0xb8#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rbJ4)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x2f3#64 + BitVec.ofNat 64 [0xb8#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  let rbJ5 := rbJ4.writeReg64 .rax ((0x64#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x2f8`: `jmp 0x257` (5B)
  have hc2f8 := allocMeta_noReloc (off := 0x2f8) (len := 5) (bs := [0xe9#8, 0x5a#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc2f8 (step_jmp_rel (cfg := cfg) (pc := base + 0x2f8#64) (disp := BitVec.ofInt 64 (-166))
    (bs := [0xe9#8, 0x5a#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rbJ5) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  rw [show base + 0x2f8#64 + BitVec.ofNat 64 [0xe9#8, 0x5a#8, 0xff#8, 0xff#8, 0xff#8].length +
      BitVec.ofInt 64 (-166) = base + 0x257#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  have hreg5 : ∀ r, r ≠ .rax → r ≠ .r12 → rbJ5.readReg64 r = rbJ.readReg64 r := by
    intro r h1 h2
    dsimp only [rbJ5, rbJ4, rbJ3, rbJ2, rbJ1]
    rw [readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h2.symm,
        readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm,
        readReg64_writeReg64_of_ne _ h1.symm]
  have hwf5 : AllocMetaRegsWf rb0 rbJ5 :=
    ⟨by rw [hreg5 .rsp (by decide) (by decide)]; exact hwfJ.1,
     by rw [hreg5 .r13 (by decide) (by decide)]; exact hwfJ.2.1,
     by rw [hreg5 .r14 (by decide) (by decide)]; exact hwfJ.2.2.1,
     by rw [hreg5 .r15 (by decide) (by decide)]; exact hwfJ.2.2.2.1,
     hwfJ.2.2.2.2.1, hwfJ.2.2.2.2.2⟩
  have hr12_5 : rbJ5.readReg64 .r12 = p + 24#64 := by
    dsimp only [rbJ5, rbJ4]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, rbJ3, readReg64_writeReg64_self, BitVec.add_zero]
  have hrax5 : rbJ5.readReg64 .rax = 100#64 := by
    dsimp only [rbJ5]; rw [readReg64_writeReg64_self]; rfl
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbJ5 hwf5 hr12_5 hrax5)

/-- `0x297 -> 0x20e..0x21b`: test `al`, branch to `0x20e`, and load `mprotect(p, 4096, 3)` arguments. -/
private theorem allocMeta_mprotect_297_to_21b
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {p : BitVec 64} {rb0 rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwf : AllocMetaRegsWf rb0 rb) (hrbx : rb.readReg64 .rbx = p) (hal : rb.readReg8 .al = 1#8)
    (hCont : ∀ rbPre : X86Regs,
      AllocMetaRegsWf rb0 rbPre →
      rbPre.readReg64 .rbx = p →
      rbPre.readReg64 .rdi = p →
      rbPre.readReg64 .rsi = 4096#64 →
      rbPre.readReg64 .rdx = 3#64 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x21b#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbPre ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x297#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  -- `0x297`: `test %al, %al` (2B)
  have hc297 := allocMeta_noReloc (off := 0x297) (len := 2) (bs := [0x84#8, 0xc0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc297 (step_test_al_al (rb := rb) rfl) (by sep_perm) ?_
  rw [show base + 0x297#64 + 2#64 = base + 0x299#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rb1 => reaches_step_pure_elim fun hag1 => ?_
  obtain ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_preserves hag1
  have hzf1_false : rb1.rflags.zf = false := by
    rw [hzf1]
    change (computeLogicFlags .B8 ((rb.readReg8 .al).zeroExtend 64) rb.rflags.df).1.zf = false
    rw [computeLogicFlags_B8_zf, hal]; decide
  -- `0x299`: `jne 0x20e` (6B, taken)
  have hc299 := allocMeta_noReloc (off := 0x299) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc299 (step_jcc_rel (cfg := cfg) (pc := base + 0x299#64) (cc := .ne)
    (disp := BitVec.ofInt 64 (-145))
    (bs := [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rb1)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc20e : (if evalCond .ne rb1.rflags = true then
        base + 0x299#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8].length +
          BitVec.ofInt 64 (-145)
      else base + 0x299#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8].length) =
      base + 0x20e#64 := by
    dsimp only [evalCond]; simp only [hzf1_false, Bool.not_false, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [hpc20e]
  -- `0x20e`: `mov $3, %edx` (5B)
  have hc20e := allocMeta_noReloc (off := 0x20e) (len := 5) (bs := [0xba#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc20e (step_mov_r32_imm (bs := [0xba#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rdx) (imm := 3#64) (rb := rb1) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  rw [show base + 0x20e#64 + BitVec.ofNat 64 [0xba#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x213#64 by rw [BitVec.add_assoc]; rfl]
  let rbM1 := rb1.writeReg64 .rdx ((3#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x213`: `mov $0x1000, %esi` (5B)
  have hc213 := allocMeta_noReloc (off := 0x213) (len := 5) (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc213 (step_mov_r32_imm (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    (dst := .rsi) (imm := 0x1000#64) (rb := rbM1) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  rw [show base + 0x213#64 + BitVec.ofNat 64 [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x218#64 by rw [BitVec.add_assoc]; rfl]
  let rbM2 := rbM1.writeReg64 .rsi ((0x1000#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x218`: `mov %rbx, %rdi` (3B)
  have hc218 := allocMeta_noReloc (off := 0x218) (len := 3) (bs := [0x48#8, 0x89#8, 0xdf#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc218 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xdf#8])
    (dst := .rdi) (src := .rbx) (rb := rbM2) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  rw [show base + 0x218#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length =
      base + 0x21b#64 by rw [BitVec.add_assoc]; rfl]
  let rbPre := rbM2.writeReg64 .rdi (rbM2.readReg64 .rbx)
  have hregPre : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → rbPre.readReg64 r = rb.readReg64 r := by
    intro r h1 h2 h3
    dsimp only [rbPre, rbM2, rbM1]
    rw [readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h2.symm,
        readReg64_writeReg64_of_ne _ h3.symm]
    change rb1.regs.get r = _; rw [hregs1]; rfl
  have hwfPre : AllocMetaRegsWf rb0 rbPre :=
    ⟨by rw [hregPre .rsp (by decide) (by decide) (by decide)]; exact hwf.1,
     by rw [hregPre .r13 (by decide) (by decide) (by decide)]; exact hwf.2.1,
     by rw [hregPre .r14 (by decide) (by decide) (by decide)]; exact hwf.2.2.1,
     by rw [hregPre .r15 (by decide) (by decide) (by decide)]; exact hwf.2.2.2.1,
     by dsimp only [rbPre, rbM2, rbM1]; change rb1.rflags.df = false; rw [hdf1]; exact hwf.2.2.2.2.1,
     hwf.2.2.2.2.2⟩
  have hrbxPre : rbPre.readReg64 .rbx = p := by
    rw [hregPre .rbx (by decide) (by decide) (by decide)]; exact hrbx
  have hrdiPre : rbPre.readReg64 .rdi = p := by
    dsimp only [rbPre, rbM2, rbM1]
    rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide)]
    change rb1.regs.get .rbx = p; rw [hregs1]; exact hrbx
  have hrsiPre : rbPre.readReg64 .rsi = 4096#64 := by
    dsimp only [rbPre, rbM2, rbM1]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
  have hrdxPre : rbPre.readReg64 .rdx = 3#64 := by
    dsimp only [rbPre, rbM2, rbM1]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self]; rfl
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbPre hwfPre hrbxPre hrdiPre hrsiPre hrdxPre)

/-- `0x220..0x222 -> 0x29f`: test `eax == 0` and jump to `0x29f`. -/
private theorem allocMeta_mprotect_220_to_29f
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {p : BitVec 64} {rb0 rbOut : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwfOut : AllocMetaRegsWf rb0 rbOut)
    (hrbxOut : rbOut.readReg64 .rbx = p) (hRax0 : rbOut.readReg64 .rax = 0#64)
    (hCont : ∀ rb2 : X86Regs,
      AllocMetaRegsWf rb0 rb2 →
      rb2.readReg64 .rbx = p →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x29f#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb2 ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x220#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbOut ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  -- `0x220`: `test %eax, %eax` (2B)
  have hc220 := allocMeta_noReloc (off := 0x220) (len := 2) (bs := [0x85#8, 0xc0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc220 (step_test_r32_self (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rbOut)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x220#64 + BitVec.ofNat 64 [0x85#8, 0xc0#8].length =
      base + 0x222#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rb2 => reaches_step_pure_elim fun hag2 => ?_
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_preserves hag2
  have hzf2_true : rb2.rflags.zf = true := by
    rw [hzf2]
    change (computeLogicFlags .D32 ((rbOut.readReg32 .rax).zeroExtend 64) rbOut.rflags.df).1.zf = true
    rw [computeLogicFlags_D32_zf]
    have : rbOut.readReg32 .rax = 0#32 := by
      change (rbOut.readReg64 .rax).truncate 32 = 0#32; rw [hRax0]; rfl
    rw [this]; decide
  -- `0x222`: `je 0x29f` (2B, taken)
  have hc222 := allocMeta_noReloc (off := 0x222) (len := 2) (bs := [0x74#8, 0x7b#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc222 (step_jcc_rel (cfg := cfg) (pc := base + 0x222#64) (cc := .e) (disp := 0x7b#64)
    (bs := [0x74#8, 0x7b#8]) (rb := rb2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc29f : (if evalCond .e rb2.rflags = true then
        base + 0x222#64 + BitVec.ofNat 64 [0x74#8, 0x7b#8].length + 0x7b#64
      else base + 0x222#64 + BitVec.ofNat 64 [0x74#8, 0x7b#8].length) =
      base + 0x29f#64 := by
    dsimp only [evalCond]; simp only [hzf2_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [hpc29f]
  have hwf2 : AllocMetaRegsWf rb0 rb2 :=
    ⟨by change rb2.regs.get .rsp = _; rw [hregs2]; exact hwfOut.1,
     by change rb2.regs.get .r13 = _; rw [hregs2]; exact hwfOut.2.1,
     by change rb2.regs.get .r14 = _; rw [hregs2]; exact hwfOut.2.2.1,
     by change rb2.regs.get .r15 = _; rw [hregs2]; exact hwfOut.2.2.2.1,
     by rw [hdf2]; exact hwfOut.2.2.2.2.1, hwfOut.2.2.2.2.2⟩
  have hrbx2 : rb2.readReg64 .rbx = p := by
    change rb2.regs.get .rbx = p; rw [hregs2]; exact hrbxOut
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rb2 hwf2 hrbx2)

/-- `0x287..0x297`: load `avail_meta_area_brk` into `rbx`, test page alignment, `sete al`. -/
private theorem allocMeta_cached_287_to_297
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {p : BitVec 64} {rb0 rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hp_pg : p.toNat % 4096 = 0) (hwf : AllocMetaRegsWf rb0 rb)
    (hCont : ∀ rb3 : X86Regs,
      AllocMetaRegsWf rb0 rb3 →
      rb3.readReg64 .rbx = p →
      rb3.readReg8 .al = 1#8 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x297#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb3 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
           .full p ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x287#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
         .full p ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x287`: `mov AVAIL_META_AREA_BRK(%rip), %rbx` (7B, reloc `0x28a`, addend `0x44`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x287) (relocOff := 0x28a) (len := 7) (addend := 0x44)
    (pfx := [0x48#8, 0x8b#8, 0x1d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨b0, b1, b2, b3, hc287, ha287⟩
  have hdec287 : X86.decode [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbx) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs287 := step_mov_load64 (cfg := cfg) (pc := base + 0x287#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
    (bs := [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3]) (dst := .rbx) (rb := rb) (q := .full) (v := p)
    rfl (by simp) (by simp) hdec287
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x287#64 + 7#64 = base + BitVec.ofNat 64 (0x287 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha287]; rfl)
  refine step_bind (by simpa using hc287) hs287 (by sep_perm) ?_
  rw [show base + 0x287#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x28e#64 by rw [BitVec.add_assoc]; rfl]
  let rb1 := rb.writeReg64 .rbx p
  -- `0x28e`: `test $0xfff, %ebx` (6B)
  have hc28e := allocMeta_noReloc (off := 0x28e) (len := 6)
    (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc28e (step_test_r32_imm (cfg := cfg) (pc := base + 0x28e#64) (imm := 0xfff#64)
    (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8]) (r := .rbx) (rb := rb1)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x28e#64 + BitVec.ofNat 64 [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length =
      base + 0x294#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rb2 => reaches_step_pure_elim fun hag2 => ?_
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_preserves hag2
  have hpLow0 : (p.truncate 32 &&& (0xfff#64 : BitVec 64).truncate 32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (p.truncate 32).toNat % 4096 = 0 := by
      rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]; exact hp_pg
    have h2 : (p.truncate 32 &&& 4095#32).toNat = (p.truncate 32).toNat % 4096 := by
      simp [Nat.and_two_pow_sub_one_eq_mod _ 12]
    have h3 : (0xfff#64 : BitVec 64).truncate 32 = 4095#32 := rfl
    rw [h3, h2, h1]; rfl
  have hzf2_true : rb2.rflags.zf = true := by
    rw [hzf2]
    change (computeLogicFlags .D32 ((rb1.readReg32 .rbx &&& (0xfff#64 : BitVec 64).truncate 32).zeroExtend 64) rb1.rflags.df).1.zf = true
    rw [computeLogicFlags_D32_zf]
    have : rb1.readReg32 .rbx = p.truncate 32 := by
      change (rb1.readReg64 .rbx).truncate 32 = p.truncate 32
      dsimp only [rb1]; rw [readReg64_writeReg64_self]
    rw [this, hpLow0]; decide
  -- `0x294`: `sete %al` (3B)
  have hc294 := allocMeta_noReloc (off := 0x294) (len := 3) (bs := [0x0f#8, 0x94#8, 0xc0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc294 (step_sete_al (rb := rb2) rfl) (by sep_perm) ?_
  rw [show base + 0x294#64 + 3#64 = base + 0x297#64 by rw [BitVec.add_assoc]; rfl]
  let rb3 := rb2.writeReg8 .al (if rb2.rflags.zf = true then 1#8 else 0#8)
  have hal3 : rb3.readReg8 .al = 1#8 := by
    dsimp only [rb3]; rw [hzf2_true]; simp only [↓reduceIte]
    exact readReg8_al_writeReg8_al rb2 1#8
  have hreg3 : ∀ r, r ≠ .rax → r ≠ .rbx → rb3.readReg64 r = rb.readReg64 r := by
    intro r h1 h2
    dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ h1.symm]
    change rb2.regs.get r = _; rw [hregs2]
    change rb1.readReg64 r = _; dsimp only [rb1]
    rw [readReg64_writeReg64_of_ne _ h2.symm]
  have hwf3 : AllocMetaRegsWf rb0 rb3 :=
    ⟨by rw [hreg3 .rsp (by decide) (by decide)]; exact hwf.1,
     by rw [hreg3 .r13 (by decide) (by decide)]; exact hwf.2.1,
     by rw [hreg3 .r14 (by decide) (by decide)]; exact hwf.2.2.1,
     by rw [hreg3 .r15 (by decide) (by decide)]; exact hwf.2.2.2.1,
     by dsimp only [rb3]; change rb2.rflags.df = false; rw [hdf2]; exact hwf.2.2.2.2.1,
     hwf.2.2.2.2.2⟩
  have hrbx3 : rb3.readReg64 .rbx = p := by
    dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]
    change rb2.regs.get .rbx = p; rw [hregs2]; exact readReg64_writeReg64_self rb .rbx p
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rb3 hwf3 hrbx3 hal3)

/-! ## Public Theorems -/

/-- Step `0x29f..0x2f8 -> 0x257` linking a fresh 4096-byte page `p` (`rbx = p`) onto the
    `meta_area` list, initializing `p->check = secret`, `p->nslots = 101`, carving `m = p + 24`,
    and returning via `allocMeta_tail_257` with `Pure.appendMetaAreaState`. -/
public theorem allocMeta_link_29f {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat}
    {st : Pure.MallocngState} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur p oldAvailBrk retAddr : BitVec 64}
    {rb0 rb : X86Regs}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hPhys4 : 4096 ≤ physAvail)
    (hPhysRemEq : physRem = physAvail - 4096)
    (hSlotsRemLo : slotsAvail - 2 ≤ slotsRem) (hSlotsRemHi : slotsRem ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_x86lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hbrk_x86 : newBrkCur.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hctxBrk_zero : newCtxBrk ≠ 0#64)
    (hctxBrk_eq : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hshift_lb : 0 < newShift →
      2 ^ (newShift + 1) - 2 - 2 * newShift ≤
        Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0) + newAvailAreas)
    (hwf : AllocMetaRegsWf rb0 rb) (hrbx : rb.readReg64 .rbx = p) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x29f#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit p 4096 ∗
       (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart newBrkCur ∗
       SlabPool x86VmResources vg physRem slotsRem)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  let Frest : X86.SepProp :=
    AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
      (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
    (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart newBrkCur ∗
    SlabPool x86VmResources vg physRem slotsRem
  -- Extract freshness `∀ ma ∈ st.metaAreas, p ≠ ma.base`
  refine X86.Reaches.mono_pre
    (P' := ⌜∀ ma ∈ st.metaAreas, p ≠ ma.base⌝ ∗
      X86.codeAt base slice ∗ X86.regsOwn rb ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      (X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗ Frest))
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (ptsToUninit_fresh_metaAreas st.metaAreas)) ?_
      dsimp only [Frest]; sep_perm) ?_
  refine X86.reaches_pure_elim fun hp_fresh => ?_
  have hXLim : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
  let st' := Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur 0
  have hPostPure : Pure.AllocMetaPostPure st st' (p + 24#64) :=
    Pure.appendMetaArea_post hInv hinit hring hp_pg hp_min (by omega) hp_fresh hsh_le
      hbrk_ge hbrk_le hctxBrk_zero hctxBrk_eq
      (by have := x86MaxHeapPhysInit_le_pure; omega) hshift_lb
  have hInv' : Pure.MallocngStateInv st' := hPostPure.1
  have hmVa : (p + 24#64).toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat := by
    have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have : (p + 24#64).toNat = p.toNat + 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold Pure.META_STRIDE_BYTES; omega
  have hAreasLen : st'.metaAreas.length = st.metaAreas.length + 1 := by
    dsimp only [st', Pure.appendMetaAreaState]
    cases hrev : st.metaAreas.reverse with
    | nil =>
      have : st.metaAreas = [] := List.reverse_eq_nil_iff.mp hrev
      simp [this]
    | cons last initRev =>
      have hst : st.metaAreas = initRev.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [hst]; simp
  have hPhysCap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physRem ≤ maxHeapPhysInit vg := by
    rw [maxHeapPhysInit_eq, hAreasLen]
    have hgrp : st'.groups = st.groups := rfl
    rw [hgrp]; omega
  have hStepSlow : AllocMetaStepOutcome false st st' physAvail slotsAvail physRem slotsRem :=
    Or.inr ⟨rfl, hAreasLen, rfl, rfl, by omega, by omega, hSlotsRemLo, hSlotsRemHi, hring, havc0, by omega⟩
  -- Stage 1: `0x29f..0x2bf` under opaque frame
  refine allocMeta_link_29f_to_2bf (newAvailAreas := newAvailAreas) (p := p) (oldAvailBrk := oldAvailBrk)
    (tail := st.metaAreaTail) hPl hLh hreal hwf hrbx fun rb4 hwf4 hrbx4 hrax4 hzf4_eq => ?_
  -- Shared join at `0x2c9` -> Stage 2 (`0x2c9..0x257`) -> `allocMeta_tail_257`
  have hJoin2c9 : ∀ (rbJ : X86Regs) (updatedOldAreas : List Pure.MetaAreaDesc),
      AllocMetaRegsWf rb0 rbJ →
      rbJ.readReg64 .rbx = p →
      st'.metaAreas = updatedOldAreas ++
        [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] →
      X86.Reaches cfg (base + 0x2c9#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗
         X86.ptsToUninit p 4096 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 newAvailAreas) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full (p + 4096#64) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead ∗
         sepList (MetaAreaAt x86VmResources vg st.secret) updatedOldAreas ∗
         AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
           (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
         (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
         u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
           ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
         u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
         X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
         X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
         sepList MetaSlot st.groups ∗
         sepList (GroupAt x86VmResources vg) st.groups ∗
         FreeMetaRingSep st.freeMetaRing ∗
         X86.brkOwn st.brkStart newBrkCur ∗
         SlabPool x86VmResources vg physRem slotsRem)
        (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
    intro rbJ updatedOldAreas hwfJ hrbxJ hAreas'
    rw [ptsToUninit_4096_split_metaArea p]
    let FJ : X86.SepProp :=
      X86.ptsToUninit (p + 8#64) 8 ∗
      X86.ptsToUninit (p + 20#64) 4 ∗
      X86.ptsToUninit (p + 24#64) 40 ∗
      X86.ptsToUninit (p + 64#64) 4000 ∗
      X86.ptsToUninit (p + 4064#64) 32 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 newAvailAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full (p + 4096#64) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead ∗
      sepList (MetaAreaAt x86VmResources vg st.secret) updatedOldAreas ∗
      AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
        (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
      (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
      sepList MetaSlot st.groups ∗
      sepList (GroupAt x86VmResources vg) st.groups ∗
      FreeMetaRingSep st.freeMetaRing ∗
      X86.brkOwn st.brkStart newBrkCur ∗
      SlabPool x86VmResources vg physRem slotsRem
    refine X86.Reaches.mono_pre (by dsimp only [FJ]; sep_perm)
      (allocMeta_link_2c9_to_257 (p := p) (secret := st.secret) (oldTail := st.metaAreaTail) (F := FJ)
        hPl hLh hreal hwfJ hrbxJ fun rbJ5 hwf5 hr12_5 hrax5 => ?_)
    have hVa' : X86VaBounds st' := by
      refine ⟨?_, hVa.2.1, hbrk_x86⟩
      intro a ha
      rw [hAreas'] at ha
      rcases List.mem_append.mp ha with hOld | hNew
      · have hSub : a.base ∈ st.metaAreas.map Pure.MetaAreaDesc.base := by
          have hBaseEq : updatedOldAreas.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base := by
            have h1 := congrArg (List.map Pure.MetaAreaDesc.base) hAreas'
            simp only [List.map_append, List.map_cons, List.map_nil] at h1
            have h2 : st'.metaAreas.map Pure.MetaAreaDesc.base =
                st.metaAreas.map Pure.MetaAreaDesc.base ++ [p] := by
              dsimp only [st', Pure.appendMetaAreaState]
              cases hrev : st.metaAreas.reverse with
              | nil =>
                have : st.metaAreas = [] := List.reverse_eq_nil_iff.mp hrev
                simp [this]
              | cons last initRev =>
                have hst : st.metaAreas = initRev.reverse ++ [last] := by
                  have := congrArg List.reverse hrev
                  simpa using this
                rw [hst]; simp
            rw [h2] at h1
            exact List.append_inj_left' h1.symm rfl
          rw [← hBaseEq]
          exact List.mem_map.mpr ⟨a, hOld, rfl⟩
        rcases List.mem_map.mp hSub with ⟨b, hb, hbeq⟩
        rw [← hbeq]; exact hVa.1 b hb
      · simp only [List.mem_singleton] at hNew; subst hNew
        change p.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat; omega
    have hrax5' : rbJ5.readReg64 .rax = BitVec.ofNat 64 st'.availMetaCount := hrax5
    have hav5 : st'.availMeta = (p + 24#64) + 40#64 := by
      dsimp only [st', Pure.appendMetaAreaState]; rw [BitVec.add_assoc]; rfl
    let Rtail : X86.SepProp :=
      X86.ptsToU64 p .full st.secret ∗
      X86.ptsToUninit (p + 8#64) 8 ∗
      X86.ptsToU32 (p + 16#64) .full ((0x65#64 : BitVec 64).truncate 32) ∗
      X86.ptsToUninit (p + 20#64) 4 ∗
      X86.ptsToUninit (p + 64#64) 4000 ∗
      X86.ptsToUninit (p + 4064#64) 32 ∗
      (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 newAvailAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full p ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full (p + 4096#64) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
      sepList MetaSlot st.groups ∗
      sepList (GroupAt x86VmResources vg) st.groups ∗
      sepList (MetaAreaAt x86VmResources vg st.secret) updatedOldAreas ∗
      FreeMetaRingSep st.freeMetaRing ∗
      X86.brkOwn st.brkStart newBrkCur ∗
      SlabPool x86VmResources vg physRem slotsRem
    refine X86.Reaches.mono_pre (by dsimp only [FJ, Rtail, base, ctxAddr]; sep_perm)
      (allocMeta_tail_257 (fastOnly := false) (physRem := physRem) (slotsRem := slotsRem)
        (oldAv := st.availMeta) (oldCnt := BitVec.ofNat 64 st.availMetaCount)
        (R := Rtail) hPl hLh hreal hcap40 hcap264 hwf5 hr12_5 hrax5' hav5
        hPostPure hmVa hPhysCap' hStepSlow (by omega) ?_)
    dsimp only [Rtail]
    have hNewMa :
        (X86.ptsToU64 p .full st.secret ∗
         X86.ptsToUninit (p + 8#64) 8 ∗
         X86.ptsToU32 (p + 16#64) .full ((0x65#64 : BitVec 64).truncate 32) ∗
         X86.ptsToUninit (p + 20#64) 4 ∗
         X86.ptsToUninit (p + 64#64) 4000 ∗
         X86.ptsToUninit (p + 4064#64) 32) =
        MetaAreaAt x86VmResources vg st.secret
          { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 } := by
      unfold MetaAreaAt; simp only [beq_self_eq_true, ↓reduceIte]; rfl
    have hActEq : (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st') =
        (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st) := rfl
    have hCap' :
        4096 * (updatedOldAreas ++
          ([{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] :
            List Pure.MetaAreaDesc)).length +
        (st.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
          X86_MAX_HEAP_PHYS_INIT := by
      rw [← hAreas']
      change 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ X86_MAX_HEAP_PHYS_INIT
      rw [maxHeapPhysInit_eq] at hPhysCap'; exact hPhysCap'
    have hAvLim' : 0 < newAvailAreas →
        (p + 4096#64).toNat + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat := by
      intro _
      have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      have : (p + 4096#64).toNat = p.toNat + 4096 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      omega
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    rw [hAreas', sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp, hActEq]
    have hSec' : st'.secret = st.secret := rfl
    have hInit' : st'.initDone = st.initDone := rfl
    have hMc' : st'.mmapCounter = st.mmapCounter := rfl
    have hFm' : freeMetaHead st' = freeMetaHead st := rfl
    have hAvA' : st'.availMetaAreas = newAvailAreas := rfl
    have hSh' : st'.metaAllocShift = newShift := rfl
    have hTail' : st'.metaAreaTail = p := rfl
    have hAvBrk' : st'.availMetaAreaBrk = p + 4096#64 := rfl
    have hUsg' : st'.usageByClass = st.usageByClass := rfl
    have hUnm' : st'.unmapSeq = st.unmapSeq := rfl
    have hBnc' : st'.bounces = st.bounces := rfl
    have hSeq' : st'.seq = st.seq := rfl
    have hBrkC' : st'.ctxBrk = newCtxBrk := rfl
    have hGrps' : st'.groups = st.groups := rfl
    have hFmr' : st'.freeMetaRing = st.freeMetaRing := rfl
    have hBrkS' : st'.brkStart = st.brkStart := rfl
    have hBrkCur' : st'.brkCur = newBrkCur := rfl
    rw [hSec', hInit', hMc', hFm', hAvA', hSh', hTail', hAvBrk', hUsg', hUnm', hBnc', hSeq',
        hBrkC', hGrps', hFmr', hBrkS', hBrkCur', ← hNewMa]
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨hInv', hVa'⟩ X86.Entails.rfl)
      (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
        (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap', hAvLim', hBrkLim0⟩))))
    dsimp only [ctxAddr]; sep_perm
  -- Branch at `0x2bf`: `je 0x230` (6B)
  have hc2bf := allocMeta_noReloc (off := 0x2bf) (len := 6)
    (bs := [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc2bf (step_jcc_rel (cfg := cfg) (pc := base + 0x2bf#64) (cc := .e)
    (disp := BitVec.ofInt 64 (-149))
    (bs := [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rb4)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hInvF := inv_allocMeta_facts hInv
  by_cases hTail0 : st.metaAreaTail = 0#64
  · have hpc230 : (if evalCond .e rb4.rflags = true then
        base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length +
          BitVec.ofInt 64 (-149)
      else base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length) =
      base + 0x230#64 := by
      dsimp only [evalCond]; simp only [hzf4_eq, hTail0, beq_self_eq_true, ↓reduceIte]
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc230]
    have hEmpty : st.metaAreas = [] := hInvF.2.2.2.2.2.2.2.2.1.mpr hTail0
    -- `0x230`: `mov %rbx, META_AREA_HEAD(%rip)` (7B, reloc `0x233`, addend `0x34`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x230) (relocOff := 0x233) (len := 7) (addend := 0x34)
      (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
      ⟨j0, j1, j2, j3, hc230, ha230⟩
    have hdec230 : X86.decode [0x48#8, 0x89#8, 0x1d#8, j0, j1, j2, j3] =
        some (.mov .Q64 (.mem (ripRelAddr j0 j1 j2 j3)) (.reg .rbx), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs230 := step_mov_store64_full (cfg := cfg) (pc := base + 0x230#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD)
      (bs := [0x48#8, 0x89#8, 0x1d#8, j0, j1, j2, j3]) (rb := rb4)
      (oldVal := st.metaAreaHead) (newVal := p) rfl (by simp) (by simp) hdec230
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x230#64 + 7#64 = base + BitVec.ofNat 64 (0x230 + 7) := by rw [BitVec.add_assoc]; rfl
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha230]; rfl)
      hrbx4 (Or.inl ⟨.rbx, rfl⟩)
    refine step_bind (by simpa using hc230) hs230 (by dsimp only [Frest]; sep_perm) ?_
    rw [show base + 0x230#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, j0, j1, j2, j3] : List (BitVec 8)).length =
        base + 0x237#64 by rw [BitVec.add_assoc]; rfl]
    -- `0x237`: `jmp 0x2c9` (5B)
    have hc237 := allocMeta_noReloc (off := 0x237) (len := 5) (bs := [0xe9#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine step_bind hc237 (step_jmp_rel (cfg := cfg) (pc := base + 0x237#64) (disp := 0x8d#64)
      (bs := [0xe9#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb4) rfl (by decide) (by decide) (by decide))
      (by sep_perm) ?_
    rw [show base + 0x237#64 + BitVec.ofNat 64 [0xe9#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8].length + 0x8d#64 =
        base + 0x2c9#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    have hHead' : st'.metaAreaHead = p := by dsimp only [st', Pure.appendMetaAreaState]; simp [hTail0]
    have hAreas' : st'.metaAreas = [] ++
        [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] := by
      dsimp only [st', Pure.appendMetaAreaState]; simp [hEmpty]
    have hHeadPts : X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full p =
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead := by
      rw [hHead']
    rw [hHeadPts, hEmpty]
    exact X86.Reaches.mono_pre (by sep_perm) (hJoin2c9 rb4 [] hwf4 hrbx4 hAreas')
  · have hpc2c5 : (if evalCond .e rb4.rflags = true then
        base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length +
          BitVec.ofInt 64 (-149)
      else base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length) =
      base + 0x2c5#64 := by
      dsimp only [evalCond]; simp only [hzf4_eq, beq_false_of_ne hTail0, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    rw [hpc2c5]
    have hNeEmpty : st.metaAreas ≠ [] := fun hE => hTail0 (hInvF.2.2.2.2.2.2.2.2.1.mp hE)
    rcases List.eq_nil_or_concat st.metaAreas with hE | ⟨initAreas, lastMa, hSplitAreas⟩
    · exact absurd hE hNeEmpty
    rw [List.concat_eq_append] at hSplitAreas
    obtain ⟨hLastBase, hLastNext0⟩ := hInvF.2.2.2.2.2.2.2.2.2 lastMa (by rw [hSplitAreas]; simp)
    rw [hSplitAreas, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
    have hLastUnf : MetaAreaAt x86VmResources vg st.secret lastMa =
        (X86.ptsToU64 lastMa.base .full st.secret ∗
         X86.ptsToUninit (lastMa.base + 8#64) 8 ∗
         X86.ptsToU32 (lastMa.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
         X86.ptsToUninit (lastMa.base + 20#64) 4 ∗
         X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * lastMa.carvedSlots))
           (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
         X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
           Pure.META_AREA_TAIL_BYTES) := by
      unfold MetaAreaAt; rw [hLastNext0]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [hLastUnf]
    -- `0x2c5`: `mov %rbx, 8(%rax)` (4B)
    have hc2c5 := allocMeta_noReloc (off := 0x2c5) (len := 4) (bs := [0x48#8, 0x89#8, 0x58#8, 0x08#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hs2c5 := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x2c5#64) (addr := lastMa.base + 8#64)
      (ma := { seg := .none, base := some .rax, index := none, disp := 8#64, ripRel := false, addr32 := false })
      (src := .reg .rbx)
      (bs := [0x48#8, 0x89#8, 0x58#8, 0x08#8]) (rb := rb4) (newVal := p)
      rfl (by decide) (by decide) (by decide)
      (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hrax4, hLastBase])
      hrbx4 (Or.inl ⟨.rbx, rfl⟩)
    refine step_bind hc2c5 hs2c5 (by sep_perm) ?_
    rw [show base + 0x2c5#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x58#8, 0x08#8].length =
        base + 0x2c9#64 by rw [BitVec.add_assoc]; rfl]
    have hpNe0 : p ≠ 0#64 := by
      intro h0; subst h0; simp only [BitVec.toNat_ofNat] at hp_min; unfold Pure.PURE_MMAP_MIN_ADDR at hp_min; omega
    let lastMa' : Pure.MetaAreaDesc := { lastMa with next := p }
    have hLastFold : (X86.ptsToU64 lastMa.base .full st.secret ∗
        X86.ptsToU64 (lastMa.base + 8#64) .full p ∗
        X86.ptsToU32 (lastMa.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
        X86.ptsToUninit (lastMa.base + 20#64) 4 ∗
        X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * lastMa.carvedSlots))
          (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
        X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
          Pure.META_AREA_TAIL_BYTES) = MetaAreaAt x86VmResources vg st.secret lastMa' := by
      unfold MetaAreaAt; dsimp only [lastMa']; rw [beq_false_of_ne hpNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hHead' : st'.metaAreaHead = st.metaAreaHead := by
      dsimp only [st', Pure.appendMetaAreaState]; simp [hTail0]
    have hAreas' : st'.metaAreas = (initAreas ++ [lastMa']) ++
        [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] := by
      dsimp only [st', Pure.appendMetaAreaState]; rw [hSplitAreas]; simp [lastMa']
    refine X86.Reaches.mono_pre ?_ (hJoin2c9 rb4 (initAreas ++ [lastMa']) hwf4 hrbx4 hAreas')
    dsimp only [Frest]
    rw [sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp, ← hLastFold, hHead']
    sep_perm

/-! ## 5. `mprotect` Unsealing (`0x297 -> 0x20e -> 0x29f` & `0x287 -> 0x297`) -/

/-- Shared `0x297 -> 0x20e (mprotect) -> 0x29f` unsealing of `protNoneRange p 4096` with `physMemOwn 4096`. -/
public theorem allocMeta_mprotect_297 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail physRem slotsRem cap : Nat}
    {st : Pure.MallocngState} {newAvailAreas newShift : Nat}
    {newCtxBrk newBrkCur p oldAvailBrk retAddr : BitVec 64} {rb0 rb : X86Regs}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys4 : 4096 ≤ physAvail)
    (hPhysRemEq : physRem = physAvail - 4096)
    (hSlotsRemLo : slotsAvail - 2 ≤ slotsRem) (hSlotsRemHi : slotsRem ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_x86lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hbrk_x86 : newBrkCur.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hctxBrk_zero : newCtxBrk ≠ 0#64)
    (hctxBrk_eq : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hshift_lb : 0 < newShift →
      2 ^ (newShift + 1) - 2 - 2 * newShift ≤
        Pure.mprotectMetaCount st.metaAreas + 1 + newAvailAreas)
    (hwf : AllocMetaRegsWf rb0 rb) (hrbx : rb.readReg64 .rbx = p) (hal : rb.readReg8 .al = 1#8) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x297#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.protNoneRange p 4096 ∗ X86.physMemOwn 4096 ∗
       (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart newBrkCur ∗
       SlabPool x86VmResources vg physRem slotsRem)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  let Frest : X86.SepProp :=
    X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart newBrkCur ∗
    SlabPool x86VmResources vg physRem slotsRem
  -- Stage 1: `0x297 -> 0x20e..0x21b` under opaque frame
  refine X86.Reaches.mono_pre (by unfold AllocMetaSavedFrame; dsimp only [Frest]; sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rb ∗
            (ctxCallee ∗ X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) ∗
             X86.protNoneRange p 4096 ∗ X86.physMemOwn 4096 ∗ Frest)))
    (allocMeta_mprotect_297_to_21b hreal hwf hrbx hal fun rbPre hwfPre hrbxPre hrdiPre hrsiPre hrdxPre => ?_)
  -- `0x21b`: `call mprotect` (5B, reloc `0x21c`)
  rcases allocMeta_reloc_call hreal (off := 0x21b) (relocOff := 0x21c) (symName := "mprotect")
    hLh.ndef_mprotect (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) with
    ⟨b0, b1, b2, b3, hc21b, htgt21b⟩
  have hspAlignCall : rspAlignedEntry (rbPre.readReg64 .rsp - 8#64) := by
    unfold rspAlignedEntry at hspAlign0 ⊢
    rw [hwfPre.1]
    have h48 : rb0.readReg64 .rsp - 40#64 - 8#64 = rb0.readReg64 .rsp - 48#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    rw [h48, BitVec.toNat_sub, show (48#64 : BitVec 64).toNat = 48 from rfl]
    omega
  have hArgsMprot :
      (mprotectProtNoneToUninitFnSpec p 4096).spec.pre
        (readCallConvArgs sysv6Cc (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64))) =
      (⌜p = p ∧ (4096#64 : BitVec 64).toNat = 4096 ∧ 0 < 4096 ∧
         p.toNat % AsmCore.PAGE_SIZE = 0 ∧ p.toNat + AsmCore.pageAlignUp 4096 ≤ X86_USER_VA_LIMIT.toNat ∧
         (3#64 : BitVec 64).truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32⌝ ∗
       X86.protNoneRange p (AsmCore.pageAlignUp 4096) ∗ X86.physMemOwn (AsmCore.pageAlignUp 4096)) := by
    have hArgsEq : readCallConvArgs sysv6Cc (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)) =
        [.int .w64 ((rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rdi),
         .int .w64 ((rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rsi),
         .int .w64 ((rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rdx),
         .int .w64 ((rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rcx),
         .int .w64 ((rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .r8),
         .int .w64 ((rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .r9)] :=
      readCallConvArgs_sysv6 _
    rw [hArgsEq]; dsimp only [mprotectProtNoneToUninitFnSpec]
    have h1 : (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rdi = p := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrdiPre
    have h2 : (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rsi = 4096#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrsiPre
    have h3 : (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rdx = 3#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrdxPre
    rw [h1, h2, h3]
  have hAlign4096 : AsmCore.pageAlignUp 4096 = 4096 := by decide
  refine X86.Reaches.mono_pre
    (by
      have hdupCode : X86.codeAt base slice ⊢ (X86.codeAt base slice ∗ X86.codeAt (base + 0x21b#64) [0xe8#8, b0, b1, b2, b3]) :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hc21b)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      have hsb : X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) =
          X86.stackBytes (rbPre.readReg64 .rsp) (cap - 40) := by rw [hwfPre.1]
      rw [hsb, hArgsMprot, hAlign4096]
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨rfl, rfl, by decide, hp_pg, by omega, by decide⟩ X86.Entails.rfl))))))
      sep_perm)
    (step_call_sysv6 (cfg := cfg) (pc := base + 0x21b#64) (target := pl.symAddr "mprotect")
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (ctx := ctxCallee) (F := X86.codeAt base slice ∗ Frest)
      (rb := rbPre) (cap := cap - 40) (spec := mprotectProtNoneToUninitFnSpec p 4096)
      rfl rfl rfl rfl htgt21b (by omega) (by omega) hspAlignCall hwfPre.2.2.2.2.1
      (by dsimp only [mprotectProtNoneToUninitFnSpec]; omega) (hSpecs.hMprotect p)
      fun rbOut hPres => ?_)
  rw [show base + 0x21b#64 + 5#64 = base + 0x220#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [mprotectProtNoneToUninitFnSpec]
  rw [hAlign4096]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRet0 => ?_
  have hRax0 : rbOut.readReg64 .rax = 0#64 := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, List.map, x86LocEnv,
      List.cons.injEq, Val.int.injEq, and_true, true_and] at hRet0
    exact eq_of_heq hRet0
  obtain ⟨hwfOut, hrbxOut, _, _⟩ := allocMetaRegsWf_after_sysv6 hwfPre hPres
  rw [hrbxPre] at hrbxOut
  -- Stage 2: `0x220..0x222 -> 0x29f` under opaque frame
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rbOut ∗
            (ctxCallee ∗ X86.stackBytes (rbPre.readReg64 .rsp) (cap - 40) ∗ X86.ptsToUninit p 4096 ∗ Frest)))
    (allocMeta_mprotect_220_to_29f hreal hwfOut hrbxOut hRax0 fun rb2 hwf2 hrbx2 => ?_)
  refine X86.Reaches.mono_pre ?_
    (allocMeta_link_29f (fromMmap := true) (oldAvailBrk := oldAvailBrk) hPl hLh hreal (by omega) hcap264 hPhys4
      hPhysRemEq hSlotsRemLo hSlotsRemHi hInv hVa hCap0 hBrkLim0 hinit hring havc0 hp_pg hp_min hp_x86lim hsh_le
      hbrk_ge hbrk_le hbrk_x86 hctxBrk_zero hctxBrk_eq hshift_lb hwf2 hrbx2)
  dsimp only [Frest]; unfold AllocMetaSavedFrame
  rw [hwfPre.1]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) (X86.sepConj_elim_right _ _)

/-- Cached `avail_meta_areas > 0` path (`0x287..0x297 -> allocMeta_mprotect_297`). -/
public theorem allocMeta_cached_287 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys4 : 4096 ≤ physAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0) (havPos : 0 < st.availMetaAreas)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x287#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let p := st.availMetaAreaBrk
  let newAv := st.availMetaAreas - 1
  have hAvEq : st.availMetaAreas = newAv + 1 := by omega
  have hInvF := inv_allocMeta_facts hInv
  obtain ⟨hp_pg, hp_min, _⟩ := hInvF.2.2.1 havPos
  have hp_x86 : p.toNat + 4096 + 4096 * newAv ≤ X86_USER_VA_LIMIT.toNat := by
    dsimp only [p]; have := hAvLim0 havPos; omega
  have hctxBrk_ne0 : st.ctxBrk ≠ 0#64 := fun h0 => by
    have := (hInvF.2.2.2.2.2.2.1 h0).2.1; omega
  unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rb ∗
            X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full p ∗ _))
    (allocMeta_cached_287_to_297 (p := p) hPl hLh hreal hp_pg hwf fun rb3 hwf3 hrbx3 hal3 => ?_)
  have hProtSplit : X86.protNoneRange p (4096 * st.availMetaAreas) =
      (X86.protNoneRange p 4096 ∗
       if 0 < newAv then X86.protNoneRange (p + 4096#64) (4096 * newAv) else X86.emp) := by
    have hlen : 4096 + 4096 * newAv ≤ 2 ^ 64 := by
      have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      omega
    rw [hAvEq, show 4096 * (newAv + 1) = 4096 + 4096 * newAv by omega, X86.protNoneRange_add hlen]
    by_cases h0 : 0 < newAv
    · simp [h0]
    · have : newAv = 0 := by omega
      simp [this]
  have hPoolSplit : SlabPool x86VmResources vg physAvail slotsAvail ⊢
      (X86.physMemOwn 4096 ∗ SlabPool x86VmResources vg (physAvail - 4096) slotsAvail) := by
    unfold SlabPool VaSlots x86VmResources; dsimp only
    refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepExists_intro _ pe))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepExists_intro _ se))
    have hpe : physAvail + pe = 4096 + (physAvail - 4096 + pe) := by omega
    rw [hpe, X86.physMemOwn_add]; sep_perm
  have hShLb : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + 1 + newAv := by
    intro hpos
    have h1 := hInv.shift_area_lb hpos
    omega
  refine X86.Reaches.mono_pre ?_
    (allocMeta_mprotect_297 (physRem := physAvail - 4096) (slotsRem := slotsAvail)
      (newAvailAreas := newAv) (newShift := st.metaAllocShift)
      (newCtxBrk := st.ctxBrk) (newBrkCur := st.brkCur) (oldAvailBrk := p)
      hPl hLh hSpecs hreal hcap128 hcap264 hspAlign0 hPhys4
      rfl (by omega) (Nat.le_refl _) hInv hVa hCap0 hBrkLim0 hinit hring havc0 hp_pg hp_min hp_x86
      hInvF.2.1 hInvF.2.2.2.2.1
      (by have := hInvF.2.2.2.2.2.1; omega) hVa.2.2
      hctxBrk_ne0 (fun hne => hInvF.2.2.2.2.2.2.2.1 ⟨hctxBrk_ne0, hne⟩)
      hShLb hwf3 hrbx3 hal3)
  simp only [havPos, ↓reduceIte]
  dsimp only [p, ctxAddr] at hProtSplit ⊢
  rw [hProtSplit, hAvEq]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hPoolSplit) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
          ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
           (True → st.availMetaAreaBrk.toNat + 4096 * (newAv + 1) ≤ X86_USER_VA_LIMIT.toNat) ∧
           st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝) ∗ _)) ?_
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (by sep_perm)

end VerifiedLibraries.MallocngX86.AllocMetaSlow
