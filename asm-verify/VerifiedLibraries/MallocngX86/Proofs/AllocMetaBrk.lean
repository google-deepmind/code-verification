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
# Slow-Path `SYS_brk` & Fallback Dispatch for `__malloc_alloc_meta` (`AllocMetaBrk`)

Proves `allocMeta_slow_d7_cont` (`0xd7..0x12d`, `0x194..0x209`), parameterized over
`hCached287`, `hLink29f`, and `hMmap12e` so it compiles in parallel with `AllocMetaLink`
and `AllocMetaMmap`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocMeta

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSteps hiding step_bind
open VerifiedLibraries.MallocngX86.AllocMetaSlow
open scoped X86.SepNotation

private theorem reaches_or_elim {cfg : RunCfg} {pc : BitVec 64} {P Q : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hp : X86.Reaches cfg pc P post) (hq : X86.Reaches cfg pc Q post) :
    X86.Reaches cfg pc (P ∨ₛ Q) post := by
  rw [X86.Reaches.iff_execAt] at hp hq ⊢
  rw [X86.sepOr_sepConj_left]
  exact X86.sepOr_elim hp hq

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeSub sz a b c df).2.df = df := by
  cases sz <;> rfl

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by
  cases sz <;> rfl

private theorem allocMetaRegsWf_setRFlags {rb0 rb : X86Regs} {rf : RFlags}
    (hwf : AllocMetaRegsWf rb0 rb) (hdf : rf.df = false) :
    AllocMetaRegsWf rb0 (rb.setRFlags rf) :=
  ⟨by rw [readReg64_setRFlags]; exact hwf.1,
   by rw [readReg64_setRFlags]; exact hwf.2.1,
   by rw [readReg64_setRFlags]; exact hwf.2.2.1,
   by rw [readReg64_setRFlags]; exact hwf.2.2.2.1,
   hdf, hwf.2.2.2.2.2⟩

private theorem inv_set_ctxBrk_neg1 {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) :
    Pure.MallocngStateInv { st with ctxBrk := -1#64 } := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    _, _, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  unfold Pure.MallocngStateInv; dsimp only
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd rfl h,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

private theorem inv_extra_facts {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st) :
    st.initDone ≤ 1 ∧ st.availMetaCount ≤ Pure.META_AREA_NSLOTS ∧
    (∀ ma ∈ st.metaAreas, ma.carvedSlots ≤ Pure.META_AREA_NSLOTS) ∧
    st.freeMetaRing.Nodup ∧
    (0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + st.availMetaAreas) := by
  rcases hInv with ⟨hinit, _, havc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma_wf, hfm_nd, _, _, _, _, _, _, _, _, _, hsh_lb⟩
  exact ⟨hinit, havc, fun ma h => (hma_wf ma h).2.2.2.2, hfm_nd, hsh_lb.1⟩

private theorem slabPool_split {vg : VaGranularity} {physAvail slotsAvail dPhys dSlots : Nat}
    (hp : dPhys ≤ physAvail) (hs : dSlots ≤ slotsAvail) :
    SlabPool x86VmResources vg physAvail slotsAvail ⊢
      (X86.physMemOwn dPhys ∗ X86.vaSlotsAt vg dSlots ∗
       SlabPool x86VmResources vg (physAvail - dPhys) (slotsAvail - dSlots)) := by
  unfold SlabPool VaSlots x86VmResources; dsimp only
  refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_intro _ pe)))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_intro _ se)))
  have hpe : physAvail + pe = dPhys + (physAvail - dPhys + pe) := by omega
  have hse : slotsAvail + se = dSlots + (slotsAvail - dSlots + se) := by omega
  rw [hpe, hse]; simp only [X86.physMemOwn_add, X86.vaSlotsAt_add]; sep_perm

private theorem slabPool_join {vg : VaGranularity} {physAvail slotsAvail dPhys dSlots : Nat}
    (hp : dPhys ≤ physAvail) (hs : dSlots ≤ slotsAvail) :
    (X86.physMemOwn dPhys ∗ X86.vaSlotsAt vg dSlots ∗
     SlabPool x86VmResources vg (physAvail - dPhys) (slotsAvail - dSlots)) ⊢
      SlabPool x86VmResources vg physAvail slotsAvail := by
  unfold SlabPool VaSlots x86VmResources; dsimp only
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ pe se : Nat, X86.physMemOwn (physAvail - dPhys + pe) ∗ X86.vaSlotsAt vg (slotsAvail - dSlots + se)) ∗
         X86.physMemOwn dPhys ∗ X86.vaSlotsAt vg dSlots)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun pe => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
  have hpe : physAvail + pe = dPhys + (physAvail - dPhys + pe) := by omega
  have hse : slotsAvail + se = dSlots + (slotsAvail - dSlots + se) := by omega
  rw [hpe, hse]; simp only [X86.physMemOwn_add, X86.vaSlotsAt_add]; sep_perm

private theorem rspAlignedEntry_sub48 {rsp0 : BitVec 64} (h : rspAlignedEntry rsp0) :
    rspAlignedEntry (rsp0 - 40#64 - 8#64) := by
  unfold rspAlignedEntry at h ⊢
  have h48 : rsp0 - 40#64 - 8#64 = rsp0 - 48#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  rw [h48, BitVec.toNat_sub, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega

/-! ## Opaque-Framed Stepping Stages -/

/-- `0x115..0x12e`: set `ctx.brk := -1` when `avail_meta_areas = 0` and fall through to `0x12e`. -/
private theorem allocMeta_brk_fail_115_steps
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {curCtxBrk : BitVec 64} {rb0 rbF : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwfF : AllocMetaRegsWf rb0 rbF)
    (hCont : ∀ rbF1 : X86Regs,
      AllocMetaRegsWf rb0 rbF1 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x12e#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbF1 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x115#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbF ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full curCtxBrk ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x115`: `cmpq $0, AVAIL_META_AREAS(%rip)` (8B, reloc `0x118`, addend `0x23`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x115) (relocOff := 0x118) (len := 8) (addend := 0x23)
    (pfx := [0x48#8, 0x83#8, 0x3d#8]) (sfx := [0x00#8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨f0, f1, f2, f3, hc115, ha115⟩
  have hdec115 : X86.decode [0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8] =
      some (.alu .cmp .Q64 (.mem (ripRelAddr f0 f1 f2 f3)) (.imm 0#64), 8) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs115 := step_cmp_mem64_imm (cfg := cfg) (pc := base + 0x115#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) (imm := 0#64)
    (bs := [0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8]) (rb := rbF)
    (q := .full) (v := 0#64) rfl (by simp) (by simp) hdec115
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x115#64 + 8#64 = base + BitVec.ofNat 64 (0x115 + 8) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha115]; rfl)
  refine step_bind (by simpa using hc115) hs115 (by sep_perm) ?_
  rw [show base + 0x115#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8] : List (BitVec 8)).length =
      base + 0x11d#64 by rw [BitVec.add_assoc]; rfl]
  have hzf11d : (computeSub .Q64 0#64 0#64 false rbF.rflags.df).2.zf = true := by
    rw [computeSub_Q64_zf]; rfl
  have hdf11d : (computeSub .Q64 0#64 0#64 false rbF.rflags.df).2.df = false := hwfF.2.2.2.2.1
  generalize (computeSub .Q64 0#64 0#64 false rbF.rflags.df).2 = rf11d at hzf11d hdf11d ⊢
  let rbF1 := rbF.setRFlags rf11d
  -- `0x11d`: `movq $-1, BRK(%rip)` (11B, reloc `0x120`, addend `0x390`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x11d) (relocOff := 0x120) (len := 11) (addend := 0x390)
    (pfx := [0x48#8, 0xc7#8, 0x05#8]) (sfx := [0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨g0, g1, g2, g3, hc11d, ha11d⟩
  have hdec11d : X86.decode [0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] =
      some (.mov .Q64 (.mem (ripRelAddr g0 g1 g2 g3)) (.imm 0xffffffffffffffff#64), 11) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs11d := step_mov_store64_full (cfg := cfg) (pc := base + 0x11d#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
    (bs := [0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rbF1)
    (oldVal := curCtxBrk) (newVal := -1#64) rfl (by simp) (by simp) hdec11d
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x11d#64 + 11#64 = base + BitVec.ofNat 64 (0x11d + 11) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 11#64 from rfl, hpc, ha11d]; rfl)
    rfl (Or.inr ⟨0xffffffffffffffff#64, rfl⟩)
  refine step_bind (by simpa using hc11d) hs11d (by sep_perm) ?_
  rw [show base + 0x11d#64 + BitVec.ofNat 64 ([0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] : List (BitVec 8)).length =
      base + 0x128#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x128`: `jne 0x287` (6B, NOT taken)
  have hc128 := allocMeta_noReloc (off := 0x128) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc128 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8])
    (cc := .ne) (disp := 0x159#64) (rb := rbF1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc12e : (if evalCond .ne rbF1.rflags = true then
      base + 0x128#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8].length + 0x159#64
    else base + 0x128#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8].length) =
    base + 0x12e#64 := by
    rw [show evalCond .ne rbF1.rflags = !rf11d.zf from rfl, hzf11d]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
  rw [hpc12e]
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbF1 (allocMetaRegsWf_setRFlags hwfF hdf11d))

/-- `0x1f7..0x209 -> 0x29f`: write `ctx.brk := rbp`, `ctx.avail_meta_areas := 1`, jump to `0x29f`. -/
private theorem allocMeta_brk_succ_1f7_steps
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {curCtxBrk newBrk : BitVec 64} {rbS : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hrbpS : rbS.readReg64 .rbp = newBrk)
    (hCont : X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x29f#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbS ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newBrk ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
         .full (BitVec.ofNat 64 (0 + 1)) ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x1f7#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbS ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full curCtxBrk ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
         .full 0#64 ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x1f7`: `mov %rbp, BRK(%rip)` (7B, reloc `0x1fa`, addend `0x394`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1f7) (relocOff := 0x1fa) (len := 7) (addend := 0x394)
    (pfx := [0x48#8, 0x89#8, 0x2d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨s0, s1, s2, s3, hc1f7, ha1f7⟩
  have hdec1f7 : X86.decode [0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3] =
      some (.mov .Q64 (.mem (ripRelAddr s0 s1 s2 s3)) (.reg .rbp), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs1f7 := step_mov_store64_full (cfg := cfg) (pc := base + 0x1f7#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
    (bs := [0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3]) (rb := rbS)
    (oldVal := curCtxBrk) (newVal := newBrk) rfl (by simp) (by simp) hdec1f7
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x1f7#64 + 7#64 = base + BitVec.ofNat 64 (0x1f7 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha1f7]; rfl)
    hrbpS (Or.inl ⟨.rbp, rfl⟩)
  refine step_bind (by simpa using hc1f7) hs1f7 (by sep_perm) ?_
  rw [show base + 0x1f7#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3] : List (BitVec 8)).length =
      base + 0x1fe#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x1fe`: `movq $1, AVAIL_META_AREAS(%rip)` (11B, reloc `0x201`, addend `0x20`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1fe) (relocOff := 0x201) (len := 11) (addend := 0x20)
    (pfx := [0x48#8, 0xc7#8, 0x05#8]) (sfx := [0x01#8, 0x00#8, 0x00#8, 0x00#8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨t0, t1, t2, t3, hc1fe, ha1fe⟩
  have hdec1fe : X86.decode [0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.mem (ripRelAddr t0 t1 t2 t3)) (.imm 1#64), 11) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs1fe := step_mov_store64_full (cfg := cfg) (pc := base + 0x1fe#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
    (bs := [0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbS)
    (oldVal := 0#64) (newVal := BitVec.ofNat 64 (0 + 1)) rfl (by simp) (by simp) hdec1fe
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x1fe#64 + 11#64 = base + BitVec.ofNat 64 (0x1fe + 11) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 11#64 from rfl, hpc, ha1fe]; rfl)
    rfl (Or.inr ⟨1#64, rfl⟩)
  refine step_bind (by simpa using hc1fe) hs1fe (by sep_perm) ?_
  rw [show base + 0x1fe#64 + BitVec.ofNat 64 ([0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length =
      base + 0x209#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x209`: `jmp 0x29f` (5B)
  have hc209 := allocMeta_noReloc (off := 0x209) (len := 5)
    (bs := [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc209 (step_jmp_rel (bs := [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8])
    (disp := 0x91#64) (rb := rbS) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x209#64 + BitVec.ofNat 64 [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8].length + 0x91#64 =
      base + 0x29f#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  exact X86.Reaches.mono_pre (by sep_perm) hCont

/-- `0x194..0x1c4`: initial `SYS_brk(0)` query, page-align up to `aligned`, store `ctx.brk := aligned`,
    and prepare `SYS_brk(aligned + 8192)`. -/
private theorem allocMeta_brk_init_194_to_1c4
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {brkStart brkCur : BitVec 64} {rb0 rbE3 : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hBrkCurPureLim : brkCur.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hwfE3 : AllocMetaRegsWf rb0 rbE3) (hrbxE3 : rbE3.readReg64 .rbx = 0#64)
    (hCont : let aligned := BitVec.ofNat 64 (AsmCore.pageAlignUp brkCur.toNat)
      ∀ rbB11 : X86Regs,
        AllocMetaRegsWf rb0 rbB11 →
        rbB11.readReg64 .rax = 12#64 →
        rbB11.readReg64 .rdi = aligned + 8192#64 →
        rbB11.readReg64 .rbp = aligned + 8192#64 →
        rbB11.readReg64 .rbx = aligned →
        X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
          (pl.atomAddr malloc_alloc_metaAtomId + 0x1c4#64)
          (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbB11 ∗
           X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full aligned ∗
           X86.brkOwn brkStart brkCur ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x194#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbE3 ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full 0#64 ∗
       X86.brkOwn brkStart brkCur ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x194`: `mov $0xc, %edx` (5B)
  have hc194 := allocMeta_noReloc (off := 0x194) (len := 5) (bs := [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc194 (step_mov_r32_imm (bs := [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rdx) (imm := 0xc#64) (rb := rbE3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x194#64 + BitVec.ofNat 64 [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x199#64 by rw [BitVec.add_assoc]; rfl]
  let rbB1 := rbE3.writeReg64 .rdx (((0xc#64 : BitVec 64).truncate 32).zeroExtend 64)
  -- `0x199`: `mov %rbx, %rdi` (3B)
  have hc199 := allocMeta_noReloc (off := 0x199) (len := 3) (bs := [0x48#8, 0x89#8, 0xdf#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc199 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xdf#8])
    (dst := .rdi) (src := .rbx) (rb := rbB1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x199#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length =
      base + 0x19c#64 by rw [BitVec.add_assoc]; rfl]
  let rbB2 := rbB1.writeReg64 .rdi (rbB1.readReg64 .rbx)
  -- `0x19c`: `mov %rdx, %rax` (3B)
  have hc19c := allocMeta_noReloc (off := 0x19c) (len := 3) (bs := [0x48#8, 0x89#8, 0xd0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc19c (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xd0#8])
    (dst := .rax) (src := .rdx) (rb := rbB2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x19c#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd0#8].length =
      base + 0x19f#64 by rw [BitVec.add_assoc]; rfl]
  let rbB3 := rbB2.writeReg64 .rax (rbB2.readReg64 .rdx)
  -- `0x19f`: `syscall` (`SYS_brk(0)` query)
  have hc19f := allocMeta_noReloc (off := 0x19f) (len := 2) (bs := [0x0f#8, 0x05#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs19f := X86.Reaches.step_syscall_brk_query (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + 0x19f#64) (rb := rbB3) (brkStart := brkStart) (curBrk := brkCur)
    (by
      change rbB3.readReg64 .rax = _; dsimp only [rbB3, rbB2, rbB1]
      rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl)
    (Or.inl (by
      change rbB3.readReg64 .rdi = 0#64; dsimp only [rbB3, rbB2, rbB1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
          readReg64_writeReg64_of_ne _ (by decide), hrbxE3]))
  refine step_bind hc19f hs19f (by sep_perm) ?_
  rw [show base + 0x19f#64 + 2#64 = base + 0x1a1#64 by rw [BitVec.add_assoc]; rfl]
  have hwfB3 : AllocMetaRegsWf rb0 rbB3 := by
    have hreg : ∀ r, r ≠ .rdx → r ≠ .rdi → r ≠ .rax → rbB3.readReg64 r = rbE3.readReg64 r := by
      intro r h1 h2 h3; dsimp only [rbB3, rbB2, rbB1]
      rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
          readReg64_writeReg64_of_ne _ h1.symm]
    exact ⟨by rw [hreg .rsp (by decide) (by decide) (by decide)]; exact hwfE3.1,
           by rw [hreg .r13 (by decide) (by decide) (by decide)]; exact hwfE3.2.1,
           by rw [hreg .r14 (by decide) (by decide) (by decide)]; exact hwfE3.2.2.1,
           by rw [hreg .r15 (by decide) (by decide) (by decide)]; exact hwfE3.2.2.2.1,
           hwfE3.2.2.2.2.1, hwfE3.2.2.2.2.2⟩
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbB3 brkCur ∗ _)) ?_
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rbB4 := X86.Reaches.afterSyscallRegs rbB3 rcx' r11' brkCur
  obtain ⟨hwfB4, hraxB4, _, _, _, hrdxB4⟩ := allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := brkCur) hwfB3
  have hrdxB4_val : rbB4.readReg64 .rdx = 12#64 := by
    rw [hrdxB4]; dsimp only [rbB3, rbB2, rbB1]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self]; rfl
  -- `0x1a1`: `mov %rax, %rbx` (3B)
  have hc1a1 := allocMeta_noReloc (off := 0x1a1) (len := 3) (bs := [0x48#8, 0x89#8, 0xc3#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1a1 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xc3#8])
    (dst := .rbx) (src := .rax) (rb := rbB4) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1a1#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xc3#8].length =
      base + 0x1a4#64 by rw [BitVec.add_assoc]; rfl]
  let rbB5 := rbB4.writeReg64 .rbx (rbB4.readReg64 .rax)
  -- `0x1a4`: `neg %rbx` (3B)
  have hc1a4 := allocMeta_noReloc (off := 0x1a4) (len := 3) (bs := [0x48#8, 0xf7#8, 0xdb#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1a4 (step_neg_r64 (bs := [0x48#8, 0xf7#8, 0xdb#8]) (r := .rbx) (rb := rbB5)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1a4#64 + BitVec.ofNat 64 [0x48#8, 0xf7#8, 0xdb#8].length =
      base + 0x1a7#64 by rw [BitVec.add_assoc]; rfl]
  have hdfB6 : (computeSub .Q64 0#64 (rbB5.readReg64 .rbx) false rbB5.rflags.df).2.df = false := hwfB4.2.2.2.2.1
  generalize (computeSub .Q64 0#64 (rbB5.readReg64 .rbx) false rbB5.rflags.df).2 = rfB6 at hdfB6 ⊢
  let rbB6 := (rbB5.writeReg64 .rbx (0#64 - rbB5.readReg64 .rbx)).setRFlags rfB6
  -- `0x1a7`: `and $0xfff, %ebx` (6B)
  have hc1a7 := allocMeta_noReloc (off := 0x1a7) (len := 6)
    (bs := [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1a7 (step_and_r32_imm (bs := [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    (r := .rbx) (imm := 0xfff#64) (rb := rbB6) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1a7#64 + BitVec.ofNat 64 [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length =
      base + 0x1ad#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbB7 => reaches_step_pure_elim fun hagB7 => ?_
  obtain ⟨hregsB7, _, _, hdfB7, _, _, _, _⟩ := agreeExcept_af_preserves hagB7
  -- `0x1ad`: `add %rax, %rbx` (3B)
  have hc1ad := allocMeta_noReloc (off := 0x1ad) (len := 3) (bs := [0x48#8, 0x01#8, 0xc3#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1ad (step_add_r64_r64 (bs := [0x48#8, 0x01#8, 0xc3#8])
    (dst := .rbx) (src := .rax) (rb := rbB7) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1ad#64 + BitVec.ofNat 64 [0x48#8, 0x01#8, 0xc3#8].length =
      base + 0x1b0#64 by rw [BitVec.add_assoc]; rfl]
  have hdfB8 : (computeAdd .Q64 (rbB7.readReg64 .rbx) (rbB7.readReg64 .rax) false rbB7.rflags.df).2.df = false := by
    rw [hdfB7]; exact hdfB6
  generalize (computeAdd .Q64 (rbB7.readReg64 .rbx) (rbB7.readReg64 .rax) false rbB7.rflags.df).2 = rfB8 at hdfB8 ⊢
  let rbB8 := (rbB7.writeReg64 .rbx (rbB7.readReg64 .rbx + rbB7.readReg64 .rax)).setRFlags rfB8
  have hAlignBv := Pure.brk_alignUp4096_bv hBrkCurPureLim
  let aligned := BitVec.ofNat 64 (AsmCore.pageAlignUp brkCur.toNat)
  have hAlignedEq : aligned = BitVec.ofNat 64 ((brkCur.toNat + 4095) / 4096 * 4096) := by
    dsimp only [aligned]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; rfl
  have hrbxB8 : rbB8.readReg64 .rbx = aligned := by
    dsimp only [rbB8]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
    have h7rbx : rbB7.readReg64 .rbx = (-brkCur) &&& 4095#64 := by
      change rbB7.regs.get .rbx = _; rw [hregsB7, regs_setRFlags]
      change (rbB6.writeReg64 .rbx _).readReg64 .rbx = _; rw [readReg64_writeReg64_self]
      have h6 : rbB6.readReg32 .rbx = (-brkCur).truncate 32 := by
        change (rbB6.readReg64 .rbx).truncate 32 = _
        dsimp only [rbB6, rbB5]; rw [readReg64_setRFlags, readReg64_writeReg64_self,
          readReg64_writeReg64_self, hraxB4, BitVec.zero_sub]
      rw [h6]
      have hAnd : ∀ x : BitVec 64, (x.truncate 32 &&& (0xfff#64 : BitVec 64).truncate 32).zeroExtend 64 =
          x &&& 4095#64 := fun x => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
        by_cases h12 : i < 12
        · have h32 : i < 32 := by omega
          have hm2 : (4095#64 : BitVec 64).getLsbD i = true := by revert i h12; decide
          simp [h32, hm2]
        · have hm2 : (4095#64 : BitVec 64).getLsbD i = false := by revert i hi h12; decide
          by_cases h32 : i < 32 <;> simp [h32, hm2]
      exact hAnd (-brkCur)
    have h7rax : rbB7.readReg64 .rax = brkCur := by
      change rbB7.regs.get .rax = _; rw [hregsB7, regs_setRFlags]
      change (rbB6.writeReg64 .rbx _).readReg64 .rax = _
      rw [readReg64_writeReg64_of_ne _ (by decide)]
      dsimp only [rbB6, rbB5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hraxB4]
    rw [h7rbx, h7rax, hAlignedEq]; exact hAlignBv.1
  -- `0x1b0`: `mov %rdx, %rax` (3B)
  have hc1b0 := allocMeta_noReloc (off := 0x1b0) (len := 3) (bs := [0x48#8, 0x89#8, 0xd0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1b0 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xd0#8])
    (dst := .rax) (src := .rdx) (rb := rbB8) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1b0#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd0#8].length =
      base + 0x1b3#64 by rw [BitVec.add_assoc]; rfl]
  let rbB9 := rbB8.writeReg64 .rax (rbB8.readReg64 .rdx)
  -- `0x1b3`: `lea 0x2000(%rbx), %rbp` (7B)
  have hc1b3 := allocMeta_noReloc (off := 0x1b3) (len := 7)
    (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1b3 (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8])
    (dst := .rbp) (ma := { seg := .none, base := some .rbx, index := none, disp := 0x2000#64, ripRel := false, addr32 := false })
    (rb := rbB9) rfl (by decide) (by decide) (by decide) rfl) (by sep_perm) ?_
  rw [show base + 0x1b3#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8].length =
      base + 0x1ba#64 by rw [BitVec.add_assoc]; rfl]
  let rbB10 := rbB9.writeReg64 .rbp (evalAddrRegs (base + 0x1b3#64) 7 rbB9
    { seg := .none, base := some .rbx, index := none, disp := 0x2000#64, ripRel := false, addr32 := false })
  have hrbxB10 : rbB10.readReg64 .rbx = aligned := by
    dsimp only [rbB10, rbB9]; rw [readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hrbxB8]
  have hrbpB10 : rbB10.readReg64 .rbp = aligned + 8192#64 := by
    dsimp only [rbB10]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    dsimp only [rbB9]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxB8]
  -- `0x1ba`: `mov %rbx, BRK(%rip)` (7B, reloc `0x1bd`, addend `0x394`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1ba) (relocOff := 0x1bd) (len := 7) (addend := 0x394)
    (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨c0, c1, c2, c3, hc1ba, ha1ba⟩
  have hdec1ba : X86.decode [0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3] =
      some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.reg .rbx), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs1ba := step_mov_store64_full (cfg := cfg) (pc := base + 0x1ba#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
    (bs := [0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3]) (rb := rbB10)
    (oldVal := 0#64) (newVal := aligned) rfl (by simp) (by simp) hdec1ba
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x1ba#64 + 7#64 = base + BitVec.ofNat 64 (0x1ba + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha1ba]; rfl)
    hrbxB10 (Or.inl ⟨.rbx, rfl⟩)
  refine step_bind (by simpa using hc1ba) hs1ba (by sep_perm) ?_
  rw [show base + 0x1ba#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3] : List (BitVec 8)).length =
      base + 0x1c1#64 by rw [BitVec.add_assoc]; rfl]
  -- `0x1c1`: `mov %rbp, %rdi` (3B)
  have hc1c1 := allocMeta_noReloc (off := 0x1c1) (len := 3) (bs := [0x48#8, 0x89#8, 0xef#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1c1 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xef#8])
    (dst := .rdi) (src := .rbp) (rb := rbB10) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1c1#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xef#8].length =
      base + 0x1c4#64 by rw [BitVec.add_assoc]; rfl]
  let rbB11 := rbB10.writeReg64 .rdi (rbB10.readReg64 .rbp)
  have hregB11 : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rbp → r ≠ .rdi → rbB11.readReg64 r = rbB4.readReg64 r := by
    intro r h1 h2 h3 h4
    dsimp only [rbB11, rbB10, rbB9, rbB8]
    rw [readReg64_writeReg64_of_ne _ h4.symm, readReg64_writeReg64_of_ne _ h3.symm,
        readReg64_writeReg64_of_ne _ h1.symm, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
    change rbB7.regs.get r = _; rw [hregsB7, regs_setRFlags]
    change (rbB6.writeReg64 .rbx _).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h2.symm]
    dsimp only [rbB6, rbB5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
      readReg64_writeReg64_of_ne _ h2.symm]
  have hwfB11 : AllocMetaRegsWf rb0 rbB11 :=
    ⟨by rw [hregB11 .rsp (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.1,
     by rw [hregB11 .r13 (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.2.1,
     by rw [hregB11 .r14 (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.2.2.1,
     by rw [hregB11 .r15 (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.2.2.2.1,
     hdfB8, hwfE3.2.2.2.2.2⟩
  have hraxB11 : rbB11.readReg64 .rax = 12#64 := by
    dsimp only [rbB11, rbB10, rbB9]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self]
    have h8rdx : rbB8.readReg64 .rdx = rbB4.readReg64 .rdx := by
      have := hregB11 .rdx (by decide) (by decide) (by decide) (by decide)
      dsimp only [rbB11, rbB10, rbB9] at this
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide)] at this
      exact this
    rw [h8rdx, hrdxB4_val]
  have hrdiB11 : rbB11.readReg64 .rdi = aligned + 8192#64 := by
    dsimp only [rbB11]; rw [readReg64_writeReg64_self, hrbpB10]
  have hrbpB11 : rbB11.readReg64 .rbp = aligned + 8192#64 := by
    dsimp only [rbB11]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbpB10]
  have hrbxB11 : rbB11.readReg64 .rbx = aligned := by
    dsimp only [rbB11]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxB10]
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbB11 hwfB11 hraxB11 hrdiB11 hrbpB11 hrbxB11)

/-- `0x1c6..0x1f2`: after initial `SYS_brk(aligned + 8192)` succeeds, prepare `call __mmap(aligned, 4096, ...)`. -/
private theorem allocMeta_brk_init_1c6_to_1f2
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {aligned : BitVec 64} {rb0 rbS0 : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwfS0 : AllocMetaRegsWf rb0 rbS0)
    (hraxS0 : rbS0.readReg64 .rax = aligned + 8192#64)
    (hrbpS0 : rbS0.readReg64 .rbp = aligned + 8192#64)
    (hrbxS0 : rbS0.readReg64 .rbx = aligned)
    (hCont : ∀ rbS8 : X86Regs,
      AllocMetaRegsWf rb0 rbS8 →
      rbS8.readReg64 .rbx = aligned + 4096#64 →
      rbS8.readReg64 .rbp = aligned + 8192#64 →
      rbS8.readReg64 .rdi = aligned →
      rbS8.readReg64 .rsi = 4096#64 →
      rbS8.readReg64 .rdx = 0#64 →
      rbS8.readReg64 .rcx = 0x32#64 →
      rbS8.readReg64 .r9 = 0#64 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x1f2#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbS8 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full aligned ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x1c6#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbS0 ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full aligned ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0x1c6`: `cmp %rax, %rbp` (3B)
  have hc1c6 := allocMeta_noReloc (off := 0x1c6) (len := 3) (bs := [0x48#8, 0x39#8, 0xc5#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1c6 (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xc5#8])
    (lhs := .rbp) (rhs := .rax) (rb := rbS0) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1c6#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xc5#8].length =
      base + 0x1c9#64 by rw [BitVec.add_assoc]; rfl]
  have hzfS1 : (computeSub .Q64 (rbS0.readReg64 .rbp) (rbS0.readReg64 .rax) false rbS0.rflags.df).2.zf = true := by
    rw [computeSub_Q64_zf, hrbpS0, hraxS0]; exact beq_self_eq_true _
  have hdfS1 : (computeSub .Q64 (rbS0.readReg64 .rbp) (rbS0.readReg64 .rax) false rbS0.rflags.df).2.df = false := by
    rw [computeSub_df]; exact hwfS0.2.2.2.2.1
  generalize (computeSub .Q64 (rbS0.readReg64 .rbp) (rbS0.readReg64 .rax) false rbS0.rflags.df).2 = rfS1 at hzfS1 hdfS1 ⊢
  let rbS1 := rbS0.setRFlags rfS1
  -- `0x1c9`: `jne 0x115` (6B, NOT taken)
  have hc1c9 := allocMeta_noReloc (off := 0x1c9) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1c9 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8])
    (cc := .ne) (disp := BitVec.ofInt 64 (-186)) (rb := rbS1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc1cf : (if evalCond .ne rbS1.rflags = true then
      base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length + BitVec.ofInt 64 (-186)
    else base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length) =
    base + 0x1cf#64 := by
    rw [show evalCond .ne rbS1.rflags = !rfS1.zf from rfl, hzfS1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
  rw [hpc1cf]
  -- `0x1cf`: `xor %r9d, %r9d` (3B)
  have hc1cf := allocMeta_noReloc (off := 0x1cf) (len := 3) (bs := [0x45#8, 0x31#8, 0xc9#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1cf (step_xor_r32_self (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rbS1)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1cf#64 + BitVec.ofNat 64 [0x45#8, 0x31#8, 0xc9#8].length =
      base + 0x1d2#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbS2 => reaches_step_pure_elim fun hagS2 => ?_
  obtain ⟨hregsS2, _, _, hdfS2, _, _, _, _⟩ := agreeExcept_af_preserves hagS2
  -- `0x1d2`: `mov $0xffffffff, %r8d` (6B)
  have hc1d2 := allocMeta_noReloc (off := 0x1d2) (len := 6)
    (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1d2 (step_mov_r32_imm (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .r8) (imm := 0xffffffff#64) (rb := rbS2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1d2#64 + BitVec.ofNat 64 [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8].length =
      base + 0x1d8#64 by rw [BitVec.add_assoc]; rfl]
  let rbS3 := rbS2.writeReg64 .r8 (((0xffffffff#64 : BitVec 64).truncate 32).zeroExtend 64)
  -- `0x1d8`: `mov $0x32, %ecx` (5B)
  have hc1d8 := allocMeta_noReloc (off := 0x1d8) (len := 5) (bs := [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1d8 (step_mov_r32_imm (bs := [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rcx) (imm := 0x32#64) (rb := rbS3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1d8#64 + BitVec.ofNat 64 [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x1dd#64 by rw [BitVec.add_assoc]; rfl]
  let rbS4 := rbS3.writeReg64 .rcx (((0x32#64 : BitVec 64).truncate 32).zeroExtend 64)
  -- `0x1dd`: `xor %edx, %edx` (2B)
  have hc1dd := allocMeta_noReloc (off := 0x1dd) (len := 2) (bs := [0x31#8, 0xd2#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1dd (step_xor_r32_self (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rbS4)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1dd#64 + BitVec.ofNat 64 [0x31#8, 0xd2#8].length =
      base + 0x1df#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_step_exists_elim fun rbS5 => reaches_step_pure_elim fun hagS5 => ?_
  obtain ⟨hregsS5, _, _, hdfS5, _, _, _, _⟩ := agreeExcept_af_preserves hagS5
  -- `0x1df`: `mov BRK(%rip), %rdi` (7B, reloc `0x1e2`, addend `0x394`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1df) (relocOff := 0x1e2) (len := 7) (addend := 0x394)
    (pfx := [0x48#8, 0x8b#8, 0x3d#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨d0, d1, d2, d3, hc1df, ha1df⟩
  have hdec1df : X86.decode [0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3] =
      some (.mov .Q64 (.reg .rdi) (.mem (ripRelAddr d0 d1 d2 d3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs1df := step_mov_load64 (cfg := cfg) (pc := base + 0x1df#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
    (bs := [0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3]) (dst := .rdi) (rb := rbS5)
    (q := .full) (v := aligned) rfl (by simp) (by simp) hdec1df
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x1df#64 + 7#64 = base + BitVec.ofNat 64 (0x1df + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha1df]; rfl)
  refine step_bind (by simpa using hc1df) hs1df (by sep_perm) ?_
  rw [show base + 0x1df#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3] : List (BitVec 8)).length =
      base + 0x1e6#64 by rw [BitVec.add_assoc]; rfl]
  let rbS6 := rbS5.writeReg64 .rdi aligned
  -- `0x1e6`: `mov $0x1000, %esi` (5B)
  have hc1e6 := allocMeta_noReloc (off := 0x1e6) (len := 5) (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1e6 (step_mov_r32_imm (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    (dst := .rsi) (imm := 0x1000#64) (rb := rbS6) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1e6#64 + BitVec.ofNat 64 [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x1eb#64 by rw [BitVec.add_assoc]; rfl]
  let rbS7 := rbS6.writeReg64 .rsi (((0x1000#64 : BitVec 64).truncate 32).zeroExtend 64)
  -- `0x1eb`: `add $0x1000, %rbx` (7B)
  have hc1eb := allocMeta_noReloc (off := 0x1eb) (len := 7)
    (bs := [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1eb (step_addsub_r64_imm (bs := [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    (op := .add) (r := .rbx) (imm := 0x1000#64) (rb := rbS7) (Or.inl rfl)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1eb#64 + BitVec.ofNat 64 [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x1f2#64 by rw [BitVec.add_assoc]; rfl]
  have hregS7 : ∀ r, r ≠ .r9 → r ≠ .r8 → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .rsi →
      rbS7.readReg64 r = rbS0.readReg64 r := by
    intro r h1 h2 h3 h4 h5 h6
    dsimp only [rbS7, rbS6]; rw [readReg64_writeReg64_of_ne _ h6.symm, readReg64_writeReg64_of_ne _ h5.symm]
    change rbS5.regs.get r = _; rw [hregsS5, regs_setRFlags]
    change (rbS4.writeReg64 .rdx 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h4.symm]
    dsimp only [rbS4, rbS3]; rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm]
    change rbS2.regs.get r = _; rw [hregsS2, regs_setRFlags]
    change (rbS1.writeReg64 .r9 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h1.symm]
    dsimp only [rbS1]; exact readReg64_setRFlags _ _ _
  have hAddRbx : (if AluOp.add = AluOp.add then rbS7.readReg64 .rbx + 0x1000#64 else rbS7.readReg64 .rbx - 0x1000#64) =
      aligned + 4096#64 := by
    simp only [↓reduceIte]
    rw [hregS7 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrbxS0]
  rw [hAddRbx]
  have hdfS8 : (match AluOp.add with
      | .add => computeAdd .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df
      | _ => computeSub .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df).2.df = false := by
    change (computeAdd .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df).2.df = false
    rw [computeAdd_df]
    dsimp only [rbS7, rbS6]; change rbS5.rflags.df = false; rw [hdfS5]
    dsimp only [rbS4, rbS3]; change rbS2.rflags.df = false; rw [hdfS2]; exact hdfS1
  generalize (match AluOp.add with
      | .add => computeAdd .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df
      | _ => computeSub .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df).2 = rfS8 at hdfS8 ⊢
  let rbS8 := (rbS7.writeReg64 .rbx (aligned + 4096#64)).setRFlags rfS8
  have hwfS8 : AllocMetaRegsWf rb0 rbS8 :=
    ⟨by dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hregS7 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.1,
     by dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hregS7 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.2.1,
     by dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hregS7 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.2.2.1,
     by dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hregS7 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.2.2.2.1,
     hdfS8, hwfS0.2.2.2.2.2⟩
  have hrbxS8 : rbS8.readReg64 .rbx = aligned + 4096#64 := by
    dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
  have hrbpS8 : rbS8.readReg64 .rbp = aligned + 8192#64 := by
    dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hregS7 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrbpS0]
  have hrdiS8 : rbS8.readReg64 .rdi = aligned := by
    dsimp only [rbS8, rbS7, rbS6]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hrsiS8 : rbS8.readReg64 .rsi = 4096#64 := by
    dsimp only [rbS8, rbS7]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self]; rfl
  have hrdxS8 : rbS8.readReg64 .rdx = 0#64 := by
    dsimp only [rbS8, rbS7, rbS6]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
    change rbS5.regs.get .rdx = 0#64; rw [hregsS5, regs_setRFlags]; exact readReg64_writeReg64_self rbS4 .rdx 0#64
  have hrcxS8 : rbS8.readReg64 .rcx = 0x32#64 := by
    dsimp only [rbS8, rbS7, rbS6]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
    change rbS5.regs.get .rcx = _; rw [hregsS5, regs_setRFlags]
    change (rbS4.writeReg64 .rdx 0#64).readReg64 .rcx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rbS4]; rw [readReg64_writeReg64_self]; rfl
  have hr9S8 : rbS8.readReg64 .r9 = 0#64 := by
    dsimp only [rbS8, rbS7, rbS6]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
    change rbS5.regs.get .r9 = 0#64; rw [hregsS5, regs_setRFlags]
    change (rbS4.writeReg64 .rdx 0#64).readReg64 .r9 = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rbS4, rbS3]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
    change rbS2.regs.get .r9 = 0#64; rw [hregsS2, regs_setRFlags]; exact readReg64_writeReg64_self rbS1 .r9 0#64
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbS8 hwfS8 hrbxS8 hrbpS8 hrdiS8 hrsiS8 hrdxS8 hrcxS8 hr9S8)

/-- `0x1c6..0x1c9 -> 0x115`: after initial `SYS_brk` fails (`rbp ≠ rax`), branch to `0x115`. -/
private theorem allocMeta_brk_init_1c6_fail
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb0 rbF0 : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwfF0 : AllocMetaRegsWf rb0 rbF0)
    (hNe : rbF0.readReg64 .rbp ≠ rbF0.readReg64 .rax)
    (hCont : ∀ rbF1 : X86Regs,
      AllocMetaRegsWf rb0 rbF1 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x115#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbF1 ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x1c6#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbF0 ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  have hc1c6 := allocMeta_noReloc (off := 0x1c6) (len := 3) (bs := [0x48#8, 0x39#8, 0xc5#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1c6 (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xc5#8])
    (lhs := .rbp) (rhs := .rax) (rb := rbF0) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x1c6#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xc5#8].length =
      base + 0x1c9#64 by rw [BitVec.add_assoc]; rfl]
  have hzfF1 : (computeSub .Q64 (rbF0.readReg64 .rbp) (rbF0.readReg64 .rax) false rbF0.rflags.df).2.zf = false := by
    rw [computeSub_Q64_zf, beq_false_of_ne hNe]
  have hdfF1 : (computeSub .Q64 (rbF0.readReg64 .rbp) (rbF0.readReg64 .rax) false rbF0.rflags.df).2.df = false := by
    rw [computeSub_df]; exact hwfF0.2.2.2.2.1
  generalize (computeSub .Q64 (rbF0.readReg64 .rbp) (rbF0.readReg64 .rax) false rbF0.rflags.df).2 = rfF1 at hzfF1 hdfF1 ⊢
  let rbF1 := rbF0.setRFlags rfF1
  have hc1c9 := allocMeta_noReloc (off := 0x1c9) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc1c9 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8])
    (cc := .ne) (disp := BitVec.ofInt 64 (-186)) (rb := rbF1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc115 : (if evalCond .ne rbF1.rflags = true then
      base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length + BitVec.ofInt 64 (-186)
    else base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length) =
    base + 0x115#64 := by
    rw [show evalCond .ne rbF1.rflags = !rfF1.zf from rfl, hzfF1]
    simp only [Bool.not_false, ↓reduceIte]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [hpc115]
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbF1 (allocMetaRegsWf_setRFlags hwfF0 hdfF1))

/-- `0xfb..0x10a`: steady-state `brk` setup (`lea 0x1000(%rbx), %rbp; mov $0xc, %eax; mov %rbp, %rdi`). -/
private theorem allocMeta_brk_steady_0fb_to_10a
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {brkCur : BitVec 64} {rb0 rbE3 : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwfE3 : AllocMetaRegsWf rb0 rbE3) (hrbxE3 : rbE3.readReg64 .rbx = brkCur)
    (hCont : ∀ rbA3 : X86Regs,
      AllocMetaRegsWf rb0 rbA3 →
      rbA3.readReg64 .rax = 12#64 →
      rbA3.readReg64 .rdi = brkCur + 4096#64 →
      rbA3.readReg64 .rbp = brkCur + 4096#64 →
      rbA3.readReg64 .rbx = brkCur →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x10a#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbA3 ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0xfb#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbE3 ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  -- `0xfb`: `lea 0x1000(%rbx), %rbp` (7B)
  have hc0fb := allocMeta_noReloc (off := 0xfb) (len := 7)
    (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc0fb (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    (dst := .rbp) (ma := { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
    (rb := rbE3) rfl (by decide) (by decide) (by decide) rfl) (by sep_perm) ?_
  rw [show base + 0xfb#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x102#64 by rw [BitVec.add_assoc]; rfl]
  let rbA1 := rbE3.writeReg64 .rbp (evalAddrRegs (base + 0xfb#64) 7 rbE3
    { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
  have hrbpA1 : rbA1.readReg64 .rbp = brkCur + 4096#64 := by
    dsimp only [rbA1]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hrbxE3]
  -- `0x102`: `mov $0xc, %eax` (5B)
  have hc102 := allocMeta_noReloc (off := 0x102) (len := 5) (bs := [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc102 (step_mov_r32_imm (bs := [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rax) (imm := 0xc#64) (rb := rbA1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x102#64 + BitVec.ofNat 64 [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8].length =
      base + 0x107#64 by rw [BitVec.add_assoc]; rfl]
  let rbA2 := rbA1.writeReg64 .rax (((0xc#64 : BitVec 64).truncate 32).zeroExtend 64)
  -- `0x107`: `mov %rbp, %rdi` (3B)
  have hc107 := allocMeta_noReloc (off := 0x107) (len := 3) (bs := [0x48#8, 0x89#8, 0xef#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc107 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xef#8])
    (dst := .rdi) (src := .rbp) (rb := rbA2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x107#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xef#8].length =
      base + 0x10a#64 by rw [BitVec.add_assoc]; rfl]
  let rbA3 := rbA2.writeReg64 .rdi (rbA2.readReg64 .rbp)
  have hregA3 : ∀ r, r ≠ .rbp → r ≠ .rax → r ≠ .rdi → rbA3.readReg64 r = rbE3.readReg64 r := by
    intro r h1 h2 h3; dsimp only [rbA3, rbA2, rbA1]
    rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
        readReg64_writeReg64_of_ne _ h1.symm]
  have hwfA3 : AllocMetaRegsWf rb0 rbA3 :=
    ⟨by rw [hregA3 .rsp (by decide) (by decide) (by decide)]; exact hwfE3.1,
     by rw [hregA3 .r13 (by decide) (by decide) (by decide)]; exact hwfE3.2.1,
     by rw [hregA3 .r14 (by decide) (by decide) (by decide)]; exact hwfE3.2.2.1,
     by rw [hregA3 .r15 (by decide) (by decide) (by decide)]; exact hwfE3.2.2.2.1,
     hwfE3.2.2.2.2.1, hwfE3.2.2.2.2.2⟩
  have hraxA3 : rbA3.readReg64 .rax = 12#64 := by
    dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
  have hrdiA3 : rbA3.readReg64 .rdi = brkCur + 4096#64 := by
    dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hrbpA1]
  have hrbpA3 : rbA3.readReg64 .rbp = brkCur + 4096#64 := by
    dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbpA1]
  have hrbxA3 : rbA3.readReg64 .rbx = brkCur := by
    rw [hregA3 .rbx (by decide) (by decide) (by decide)]; exact hrbxE3
  exact X86.Reaches.mono_pre (by sep_perm) (hCont rbA3 hwfA3 hraxA3 hrdiA3 hrbpA3 hrbxA3)

/-- `0x10c..0x10f`: compare `rax` vs `rbp` after steady-state `SYS_brk`, branching to `0x1f7` (equal) or `0x115` (ne). -/
private theorem allocMeta_brk_steady_10c_branch
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb0 rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hwf : AllocMetaRegsWf rb0 rb)
    (hEq : ∀ rb1 : X86Regs,
      rb.readReg64 .rax = rb.readReg64 .rbp →
      AllocMetaRegsWf rb0 rb1 →
      rb1.readReg64 .rbx = rb.readReg64 .rbx →
      rb1.readReg64 .rbp = rb.readReg64 .rbp →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x1f7#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb1 ∗ F) post)
    (hNe : ∀ rb1 : X86Regs,
      rb.readReg64 .rax ≠ rb.readReg64 .rbp →
      AllocMetaRegsWf rb0 rb1 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x115#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb1 ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0x10c#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  have hc10c := allocMeta_noReloc (off := 0x10c) (len := 3) (bs := [0x48#8, 0x39#8, 0xe8#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc10c (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xe8#8])
    (lhs := .rax) (rhs := .rbp) (rb := rb) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  rw [show base + 0x10c#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xe8#8].length =
      base + 0x10f#64 by rw [BitVec.add_assoc]; rfl]
  have hzf : (computeSub .Q64 (rb.readReg64 .rax) (rb.readReg64 .rbp) false rb.rflags.df).2.zf =
      (rb.readReg64 .rax == rb.readReg64 .rbp) := computeSub_Q64_zf _ _ _
  have hdf : (computeSub .Q64 (rb.readReg64 .rax) (rb.readReg64 .rbp) false rb.rflags.df).2.df = false := by
    rw [computeSub_df]; exact hwf.2.2.2.2.1
  generalize (computeSub .Q64 (rb.readReg64 .rax) (rb.readReg64 .rbp) false rb.rflags.df).2 = rf at hzf hdf ⊢
  let rb1 := rb.setRFlags rf
  have hc10f := allocMeta_noReloc (off := 0x10f) (len := 6)
    (bs := [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc10f (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8])
    (cc := .e) (disp := 0xe2#64) (rb := rb1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hwf1 : AllocMetaRegsWf rb0 rb1 := allocMetaRegsWf_setRFlags hwf hdf
  by_cases he : rb.readReg64 .rax = rb.readReg64 .rbp
  · have hpc : (if evalCond .e rb1.rflags = true then
        base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length + 0xe2#64
      else base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length) =
      base + 0x1f7#64 := by
      rw [show evalCond .e rb1.rflags = rf.zf from rfl, hzf, he, beq_self_eq_true]
      simp only [↓reduceIte]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc]
    exact X86.Reaches.mono_pre (by sep_perm) (hEq rb1 he hwf1 rfl rfl)
  · have hpc : (if evalCond .e rb1.rflags = true then
        base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length + 0xe2#64
      else base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length) =
      base + 0x115#64 := by
      rw [show evalCond .e rb1.rflags = rf.zf from rfl, hzf, beq_false_of_ne he]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
    rw [hpc]
    exact X86.Reaches.mono_pre (by sep_perm) (hNe rb1 he hwf1)

/-- `0xd7..0xf5`: top-level slow-path dispatch (`avail_meta_areas != 0 -> 0x287`, `ctx.brk == -1 -> 0x12e`,
    `ctx.brk == 0 -> 0x194`, else `0xfb`). -/
private theorem allocMeta_brk_dispatch_d7
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)}
    {availMetaAreas : Nat} {ctxBrk : BitVec 64}
    {rb0 rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hAvLt : 0 < availMetaAreas → availMetaAreas < 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb)
    (hCached : 0 < availMetaAreas → ∀ rb0df : X86Regs,
      AllocMetaRegsWf rb0 rb0df →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x287#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb0df ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
           .full (BitVec.ofNat 64 availMetaAreas) ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full ctxBrk ∗ F) post)
    (hMmap : availMetaAreas = 0 → ctxBrk = -1#64 → ∀ rbE2 : X86Regs,
      AllocMetaRegsWf rb0 rbE2 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x12e#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbE2 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗ F) post)
    (hInit : availMetaAreas = 0 → ctxBrk = 0#64 → ∀ rbE3 : X86Regs,
      AllocMetaRegsWf rb0 rbE3 → rbE3.readReg64 .rbx = 0#64 →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0x194#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbE3 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full 0#64 ∗ F) post)
    (hSteady : availMetaAreas = 0 → ctxBrk ≠ 0#64 → ctxBrk ≠ -1#64 → ∀ rbE3 : X86Regs,
      AllocMetaRegsWf rb0 rbE3 → rbE3.readReg64 .rbx = ctxBrk →
      X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
        (pl.atomAddr malloc_alloc_metaAtomId + 0xfb#64)
        (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rbE3 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full ctxBrk ∗ F) post) :
    X86.Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩
      (pl.atomAddr malloc_alloc_metaAtomId + 0xd7#64)
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ∗ X86.regsOwn rb ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
         .full (BitVec.ofNat 64 availMetaAreas) ∗
       X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full ctxBrk ∗ F) post := by
  let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  -- `0xd7`: `cmpq $0, AVAIL_META_AREAS(%rip)` (8B, reloc `0xda`, addend `0x23`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xd7) (relocOff := 0xda) (len := 8) (addend := 0x23)
    (pfx := [0x48#8, 0x83#8, 0x3d#8]) (sfx := [0x00#8])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨a0, a1, a2, a3, hc0d7, ha0d7⟩
  have hdec0d7 : X86.decode [0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] =
      some (.alu .cmp .Q64 (.mem (ripRelAddr a0 a1 a2 a3)) (.imm 0#64), 8) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs0d7 := step_cmp_mem64_imm (cfg := cfg) (pc := base + 0xd7#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
    (imm := 0#64) (bs := [0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8]) (rb := rb)
    (q := .full) (v := BitVec.ofNat 64 availMetaAreas) rfl (by simp) (by simp) hdec0d7
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0xd7#64 + 8#64 = base + BitVec.ofNat 64 (0xd7 + 8) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha0d7]; rfl)
  refine step_bind (by simpa using hc0d7) hs0d7 (by sep_perm) ?_
  rw [show base + 0xd7#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] : List (BitVec 8)).length =
      base + 0xdf#64 by rw [BitVec.add_assoc]; rfl]
  have hzf0df : (computeSub .Q64 (BitVec.ofNat 64 availMetaAreas) 0#64 false rb.rflags.df).2.zf =
      (BitVec.ofNat 64 availMetaAreas == 0#64) := computeSub_Q64_zf _ _ _
  have hdf0df : (computeSub .Q64 (BitVec.ofNat 64 availMetaAreas) 0#64 false rb.rflags.df).2.df = false :=
    hwf.2.2.2.2.1
  generalize (computeSub .Q64 (BitVec.ofNat 64 availMetaAreas) 0#64 false rb.rflags.df).2 = rf0df at hzf0df hdf0df ⊢
  let rb0df := rb.setRFlags rf0df
  -- `0xdf`: `jne 0x287` (6B)
  have hc0df := allocMeta_noReloc (off := 0xdf) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc0df (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8])
    (cc := .ne) (disp := 0x1a2#64) (rb := rb0df) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hwf0df : AllocMetaRegsWf rb0 rb0df := allocMetaRegsWf_setRFlags hwf hdf0df
  by_cases hAvPos : 0 < availMetaAreas
  · have hAvNe0 : BitVec.ofNat 64 availMetaAreas ≠ 0#64 := by
      intro heq; have h := congrArg BitVec.toNat heq; have hlt := hAvLt hAvPos
      simp only [BitVec.toNat_ofNat] at h; rw [Nat.mod_eq_of_lt hlt] at h; omega
    have hpc287 : (if evalCond .ne rb0df.rflags = true then
        base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length + 0x1a2#64
      else base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length) =
      base + 0x287#64 := by
      rw [show evalCond .ne rb0df.rflags = !rf0df.zf from rfl, hzf0df, beq_false_of_ne hAvNe0]
      simp only [Bool.not_false, ↓reduceIte]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc287]
    exact X86.Reaches.mono_pre (by sep_perm) (hCached hAvPos rb0df hwf0df)
  · have hav0 : availMetaAreas = 0 := by omega
    have hpc0e5 : (if evalCond .ne rb0df.rflags = true then
        base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length + 0x1a2#64
      else base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length) =
      base + 0xe5#64 := by
      rw [show evalCond .ne rb0df.rflags = !rf0df.zf from rfl, hzf0df, hav0]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
    rw [hpc0e5]
    -- `0xe5`: `mov BRK(%rip), %rbx` (7B, reloc `0xe8`, addend `0x394`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xe5) (relocOff := 0xe8) (len := 7) (addend := 0x394)
      (pfx := [0x48#8, 0x8b#8, 0x1d#8]) (sfx := [])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
      ⟨b0, b1, b2, b3, hc0e5, ha0e5⟩
    have hdec0e5 : X86.decode [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] =
        some (.mov .Q64 (.reg .rbx) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs0e5 := step_mov_load64 (cfg := cfg) (pc := base + 0xe5#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
      (bs := [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3]) (dst := .rbx) (rb := rb0df)
      (q := .full) (v := ctxBrk) rfl (by simp) (by simp) hdec0e5
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0xe5#64 + 7#64 = base + BitVec.ofNat 64 (0xe5 + 7) := by rw [BitVec.add_assoc]; rfl
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha0e5]; rfl)
    refine step_bind (by simpa using hc0e5) hs0e5 (by sep_perm) ?_
    rw [show base + 0xe5#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] : List (BitVec 8)).length =
        base + 0xec#64 by rw [BitVec.add_assoc]; rfl]
    let rbE1 := rb0df.writeReg64 .rbx ctxBrk
    -- `0xec`: `cmp $-1, %rbx` (4B)
    have hc0ec := allocMeta_noReloc (off := 0xec) (len := 4) (bs := [0x48#8, 0x83#8, 0xfb#8, 0xff#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine step_bind hc0ec (step_cmp_r64_imm (bs := [0x48#8, 0x83#8, 0xfb#8, 0xff#8])
      (lhs := .rbx) (imm := 0xffffffffffffffff#64) (rb := rbE1) rfl (by decide) (by decide) (by decide))
      (by sep_perm) ?_
    rw [show base + 0xec#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xfb#8, 0xff#8].length =
        base + 0xf0#64 by rw [BitVec.add_assoc]; rfl]
    have hzf0f0 : (computeSub .Q64 (rbE1.readReg64 .rbx) 0xffffffffffffffff#64 false rbE1.rflags.df).2.zf =
        (ctxBrk == -1#64) := by
      rw [computeSub_Q64_zf]; dsimp only [rbE1]; rw [readReg64_writeReg64_self]; rfl
    have hdf0f0 : (computeSub .Q64 (rbE1.readReg64 .rbx) 0xffffffffffffffff#64 false rbE1.rflags.df).2.df = false :=
      hdf0df
    generalize (computeSub .Q64 (rbE1.readReg64 .rbx) 0xffffffffffffffff#64 false rbE1.rflags.df).2 = rf0f0 at hzf0f0 hdf0f0 ⊢
    let rbE2 := rbE1.setRFlags rf0f0
    have hwfE2 : AllocMetaRegsWf rb0 rbE2 :=
      ⟨by dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.1,
       by dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.2.1,
       by dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.2.2.1,
       by dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.2.2.2.1,
       hdf0f0, hwf.2.2.2.2.2⟩
    -- `0xf0`: `je 0x12e` (2B)
    have hc0f0 := allocMeta_noReloc (off := 0xf0) (len := 2) (bs := [0x74#8, 0x3c#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine step_bind hc0f0 (step_jcc_rel (bs := [0x74#8, 0x3c#8]) (cc := .e) (disp := 0x3c#64) (rb := rbE2)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    by_cases hBrkM1 : ctxBrk = -1#64
    · have hpc12e : (if evalCond .e rbE2.rflags = true then
          base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length + 0x3c#64
        else base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length) = base + 0x12e#64 := by
        rw [show evalCond .e rbE2.rflags = rf0f0.zf from rfl, hzf0f0, hBrkM1]
        simp only [beq_self_eq_true, ↓reduceIte]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc12e, hav0, hBrkM1]
      exact X86.Reaches.mono_pre (by sep_perm) (hMmap hav0 hBrkM1 rbE2 hwfE2)
    · have hpc0f2 : (if evalCond .e rbE2.rflags = true then
          base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length + 0x3c#64
        else base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length) = base + 0xf2#64 := by
        rw [show evalCond .e rbE2.rflags = rf0f0.zf from rfl, hzf0f0, beq_false_of_ne hBrkM1]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_assoc]; rfl
      rw [hpc0f2]
      -- `0xf2`: `test %rbx, %rbx` (3B)
      have hc0f2 := allocMeta_noReloc (off := 0xf2) (len := 3) (bs := [0x48#8, 0x85#8, 0xdb#8])
        hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine step_bind hc0f2 (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rbE2)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      rw [show base + 0xf2#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xdb#8].length =
          base + 0xf5#64 by rw [BitVec.add_assoc]; rfl]
      refine reaches_step_exists_elim fun rbE3 => reaches_step_pure_elim fun hagE3 => ?_
      obtain ⟨hregsE3, _, _, hdfE3, hzfE3, _, _, _⟩ := agreeExcept_af_preserves hagE3
      have hrbxE2 : rbE2.readReg64 .rbx = ctxBrk := by
        dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
      have hzfE3_eq : rbE3.rflags.zf = (ctxBrk == 0#64) := by
        rw [hzfE3]; change (computeLogicFlags .Q64 (rbE2.readReg64 .rbx) rbE2.rflags.df).1.zf = _
        rw [computeLogicFlags_Q64_zf, hrbxE2]
      have hrbxE3 : rbE3.readReg64 .rbx = ctxBrk := by
        change rbE3.regs.get .rbx = _; rw [hregsE3, regs_setRFlags]; exact hrbxE2
      have hwfE3 : AllocMetaRegsWf rb0 rbE3 :=
        ⟨by change rbE3.regs.get .rsp = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.1,
         by change rbE3.regs.get .r13 = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.2.1,
         by change rbE3.regs.get .r14 = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.2.2.1,
         by change rbE3.regs.get .r15 = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.2.2.2.1,
         by rw [hdfE3]; exact hdf0f0, hwf.2.2.2.2.2⟩
      -- `0xf5`: `je 0x194` (6B)
      have hc0f5 := allocMeta_noReloc (off := 0xf5) (len := 6)
        (bs := [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8])
        hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine step_bind hc0f5 (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8])
        (cc := .e) (disp := 0x99#64) (rb := rbE3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      by_cases hBrk0 : ctxBrk = 0#64
      · have hpc194 : (if evalCond .e rbE3.rflags = true then
            base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length + 0x99#64
          else base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length) =
          base + 0x194#64 := by
          dsimp only [evalCond]; simp only [hzfE3_eq, hBrk0, beq_self_eq_true, ↓reduceIte]
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hpc194, hav0, hBrk0]
        rw [hBrk0] at hrbxE3
        exact X86.Reaches.mono_pre (by sep_perm) (hInit hav0 hBrk0 rbE3 hwfE3 hrbxE3)
      · have hpc0fb : (if evalCond .e rbE3.rflags = true then
            base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length + 0x99#64
          else base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length) =
          base + 0xfb#64 := by
          dsimp only [evalCond]; simp only [hzfE3_eq, beq_false_of_ne hBrk0, Bool.false_eq_true, ↓reduceIte]
          rw [BitVec.add_assoc]; rfl
        rw [hpc0fb, hav0]
        exact X86.Reaches.mono_pre (by sep_perm) (hSteady hav0 hBrk0 hBrkM1 rbE3 hwfE3 hrbxE3)

/-! ## 3. Slow Path `SYS_brk` & Fallback Dispatch (`0xd7..0x12d`, `0x194..0x209`) -/

public theorem allocMeta_slow_d7_cont
    (hCached287 : AllocMetaCached287Type)
    (hLink29f : AllocMetaLink29fType)
    (hMmap12e : AllocMetaMmap12eType)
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
    (hPhys8 : 8192 ≤ physAvail) (hSlots2 : 2 ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0xd7#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hInvF := inv_allocMeta_facts hInv
  have hAvLt : 0 < st.availMetaAreas → st.availMetaAreas < 2 ^ 64 := fun hpos => by
    have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hlim := hAvLim0 hpos; omega
  -- Shared opaque rest of heap (everything except `codeAt`, `regsOwn`, `AVAIL_META_AREAS`, `BRK`, `brkOwn`, `SlabPool`, `ctxCallee`, `SavedFrame`, `protNone`)
  let FctxRest : X86.SepProp :=
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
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
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing
  let Ftop : X86.SepProp :=
    ctxCallee ∗
    AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
      (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
    (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp) ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail ∗
    FctxRest
  -- Shared `0x115` failure closure -> `hMmap12e`
  have hFail115 : st.availMetaAreas = 0 → ∀ (rbF : X86Regs) (curCtxBrk : BitVec 64),
      AllocMetaRegsWf rb0 rbF →
      X86.Reaches cfg (base + 0x115#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbF ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full curCtxBrk ∗
         ctxCallee ∗
         AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
           (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
         X86.brkOwn st.brkStart st.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail ∗
         FctxRest)
        (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
    intro hav0 rbF curCtxBrk hwfF
    refine allocMeta_brk_fail_115_steps hPl hLh hreal hwfF fun rbF1 hwfF1 => ?_
    let stM : Pure.MallocngState := { st with ctxBrk := -1#64 }
    have hMmap := hMmap12e (retAddr := retAddr) (st := stM) hPl hLh hMetaVma hSpecs hreal
      hcap128 hcap264 hspAlign0 (by omega) hSlots2 (inv_set_ctxBrk_neg1 hInv) hVa hCap0 hBrkLim0
      hinit hring havc0 hav0 hwfF1
    refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) hMmap
    dsimp only [stM, FctxRest, ctxAddr, freeMetaHead, activeRingHead]; sep_perm
  -- Shared `0x1f7` success closure -> `hLink29f`
  have hSucc1f7 : st.availMetaAreas = 0 →
      ∀ (rbS : X86Regs) (p curCtxBrk newBrk : BitVec 64) (physRem slotsRem : Nat),
        AllocMetaRegsWf rb0 rbS → rbS.readReg64 .rbx = p → rbS.readReg64 .rbp = newBrk →
        physRem = physAvail - 4096 → slotsAvail - 2 ≤ slotsRem → slotsRem ≤ slotsAvail →
        p.toNat % 4096 = 0 → Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat → p.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat →
        st.brkStart.toNat ≤ newBrk.toNat →
        newBrk.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1) →
        newBrk.toNat ≤ X86_USER_VA_LIMIT.toNat → newBrk ≠ 0#64 → newBrk ≠ -1#64 → newBrk.toNat % 4096 = 0 →
        X86.Reaches cfg (base + 0x1f7#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbS ∗
           X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full curCtxBrk ∗
           X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
           ctxCallee ∗
           AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
             (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
           X86.ptsToUninit p 4096 ∗
           X86.brkOwn st.brkStart newBrk ∗
           SlabPool x86VmResources vg physRem slotsRem ∗
           FctxRest)
          (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
    intro hav0 rbS p curCtxBrk newBrk physRem slotsRem hwfS hrbxS hrbpS hPhysRemEq hSlotsRemLo hSlotsRemHi
      hpPg hpMin hpLim hBrkGe hBrkLe hBrkX86 hBrkNe0 hBrkNeM1 hBrkPg
    refine allocMeta_brk_succ_1f7_steps hPl hLh hreal hrbpS ?_
    have hShLb : 0 < st.metaAllocShift →
        2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤ Pure.mprotectMetaCount st.metaAreas + 0 := by
      intro hpos; have := (inv_extra_facts hInv).2.2.2.2 hpos; rw [hav0] at this; exact this
    refine X86.Reaches.mono_pre ?_
      (hLink29f (fromMmap := false) (physRem := physRem) (slotsRem := slotsRem)
        (newAvailAreas := 0) (newShift := st.metaAllocShift)
        (newCtxBrk := newBrk) (newBrkCur := newBrk) (p := p) (oldAvailBrk := st.availMetaAreaBrk)
        hPl hLh hreal (by omega) hcap264 (by omega) hPhysRemEq hSlotsRemLo hSlotsRemHi
        hInv hVa hCap0 hBrkLim0 hinit hring havc0 hpPg hpMin (by omega) hInvF.2.1
        hBrkGe hBrkLe hBrkX86 (fun h0 => absurd h0 hBrkNe0)
        (fun _ => ⟨rfl, hBrkPg⟩) hShLb hwfS hrbxS)
    simp only [Nat.lt_irrefl, ↓reduceIte]
    dsimp only [FctxRest, ctxAddr]
    refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) (X86.sepConj_elim_right _ _)
  -- Unpack `UnlockedHeapInv ∗ AllocatorExtraInv` once and dispatch at `0xd7`
  unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas →
            st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  refine X86.Reaches.mono_pre (by dsimp only [Ftop, FctxRest, ctxAddr]; sep_perm)
    (allocMeta_brk_dispatch_d7 (availMetaAreas := st.availMetaAreas) (ctxBrk := st.ctxBrk) (F := Ftop)
      hPl hLh hreal hAvLt hwf ?_ ?_ ?_ ?_)
  · -- Branch 1: cached `avail_meta_areas > 0` -> `hCached287`
    intro hAvPos rb0df hwf0df
    refine X86.Reaches.mono_pre ?_
      (hCached287 hPl hLh hSpecs hreal hcap128 hcap264 hspAlign0 (by omega)
        hInv hVa hCap0 hAvLim0 hBrkLim0 hinit hring havc0 hAvPos hwf0df)
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
          (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
            (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap0, hAvLim0, hBrkLim0⟩))))))))
    dsimp only [Ftop, FctxRest, ctxAddr]; sep_perm
  · -- Branch 2: `ctx.brk = -1` -> `hMmap12e`
    intro hav0 hBrkM1 rbE2 hwfE2
    refine X86.Reaches.mono_pre ?_
      (hMmap12e hPl hLh hMetaVma hSpecs hreal hcap128 hcap264 hspAlign0 (by omega) hSlots2
        hInv hVa hCap0 hBrkLim0 hinit hring havc0 hav0 hwfE2)
    dsimp only [Ftop, FctxRest, ctxAddr]
    simp only [show ¬(0 < st.availMetaAreas) by omega, ↓reduceIte]; sep_perm
  · -- Branch 3: initial `ctx.brk = 0` (`0x194..0x1f7`)
    intro hav0 hBrk0 rbE3 hwfE3 hrbxE3
    obtain ⟨_, _, hBrkEqStart⟩ := hInvF.2.2.2.2.2.2.1 hBrk0
    have hBrkCurPureLim : st.brkCur.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
      have := hInvF.2.2.2.2.2.1; rw [hBrkEqStart]
      have h2 : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
      omega
    let Finit : X86.SepProp :=
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
      ctxCallee ∗
      AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
        (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
      SlabPool x86VmResources vg physAvail slotsAvail ∗
      FctxRest
    refine X86.Reaches.mono_pre (by
        dsimp only [Ftop, Finit]; simp only [show ¬(0 < st.availMetaAreas) by omega, ↓reduceIte]; sep_perm)
      (allocMeta_brk_init_194_to_1c4 (brkStart := st.brkStart) (brkCur := st.brkCur) (F := Finit)
        hPl hLh hreal hBrkCurPureLim hwfE3 hrbxE3 fun rbB11 hwfB11 hraxB11 hrdiB11 hrbpB11 hrbxB11 => ?_)
    let aligned := BitVec.ofNat 64 (AsmCore.pageAlignUp st.brkCur.toNat)
    have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hAlToNat : aligned.toNat = AsmCore.pageAlignUp st.brkCur.toNat := by
      have : AsmCore.pageAlignUp st.brkCur.toNat ≤ st.brkCur.toNat + 4095 := by
        unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
      have := hBrkLim0; rw [← hBrkEqStart] at this
      dsimp only [aligned]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hAlPg : aligned.toNat % 4096 = 0 := by rw [hAlToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hAlGe : st.brkCur.toNat ≤ aligned.toNat := by rw [hAlToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hAlLe : aligned.toNat ≤ st.brkStart.toNat + 4095 := by
      rw [hAlToNat, hBrkEqStart]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hNewToNat : (aligned + 8192#64).toNat = aligned.toNat + 8192 := by
      have h8k : (8192#64 : BitVec 64).toNat = 8192 := rfl
      rw [BitVec.toNat_add, h8k, Nat.mod_eq_of_lt (by omega)]
    have hNewPg : AsmCore.pageAlignUp (aligned + 8192#64).toNat = aligned.toNat + 8192 := by
      rw [hNewToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hGrowEq : AsmCore.pageAlignUp (aligned + 8192#64).toNat - AsmCore.pageAlignUp st.brkCur.toNat = 8192 := by
      rw [hNewPg, ← hAlToNat]; omega
    have hNewNe0 : aligned + 8192#64 ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0; rw [hNewToNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hNewNeM1 : aligned + 8192#64 ≠ -1#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      have hff : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      rw [hNewToNat, hff] at this; omega
    have hNewNeCur : aligned + 8192#64 ≠ st.brkCur := by
      intro h0; have := congrArg BitVec.toNat h0; rw [hNewToNat] at this; omega
    -- `0x1c4`: `syscall` (`SYS_brk(aligned + 8192)`)
    have hrdiB11' : rbB11.regs.get .rdi = aligned + 8192#64 := hrdiB11
    have hc1c4 := allocMeta_noReloc (off := 0x1c4) (len := 2) (bs := [0x0f#8, 0x05#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hs1c4 := X86.Reaches.step_syscall_brk_grow_at vg (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := base + 0x1c4#64) (rb := rbB11) (brkStart := st.brkStart) (curBrk := st.brkCur)
      hraxB11 (by rw [hrdiB11']; exact hNewNe0)
      (by rw [hrdiB11', BitVec.ult, decide_eq_false_iff_not]; omega)
      (by rw [hrdiB11', hNewPg, ← hAlToNat]; omega)
      (by rw [hrdiB11', hGrowEq]; have : 8192 ≤ vg.maxVmaBytes := (by cases vg <;> decide); omega)
    dsimp only at hs1c4
    have hGrowBytes : AsmCore.pageAlignUp (rbB11.regs.get .rdi).toNat - AsmCore.pageAlignUp st.brkCur.toNat = 8192 := by
      rw [hrdiB11']; exact hGrowEq
    rw [hGrowBytes] at hs1c4
    refine step_bind hc1c4 hs1c4
      (by
        dsimp only [Finit]
        refine X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
        exact X86.Entails.trans (X86.sepConj_mono_left _ (slabPool_split hPhys8 hSlots2)) (by sep_perm)) ?_
    rw [show base + 0x1c4#64 + 2#64 = base + 0x1c6#64 by rw [BitVec.add_assoc]; rfl]
    rw [X86.sepOr_sepConj_left, X86.sepOr_sepConj_right]
    refine reaches_or_elim ?_ ?_
    · -- `SYS_brk` succeeded -> `0x1c6..0x1f2` -> `call __mmap` -> `hSucc1f7`
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbB11 (rbB11.regs.get .rdi) ∗ _)) ?_
      refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
      let rbS0 := X86.Reaches.afterSyscallRegs rbB11 rcx' r11' (rbB11.regs.get .rdi)
      obtain ⟨hwfS0, hraxS0, hrbxS0, hrbpS0, _, _⟩ :=
        allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := rbB11.regs.get .rdi) hwfB11
      have hraxS0 : rbS0.readReg64 .rax = aligned + 8192#64 := hraxS0.trans hrdiB11'
      rw [hrbpB11] at hrbpS0; rw [hrbxB11] at hrbxS0
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rbS0 ∗
                X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full aligned ∗ _))
        (allocMeta_brk_init_1c6_to_1f2 (aligned := aligned) hPl hLh hreal hwfS0 hraxS0 hrbpS0 hrbxS0
          fun rbS8 hwfS8 hrbxS8 hrbpS8 hrdiS8 hrsiS8 hrdxS8 hrcxS8 hr9S8 => ?_)
      -- `0x1f2`: `call __mmap(aligned, 4096, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED, -1, 0)`
      rcases allocMeta_reloc_call hreal (off := 0x1f2) (relocOff := 0x1f3) (symName := "__mmap")
        hLh.ndef_mmap (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) with
        ⟨m0, m1, m2, m3, hc1f2, htgt1f2⟩
      rw [hPl.sym_mmap_alias] at htgt1f2
      have hspAlignCall : rspAlignedEntry (rbS8.readReg64 .rsp - 8#64) := by
        rw [hwfS8.1]; exact rspAlignedEntry_sub48 hspAlign0
      let rbCall := rbS8.writeReg64 .rsp (rbS8.readReg64 .rsp - 8#64)
      have hArgsFixed :
          (mmapFixedProtNoneFnSpec aligned 4096 (X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096) 4096).spec.pre
            (readCallConvArgs sysv6Cc rbCall) =
          (⌜aligned = aligned ∧ (4096#64 : BitVec 64).toNat = 4096 ∧ 0 < 4096 ∧
            aligned.toNat % AsmCore.PAGE_SIZE = 0 ∧ AsmCore.MMAP_MIN_ADDR ≤ aligned.toNat ∧
            aligned.toNat + AsmCore.pageAlignUp 4096 ≤ X86_USER_VA_LIMIT.toNat ∧
            (0#64 : BitVec 64).truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∧
            (0x32#64 : BitVec 64).truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED.truncate 32 ∧
            (0#64 : BitVec 64) = 0#64⌝ ∗
            (X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096)) := by
        have hArgsEq : readCallConvArgs sysv6Cc rbCall =
            [.int .w64 (rbCall.readReg64 .rdi), .int .w64 (rbCall.readReg64 .rsi),
             .int .w64 (rbCall.readReg64 .rdx), .int .w64 (rbCall.readReg64 .rcx),
             .int .w64 (rbCall.readReg64 .r8), .int .w64 (rbCall.readReg64 .r9)] :=
          readCallConvArgs_sysv6 _
        rw [hArgsEq]; dsimp only [mmapFixedProtNoneFnSpec]
        have hrdi : rbCall.readReg64 .rdi = aligned := by dsimp only [rbCall]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrdiS8
        have hrsi : rbCall.readReg64 .rsi = 4096#64 := by dsimp only [rbCall]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrsiS8
        have hrdx : rbCall.readReg64 .rdx = 0#64 := by dsimp only [rbCall]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrdxS8
        have hrcx : rbCall.readReg64 .rcx = 0x32#64 := by dsimp only [rbCall]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrcxS8
        have hr9 : rbCall.readReg64 .r9 = 0#64 := by dsimp only [rbCall]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hr9S8
        rw [hrdi, hrsi, hrdx, hrcx, hr9]
      let Fmfix : X86.SepProp :=
        X86.codeAt base slice ∗
        X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.ptsToUninit (aligned + 4096#64) 4096 ∗
        X86.anonRange (aligned + 4096#64) 4096 ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full aligned ∗
        X86.brkOwn st.brkStart (aligned + 8192#64) ∗
        SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2) ∗
        FctxRest
      have hBrkOwnEq : X86.brkOwn st.brkStart (rbB11.regs.get .rdi) =
          X86.brkOwn st.brkStart (aligned + 8192#64) := by
        change X86.brkOwn st.brkStart (rbB11.readReg64 .rdi) = _; rw [hrdiB11]
      refine X86.Reaches.mono_pre (by
          refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.extract_pers hc1f2)) ?_
          unfold AllocMetaSavedFrame
          have hsb : X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) =
              X86.stackBytes (rbS8.readReg64 .rsp) (cap - 40) := by rw [hwfS8.1]
          dsimp only [rbCall] at hArgsFixed
          rw [hsb, hBrkOwnEq, hArgsFixed]
          have hP8k : X86.ptsToUninit aligned 8192 =
              (X86.ptsToUninit aligned 4096 ∗ X86.ptsToUninit (aligned + 4096#64) 4096) :=
            X86.ptsToUninit_add (addr := aligned) (n := 4096) (m := 4096) (by decide)
          have hA8k : X86.anonRange aligned 8192 =
              (X86.anonRange aligned 4096 ∗ X86.anonRange (aligned + 4096#64) 4096) :=
            X86.anonRange_add (addr := aligned) (n := 4096) (m := 4096) (by decide)
          dsimp only [aligned] at hP8k hA8k; rw [hP8k, hA8k]
          have hAlign4096 : AsmCore.pageAlignUp 4096 = 4096 := by decide
          have hMmapMin : AsmCore.MMAP_MIN_ADDR ≤ aligned.toNat := by
            have := hInvF.2.2.2.1; unfold AsmCore.MMAP_MIN_ADDR; unfold Pure.PURE_MMAP_MIN_ADDR at this; omega
          refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left
                ⟨rfl, by decide, by decide, hAlPg, hMmapMin, by rw [hAlign4096]; omega,
                 by decide, by decide, rfl⟩ X86.Entails.rfl))))))
          dsimp only [Fmfix, rbCall]; sep_perm)
        (step_call_sysv6 (cfg := cfg) (pc := base + 0x1f2#64) (target := pl.symAddr "mmap")
          (b0 := m0) (b1 := m1) (b2 := m2) (b3 := m3) (ctx := ctxCallee) (F := Fmfix)
          (rb := rbS8) (cap := cap - 40)
          (spec := mmapFixedProtNoneFnSpec aligned 4096 (X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096) 4096)
          rfl rfl rfl rfl htgt1f2 (by omega) (by omega) hspAlignCall hwfS8.2.2.2.2.1
          (by dsimp only [mmapFixedProtNoneFnSpec]; omega) (hSpecs.hMmapFixed aligned)
          fun rbOut hPres => ?_)
      rw [show base + 0x1f2#64 + 5#64 = base + 0x1f7#64 by rw [BitVec.add_assoc]; rfl]
      obtain ⟨hwfOut, hrbxOut, hrbpOut, _⟩ := allocMetaRegsWf_after_sysv6 hwfS8 hPres
      rw [hrbxS8] at hrbxOut; rw [hrbpS8] at hrbpOut
      have hpToNat : (aligned + 4096#64).toNat = aligned.toNat + 4096 := by
        have h4k : (4096#64 : BitVec 64).toNat = 4096 := rfl
        rw [BitVec.toNat_add, h4k, Nat.mod_eq_of_lt (by omega)]
      have hPoolRefund4k :
          (X86.physMemOwn 4096 ∗ SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ⊢
            SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2) := by
        unfold SlabPool VaSlots x86VmResources; dsimp only
        rw [X86.sepExists_sepConj_right]; refine X86.sepExists_elim fun pe => ?_
        rw [X86.sepExists_sepConj_right]; refine X86.sepExists_elim fun se => ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
        have hp : physAvail - 4096 + pe = 4096 + (physAvail - 8192 + pe) := by omega
        rw [hp]; simp only [X86.physMemOwn_add]; sep_perm
      refine X86.Reaches.mono_pre ?_
        (hSucc1f7 hav0 rbOut (aligned + 4096#64) aligned (aligned + 8192#64) (physAvail - 4096) (slotsAvail - 2)
          hwfOut hrbxOut hrbpOut rfl (Nat.le_refl _) (by omega)
          (by rw [hpToNat]; omega) (by have := hInvF.2.2.2.1; rw [hpToNat]; omega)
          (by rw [hpToNat]; omega) (by rw [hNewToNat]; omega) (by rw [hNewToNat]; omega)
          (by rw [hNewToNat]; omega) hNewNe0 hNewNeM1 (by rw [hNewToNat]; omega))
      dsimp only [Fmfix, mmapFixedProtNoneFnSpec]; unfold AllocMetaSavedFrame; rw [hwfS8.1]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((⌜readCallConvRets sysv6Cc rbOut = [.int .w64 aligned]⌝ ∗
              X86.protNoneRange aligned (AsmCore.pageAlignUp 4096) ∗
              X86.anonRange aligned (AsmCore.pageAlignUp 4096) ∗
              X86.anonRange (aligned + 4096#64) 4096) ∗
             ((X86.physMemOwn 4096 ∗
               SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ∗ _))) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hPoolRefund4k) (by sep_perm)
    · -- `SYS_brk` failed -> `0x1c6 -> 0x115` -> `hFail115`
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbB11 st.brkCur ∗ _)) ?_
      refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
      let rbF0 := X86.Reaches.afterSyscallRegs rbB11 rcx' r11' st.brkCur
      obtain ⟨hwfF0, hraxF0, _, hrbpF0, _, _⟩ :=
        allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := st.brkCur) hwfB11
      rw [hrbpB11] at hrbpF0
      refine allocMeta_brk_init_1c6_fail hreal hwfF0 (by rw [hrbpF0, hraxF0]; exact hNewNeCur)
        fun rbF1 hwfF1 => ?_
      refine X86.Reaches.mono_pre ?_ (hFail115 hav0 rbF1 aligned hwfF1)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.physMemOwn 8192 ∗ X86.vaSlotsAt vg 2 ∗
              SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ (slabPool_join hPhys8 hSlots2)) (by sep_perm))
  · -- Branch 4: steady-state `ctx.brk ≠ 0 ∧ ≠ -1` (`0xfb..0x115`)
    intro hav0 hBrk0 hBrkM1 rbE3 hwfE3 hrbxE3
    obtain ⟨hBrkEqCur, hBrkPg⟩ := hInvF.2.2.2.2.2.2.2.1 ⟨hBrk0, hBrkM1⟩
    rw [hBrkEqCur] at hrbxE3
    refine X86.Reaches.mono_pre (by
        dsimp only [Ftop]; simp only [show ¬(0 < st.availMetaAreas) by omega, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rbE3 ∗ _))
      (allocMeta_brk_steady_0fb_to_10a (brkCur := st.brkCur) hreal hwfE3 hrbxE3
        fun rbA3 hwfA3 hraxA3 hrdiA3 hrbpA3 hrbxA3 => ?_)
    have hBrkPg' : st.brkCur.toNat % 4096 = 0 := by rw [← hBrkEqCur]; exact hBrkPg
    have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hBrkBound : st.brkCur.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat := by
      have := hInvF.2.2.2.2.2.1; omega
    have hNewToNat : (st.brkCur + 4096#64).toNat = st.brkCur.toNat + 4096 := by
      have h4k : (4096#64 : BitVec 64).toNat = 4096 := rfl
      rw [BitVec.toNat_add, h4k, Nat.mod_eq_of_lt (by omega)]
    have hOldPg : AsmCore.pageAlignUp st.brkCur.toNat = st.brkCur.toNat := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hNewPg : AsmCore.pageAlignUp (st.brkCur + 4096#64).toNat = st.brkCur.toNat + 4096 := by
      rw [hNewToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hNewNe0 : st.brkCur + 4096#64 ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0; rw [hNewToNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hNewNeM1 : st.brkCur + 4096#64 ≠ -1#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      have hff : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      rw [hNewToNat, hff] at this; omega
    have hNewNeCur : st.brkCur ≠ st.brkCur + 4096#64 := by
      intro h0; have := congrArg BitVec.toNat h0; rw [hNewToNat] at this; omega
    -- `0x10a`: `syscall` (`SYS_brk(st.brkCur + 4096)`)
    have hrdiA3' : rbA3.regs.get .rdi = st.brkCur + 4096#64 := hrdiA3
    have hc10a := allocMeta_noReloc (off := 0x10a) (len := 2) (bs := [0x0f#8, 0x05#8])
      hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hs10a := X86.Reaches.step_syscall_brk_grow_at vg (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := base + 0x10a#64) (rb := rbA3) (brkStart := st.brkStart) (curBrk := st.brkCur)
      hraxA3 (by rw [hrdiA3']; exact hNewNe0)
      (by rw [hrdiA3', BitVec.ult, decide_eq_false_iff_not]; have := hInvF.2.2.2.2.1; omega)
      (by rw [hrdiA3', hOldPg, hNewPg]; omega)
      (by rw [hrdiA3', hOldPg, hNewPg]; have : 4096 ≤ vg.maxVmaBytes := (by cases vg <;> decide); omega)
    dsimp only at hs10a
    have hGrow4k : AsmCore.pageAlignUp (rbA3.regs.get .rdi).toNat - AsmCore.pageAlignUp st.brkCur.toNat = 4096 := by
      rw [hrdiA3', hOldPg, hNewPg]; omega
    rw [hGrow4k, hOldPg, BitVec.ofNat_toNat] at hs10a
    have hPhys4 : 4096 ≤ physAvail := by omega
    refine step_bind hc10a hs10a
      (X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ (slabPool_split hPhys4 hSlots2)) (by sep_perm))) ?_
    rw [show base + 0x10a#64 + 2#64 = base + 0x10c#64 by rw [BitVec.add_assoc]; rfl]
    rw [X86.sepOr_sepConj_left, X86.sepOr_sepConj_right]
    refine reaches_or_elim ?_ ?_
    · -- `SYS_brk` succeeded -> `0x10c -> 0x1f7` -> `hSucc1f7`
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbA3 (rbA3.regs.get .rdi) ∗ _)) ?_
      refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
      let rbS0 := X86.Reaches.afterSyscallRegs rbA3 rcx' r11' (rbA3.regs.get .rdi)
      obtain ⟨hwfS0, hraxS0, hrbxS0, hrbpS0, _, _⟩ :=
        allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := rbA3.regs.get .rdi) hwfA3
      have hraxS0 : rbS0.readReg64 .rax = st.brkCur + 4096#64 := hraxS0.trans hrdiA3
      rw [hrbpA3] at hrbpS0; rw [hrbxA3] at hrbxS0
      refine allocMeta_brk_steady_10c_branch hreal hwfS0
        (fun rbS1 _ hwfS1 hrbxS1 hrbpS1 => ?_)
        (fun _ hne _ => absurd (hraxS0.trans hrbpS0.symm) hne)
      rw [hrbxS0] at hrbxS1; rw [hrbpS0] at hrbpS1
      have hBrkOwnEq : X86.brkOwn st.brkStart (rbA3.regs.get .rdi) =
          X86.brkOwn st.brkStart (st.brkCur + 4096#64) := by
        change X86.brkOwn st.brkStart (rbA3.readReg64 .rdi) = _; rw [hrdiA3]
      refine X86.Reaches.mono_pre ?_
        (hSucc1f7 hav0 rbS1 st.brkCur st.ctxBrk (st.brkCur + 4096#64) (physAvail - 4096) (slotsAvail - 2)
          hwfS1 hrbxS1 hrbpS1 rfl (Nat.le_refl _) (by omega) hBrkPg'
          (by have := hInvF.2.2.2.1; have := hInvF.2.2.2.2.1; omega) hBrkBound
          (by rw [hNewToNat]; have := hInvF.2.2.2.2.1; omega)
          (by rw [hNewToNat]; have := hInvF.2.2.2.2.2.1; omega)
          (by rw [hNewToNat]; omega) hNewNe0 hNewNeM1 (by rw [hNewToNat]; omega))
      rw [hBrkOwnEq]; simp only [BitVec.setWidth_eq]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.anonRange st.brkCur 4096 ∗ _))
        (X86.sepConj_elim_right _ _)
    · -- `SYS_brk` failed -> `0x10c -> 0x115` -> `hFail115`
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbA3 st.brkCur ∗ _)) ?_
      refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
      let rbF0 := X86.Reaches.afterSyscallRegs rbA3 rcx' r11' st.brkCur
      obtain ⟨hwfF0, hraxF0, _, hrbpF0, _, _⟩ :=
        allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := st.brkCur) hwfA3
      rw [hrbpA3] at hrbpF0
      refine allocMeta_brk_steady_10c_branch hreal hwfF0
        (fun _ heq _ _ _ => absurd (hraxF0.symm.trans (heq.trans hrbpF0)) hNewNeCur)
        (fun rbF1 _ hwfF1 => ?_)
      refine X86.Reaches.mono_pre ?_ (hFail115 hav0 rbF1 st.ctxBrk hwfF1)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.physMemOwn 4096 ∗ X86.vaSlotsAt vg 2 ∗
              SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ (slabPool_join hPhys4 hSlots2)) (by sep_perm))

end VerifiedLibraries.MallocngX86.AllocMeta
