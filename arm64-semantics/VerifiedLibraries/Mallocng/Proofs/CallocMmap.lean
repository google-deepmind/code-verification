/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Calloc

/-!
# Verification of Individual-`mmap` (`sc = 63`) `calloc` (`VerifiedLibraries.Mallocng.Proofs.CallocMmap`)

Verifies `callocAtom` (`⟨"mallocng_calloc", 4⟩`, exporting `"calloc"`) with strong
`malloc_allzeropAtom` on the individual-`mmap` (`sc = 63`) allocation range
`Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg` (`total ≥ 131,052`):
1. `0x00 .. 0x20`: overflow-checked multiplication (`step_calloc_prologue_00_to_20`),
2. `0x20: bl malloc`: zero-preserving `sc = 63` `malloc` (`libc_malloc_impl_mmap_zero_id_open_ok_at`),
   returning a freshly `mmap`-ed zero-filled buffer `ptsTo ptr .full (List.replicate total 0#8)`,
3. `0x24 .. 0x34`: non-null check and `__malloc_replaced == 0#32` branch to `0xac`,
4. `0xac: bl __malloc_allzerop`: strong `malloc_allzeropAtom` observes `newG.sc = Pure.MMAP_SC`
   and returns `1#64` (`mmap63OpenStepAt_allzerop_one`),
5. `0xb0 .. 0xc0`: `cbz w0, #-120` falls straight through to the epilogue (`mov x0, x20`,
   frame teardown, `ret`), returning the already-zeroed buffer without invoking `memset`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process Carbon Carbon.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. AAPCS64 Individual-`mmap` `calloc` Specifications -/

/-- Non-OOM AAPCS64 `calloc(nmemb, sz)` contract on the individual-`mmap` (`sc = 63`) range
    `Pure.MMAP_THRESHOLD ≤ total ≤ maxReq`, returning a 16-byte-aligned zero-filled buffer. -/
@[expose] def callocMmap63Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxReq ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗ block ptr total ∗
    heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total)

theorem callocMmap63Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    (callocMmap63Spec heap block maxReq physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem callocMmap63Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    (callocMmap63Spec heap block maxReq physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- State-predicate-stepping `calloc(nmemb, sz)` contract (`heapIn → heapOut`) on `sc = 63`. -/
@[expose] def callocMmap63StepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocMmap63Spec heapIn block maxReq physAvail slotsAvail stackNeed).pre
  post := (callocMmap63Spec heapOut block maxReq physAvail slotsAvail stackNeed).post

@[simp] theorem callocMmap63StepSpec_self (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    callocMmap63StepSpec heap heap block maxReq physAvail slotsAvail stackNeed =
      callocMmap63Spec heap block maxReq physAvail slotsAvail stackNeed := rfl

theorem callocMmap63StepSpec_frameX16 (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    (callocMmap63StepSpec heapIn heapOut block maxReq physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem callocMmap63StepSpec_frameX30 (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    (callocMmap63StepSpec heapIn heapOut block maxReq physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` on `sc = 63`
    (`Pure.MMAP_THRESHOLD ≤ total ≤ maxMmapSlotReqAt vg`). -/
@[expose] def callocMmap63OpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧ Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧ Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧ metaShiftGuardAt vg st 0⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
        ptr.toNat + total ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg false total physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlockWithId γ st.nextAllocId ptr total ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

theorem callocMmap63OpenIdSpecAt_frameX16 (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) :
    (callocMmap63OpenIdSpecAt vg γ pl st retiredIds pb sb sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem callocMmap63OpenIdSpecAt_frameX30 (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) :
    (callocMmap63OpenIdSpecAt vg γ pl st retiredIds pb sb sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure `__malloc_allzerop == 1#64` Lemma & Fast-Return Tail (`0x24 .. 0xc0`) -/

private theorem no_userAlloc_ge_nextAllocId_mmap {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups)
    {idx aid req off : Nat} (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc aid req off) :
    aid < st.nextAllocId := by
  have hgw := inv_groups_wf hinv g hg
  have hslot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hslot
  exact hslot.2.1

/-- Any block freshly committed by `Mmap63OpenStepAt` resides in the appended `sc = 63` group
    `newG`, so strong `__malloc_allzerop` returns `1#64`. -/
theorem mmap63OpenStepAt_allzerop_one {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st)
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem)
    {gPos idx off : Nat} (hgPos : gPos < st'.groups.length)
    (hidx : idx < (st'.groups[gPos]'hgPos).slots.length)
    (hsl : (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc st.nextAllocId req off) :
    allzeropGroupResult (st'.groups[gPos]'hgPos) = 1#64 := by
  have hsc63 : newG.sc = Pure.MMAP_SC := hstep.2.2.2.2.2.2.1
  have hgrps : st'.groups = st.groups ++ [newG] := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  have hgPos_len : gPos < st.groups.length + 1 := by
    rw [hgrps, List.length_append] at hgPos; simpa using hgPos
  have hgPos_eq : gPos = st.groups.length := Classical.byContradiction fun hne => by
    have hlt : gPos < st.groups.length := by omega
    have hg_eq : st'.groups[gPos]'hgPos = st.groups[gPos]'hlt := by
      simp [hgrps, List.getElem_append_left hlt]
    have hsl' : (st.groups[gPos]'hlt).slots[idx]'(hg_eq ▸ hidx) = .userAlloc st.nextAllocId req off := by
      simpa [hg_eq] using hsl
    have hlt_aid := no_userAlloc_ge_nextAllocId_mmap hinv (List.getElem_mem hlt) _ hsl'
    omega
  have hg_new : st'.groups[gPos]'hgPos = newG := by
    subst hgPos_eq
    simp [hgrps]
  rw [hg_new]
  unfold allzeropGroupResult
  simp [hsc63]

/-- Steps `callocAtom + 0x24 .. + 0xc0` when `malloc` returned a non-null zero-filled buffer `ptr`
    and `__malloc_allzerop(ptr)` returns `1#64`, taking the fast return at `0xb0 .. 0xc0`. -/
private theorem step_calloc_after_malloc_24_to_ret_allzerop1 {onExit : ProcessOutcome → Prop}
    {ctx R_mid F_az R_out : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb_m : MachineRegs} {ptr : BitVec 64} {total : Nat}
    {azSpec : AbiSpec}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (haz_frame : azSpec.FrameX30) (haz_sn : azSpec.stackNeed = 0)
    (haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat) (hptr_nz : ptr ≠ 0#64)
    (hf : CallocFrame rb0 rb_m) (hx21 : rb_m.x21 = rb0.x21)
    (hx0 : rb_m.x0 = ptr) (hx19 : rb_m.x19 = BitVec.ofNat 64 total)
    (haz_pre : ∀ rb_ac : MachineRegs, rb_ac.x0 = ptr →
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
        (azSpec.pre rb_ac ∗ F_az))
    (haz_post : ∀ rb_ac rb_az : MachineRegs,
      (azSpec.post rb_ac rb_az ∗ F_az) ⊢ (⌜rb_az.x0 = 1#64⌝ ∗ R_out)) :
    Reaches onExit (pl.atomAddr callocAtom.id + 0x24#64)
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 (rb0.sp - 0x30#64) 4880 ∗
        ptsTo ptr .full (List.replicate total 0#8) ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
      (callocClearPost rb0 4928 ptr total R_out) := by
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_back : sp' + 48#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrep_al : (pl.symAddr "__malloc_replaced").toNat % 4 = 0 := by
    rw [hpl.sym_malloc_replaced]; exact hpl.replaced_align
  have hrep_bnd : (pl.symAddr "__malloc_replaced").toNat + 4 ≤ 2 ^ 64 := by
    have := hpl.replaced_bound; unfold USER_VA_LIMIT at this
    rw [hpl.sym_malloc_replaced]; omega
  have hrb_m : rb_m = { rb_m with
      sp := sp', x0 := ptr, x19 := BitVec.ofNat 64 total, x21 := rb0.x21 } := by
    rw [Carbon.MachineRegs.eta_eq rb_m, hf.sp_eq, hx0, hx19, hx21]
  have hpre_rep :
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 sp' 4880 ∗
        ptsTo ptr .full (List.replicate total 0#8) ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) =
      (ctx ∗ regsOwn rb_m ∗
        ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
        (callocStackFastSep rb0 sp' 4880 ∗ ptsTo ptr .full (List.replicate total 0#8) ∗ R_mid)) := by
    rw [← hpl.sym_malloc_replaced]; ac_rfl
  rw [hpre_rep, hrb_m]
  sym_steps 1
  sym_branch hcbz_ptr
  · exfalso; exact hptr_nz (by simpa using hcbz_ptr)
  sym_steps 2
  sym_branch _hcbz_rep
  · -- `0x34: cbz w1, 0xac` TAKEN (`__malloc_replaced == 0#32`)
    refine reaches_bind_regs_calloc fun rb_ac hrb_ac => ?_
    have hf_ac : CallocFrame rb0 rb_ac :=
      CallocFrame.of_simd_eq hf (by rw [hrb_ac]) (by rw [hrb_ac]; exact hf.x22_eq)
        (by rw [hrb_ac]; exact hf.x23_eq) (by rw [hrb_ac]; exact hf.x24_eq)
        (by rw [hrb_ac]; exact hf.x25_eq) (by rw [hrb_ac]; exact hf.x26_eq)
        (by rw [hrb_ac]; exact hf.x27_eq) (by rw [hrb_ac]; exact hf.x28_eq) (by rw [hrb_ac])
    have hx21_ac : rb_ac.x21 = rb0.x21 := by rw [hrb_ac]
    have hx20_ac : rb_ac.x20 = ptr := by rw [hrb_ac]
    have hx0_ac : rb_ac.x0 = ptr := by rw [hrb_ac]
    have hsp_ac : rb_ac.sp = sp' := by rw [hrb_ac]
    have hsp_al_ac : rb_ac.sp.toNat % 16 = 0 := by rw [hsp_ac]; exact hsp'_al
    have hrel_ac : relocSiteAt callocAtom.relocs 0xac =
        some { offset := 0xac, kind := .call26, target := .sym "__malloc_allzerop" true, addend := 0 } := by
      decide +kernel
    have htgt_ac : pl.callTarget callocAtom.id 0xac (.sym "__malloc_allzerop" true) =
        pl.symAddr "__malloc_allzerop" := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_allzerop]; rfl
    let stkAc :=
      ctx ∗ regsOwn rb_ac ∗ StackBelow sp' 4880 ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsToUninit (sp' + 0x20#64) 16 ∗ ptsTo ptr .full (List.replicate total 0#8)
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_ac ∗ StackBelow rb_ac.sp 4880 ∗ azSpec.pre rb_ac ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ ptsTo ptr .full (List.replicate total 0#8) ∗ F_az))
      (by
        rw [hpl.sym_malloc_replaced, hsp_ac]; unfold callocStackFastSep
        refine Entails.trans (Q := (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ∗ stkAc)
          (by dsimp only [stkAc]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left stkAc (haz_pre rb_ac hx0_ac)) ?_
        dsimp only [stkAc]; sep_perm) ?_
    refine step_atom_call26_frameX30 haz_frame hcode hrel_ac
      (by decide) (by decide) hndef_allzerop (by decide +kernel) (by decide)
      hsp_al_ac (by rw [haz_sn]; exact Nat.zero_le 4880)
      (by rw [htgt_ac]; exact haz_ok) fun rb_az hcs_az => ?_
    rw [BitVec.add_assoc, show BitVec.ofNat 64 0xac + 4#64 = 0xb0#64 from rfl]
    have hf_az : CallocFrame rb0 rb_az := CallocFrame.of_call hf_ac hcs_az
    have hx21_az : rb_az.x21 = rb0.x21 := hcs_az.x21_eq.trans hx21_ac
    have hx20_az : rb_az.x20 = ptr := hcs_az.x20_eq.trans hx20_ac
    let stkRest :=
      ctx ∗ regsOwn rb_az ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880 ∗
      ptsTo ptr .full (List.replicate total 0#8)
    refine Reaches.mono_pre
      (P' := ⌜rb_az.x0 = 1#64⌝ ∗
        (ctx ∗ regsOwn rb_az ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880 ∗
          (ptsTo ptr .full (List.replicate total 0#8) ∗ R_out)))
      (by
        rw [hsp_ac]
        refine Entails.trans (Q := (azSpec.post rb_ac rb_az ∗ F_az) ∗ stkRest)
          (by dsimp only [stkRest]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left stkRest (haz_post rb_ac rb_az)) ?_
        dsimp only [stkRest]; sep_perm)
      (Reaches.pure_left fun hx0_az => ?_)
    have hrb_az : rb_az = { rb_az with
        sp := sp', x0 := 1#64, x20 := ptr, x21 := rb0.x21,
        x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
        x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28 } := by
      rw [Carbon.MachineRegs.eta_eq rb_az, hf_az.sp_eq, hx0_az, hx20_az, hx21_az,
        hf_az.x22_eq, hf_az.x23_eq, hf_az.x24_eq, hf_az.x25_eq,
        hf_az.x26_eq, hf_az.x27_eq, hf_az.x28_eq]
    rw [hrb_az]
    sym_branch _hcbz_az
    sym_steps 3
    rw [hsp_back]
    dsimp only [sp']
    sym_stack_free
    unfold callocClearPost
    have hd8 := hf_az.d8_eq; have hd9 := hf_az.d9_eq; have hd10 := hf_az.d10_eq
    have hd11 := hf_az.d11_eq; have hd12 := hf_az.d12_eq; have hd13 := hf_az.d13_eq
    have hd14 := hf_az.d14_eq; have hd15 := hf_az.d15_eq
    sym_ret

/-! ## 3. Open-State & Closed `MallocngHeapPAt` / `MallocngHeapAt` / `MallocngHeap` Contracts -/

/-- Symbol-level ID-exposing open-state `AbiCallOk` for `calloc` on the individual-`mmap`
    (`sc = 63`) range `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_mmap63_open_id_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  rw [hplExt.sym_calloc]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocMmap63OpenIdSpecAt]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧ Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧ Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 0)
    (by sep_frame) fun ⟨hge_mmap, hmax, hinv, hpcost, hscost, hcap, hmeta_guard⟩ => ?_
  have h1 : 1 ≤ total := by unfold Pure.MMAP_THRESHOLD at hge_mmap; omega
  have hmax_top : total ≤ Pure.MAX_MALLOC_REQ :=
    Nat.le_trans hmax (maxMmapSlotReqAt_le_max vg)
  have hlt64 : total < 2 ^ 64 := by
    have : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  refine Reaches.mono_pre
    (show _ ⊢ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      by sep_frame) ?_
  refine step_calloc_prologue_00_to_20 hcode_calloc hsp0 h1 hlt64
    fun rb_20 hsp48 hf_20 hx21_20 hx0_20 hx19_20 => ?_
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_20_al : rb_20.sp.toNat % 16 = 0 := by rw [hf_20.sp_eq]; exact hsp'_al
  have hx0_20_nat : rb_20.x0.toNat = total := by
    rw [hx0_20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  let mSpec := mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4880 false
  have hm_frame : mSpec.FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx mSpec :=
    malloc_wrap_sym_ok hpl hcode_wrap
      (libc_malloc_impl_mmap_zero_id_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget
        4880 false (by decide))
  have hrel20 : relocSiteAt callocAtom.relocs 0x20 =
      some { offset := 0x20, kind := .call26, target := .sym "malloc" false, addend := 0 } := by
    decide +kernel
  have htgt20 : pl.callTarget callocAtom.id 0x20 (.sym "malloc" false) = pl.symAddr "malloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hplExt.ven_calloc_malloc]; rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_20 ∗ StackBelow rb_20.sp 4880 ∗ mSpec.pre rb_20 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 16))
    (by
      dsimp only [mSpec, mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt, callocStackFastSep]
      rw [hf_20.sp_eq, hx0_20_nat]
      have hp_m : Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost total ≤ physBudget ∧ Pure.mallocSlotsCost total ≤ slotsBudget ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0 :=
        ⟨hge_mmap, hmax, hinv, hpcost, hscost, hcap, hmeta_guard⟩
      sep_frame) ?_
  refine step_atom_call26_frameX30 hm_frame hcode_calloc hrel20
    (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_20_al (Nat.le_refl 4880) (by rw [htgt20]; exact hm_ok) fun rb_m hcs_m => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x20 + 4#64 = 0x24#64 from rfl]
  have hf_m : CallocFrame rb0 rb_m := CallocFrame.of_call hf_20 hcs_m
  have hx21_m : rb_m.x21 = rb0.x21 := hcs_m.x21_eq.trans hx21_20
  have hx19_m : rb_m.x19 = BitVec.ofNat 64 total := hcs_m.x19_eq.trans hx19_20
  dsimp only [mSpec, mallocImplMmapZeroOpenIdSpecAt]
  rw [hf_20.sp_eq, hx0_20_nat]
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun st' => Reaches.exists_left fun newG =>
    Reaches.exists_left fun physRem => Reaches.exists_left fun slotsRem => ?_
  let ptr := rb_m.x0
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64 ∧
      Mmap63OpenStepAt vg false total physBudget slotsBudget st st' newG physRem slotsRem)
    (by dsimp only [ptr]; sep_frame)
    fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
  have hinv' : Pure.MallocngStateInv st' := hstep.1
  let azSpec := mallocAllzeropOpenSpecAt vg γ pl st' retiredIds st.nextAllocId ptr total physRem slotsRem
  have haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec :=
    malloc_allzerop_open_sym_ok_at hpl hplExt hcode_allzerop hsc_ro
      st' retiredIds st.nextAllocId ptr total physRem slotsRem
  let R_mid : SepProp :=
    MallocngBlockWithId γ st.nextAllocId ptr total ∗
    ghostNatMapAuth γ st'.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn st'.brkStart st'.brkCur ∗ ErrnoOwn ∗
    protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
    sepList (metaAreaSep st'.secret) st'.metaAreas ∗
    sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
    physMem physRem ∗ vaSlotsAt vg slotsRem ∗
    sepList (groupSepAt vg) st'.groups
  let R_out : SepProp :=
    MallocngBlockWithId γ st.nextAllocId ptr total ∗
    mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem
  refine Reaches.mono_pre
    (by unfold callocStackFastSep mmapOpenHeapSepAt allocMetaStateSepAt; dsimp only [R_mid]; sep_frame)
    (Reaches.mono_post ?_
      (step_calloc_after_malloc_24_to_ret_allzerop1 (azSpec := azSpec) (F_az := emp)
        (R_mid := R_mid) (R_out := R_out)
        hpl hcode_calloc hplExt.ndef_allzerop hplExt.ven_calloc_allzerop
        (mallocAllzeropOpenSpecAt_frameX30 vg γ pl st' retiredIds st.nextAllocId ptr total physRem slotsRem)
        rfl haz_ok hsp0 hsp48 hptr_nz hf_m hx21_m rfl hx19_m
        (fun rb_ac hx0_ac => by
          dsimp only [azSpec, mallocAllzeropOpenSpecAt, R_mid]
          unfold mmapOpenHeapSepAt allocMetaStateSepAt
          have hp_az : rb_ac.x0 = ptr ∧ Pure.MallocngStateInv st' := ⟨hx0_ac, hinv'⟩
          sep_frame)
        (fun _rb_ac rb_az => by
          dsimp only [azSpec, mallocAllzeropOpenSpecAt, R_out]
          rw [sepConj_emp]
          refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
            sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
          refine pure_sepConj_elim_left fun ⟨hsl, hx0_az⟩ => ?_
          have hone := mmap63OpenStepAt_allzerop_one hinv hstep hgPos hidx hsl
          exact pure_sepConj_intro_left (hx0_az.trans hone) Entails.rfl)))
  intro retPc
  dsimp only [callocClearPost, R_out]
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine pure_sepConj_elim_left fun hx0' => ?_
  rw [hx0']
  refine Entails.trans ?_ (sepExists_intro _ st')
  refine Entails.trans ?_ (sepExists_intro _ newG)
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩
    (Entails.of_eq (by ac_rfl))

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` contract for `calloc` on the
    individual-`mmap` (`sc = 63`) range `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_mmap63_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (physAvail slotsAvail : Nat)
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMmapSlotReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 0 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63StepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) (maxMmapSlotReqAt vg) physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocMmap63StepSpec, callocMmap63Spec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨hge_mmap, hmax, hpcost, hscost⟩ => ?_
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := calloc_mmap63_open_id_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop
    st retiredIds (physAvail + pe) (slotsAvail + se) rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [callocMmap63OpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAt vg ∧
        Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physAvail + pe ∧ Pure.mallocSlotsCost total ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 0 :=
      ⟨hge_mmap, hmax, hinv, by omega, by omega, by omega, hmeta_guard st pe se hinv hcap hP⟩
    sep_frame
  · intro retPc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [callocMmap63OpenIdSpecAt]
    refine sepExists_elim fun st' => sepExists_elim fun newG =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
    have hinv' : Pure.MallocngStateInv st' := hstep.1
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg := hstep.2.1
    have hout := hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hcost_p : Pure.mallocPhysCost total = Arm64.pageAlignUp (total + 20) + 16384 := by
      unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge_mmap, ↓reduceIte]; rfl
    have hcost_s : Pure.mallocSlotsCost total = 12 := by
      unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge_mmap, ↓reduceIte]
    have hrem_ge : physAvail - Pure.mallocPhysCost total ≤ physRem ∧
        slotsAvail - Pure.mallocSlotsCost total ≤ slotsRem := by
      rcases hout with ⟨_, _, _, hpr, hsr⟩ | ⟨_, _, _, _, _, _, hpr, _, hsr, _⟩
      · exact ⟨by dsimp only [total] at hcost_p ⊢; omega, by dsimp only [total] at hcost_s ⊢; omega⟩
      · exact ⟨by dsimp only [total] at hcost_p ⊢; omega, by dsimp only [total] at hcost_s ⊢; omega⟩
    let pa' := physAvail - Pure.mallocPhysCost (rb0.x0.toNat * rb0.x1.toNat)
    let sa' := slotsAvail - Pure.mallocSlotsCost (rb0.x0.toNat * rb0.x1.toNat)
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa', total] at hrem_ge ⊢; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa', total] at hrem_ge ⊢; omega
    have hQ' := hmmap st st' newG pe se total physRem slotsRem
      hge_mmap hmax hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
        MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap') hQ'
    refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
    exact sepConj_mono_right _
      (sepConj_mono (MallocngBlockWithId_to_block (allocId := st.nextAllocId)) hfold)

/-- Granularity-generic (`vg : VaGranularity`, covering `.gib2` and `.gib64`) closed `calloc`
    contract over `MallocngHeapAt vg γ pl` on the individual-`mmap` (`sc = 63`) range
    `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ maxMmapSlotReqAt vg`. -/
theorem calloc_mmap63_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 0 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63Spec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (maxMmapSlotReqAt vg) physAvail slotsAvail 4928) := by
  have h0 := calloc_mmap63_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocMmap63StepSpec_self] at h0
  exact h0

/-- `.gib64` symbol-level `calloc` contract on the individual-`mmap` (`sc = 63`) range
    `Pure.MMAP_THRESHOLD ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ` (`stackNeed := 4928`). -/
theorem calloc_mmap63_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocMmap63Spec (MallocngHeap γ pl) (MallocngBlock γ)
        Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64, maxMmapSlotReqAt] using
    calloc_mmap63_ok_at (vg := .gib64) hpl hplExt deps.toAtGib64 hctx
      hcode_calloc hcode_allzerop physAvail slotsAvail

end VerifiedLibraries.Mallocng

end
