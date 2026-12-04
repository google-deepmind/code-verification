/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms

/-!
# Unified Amortized Clone-Pool Potential Engine (`LibsignalBinary.Proofs.Common.PoolPotentialCoreClone`)

Consolidates the duplicated small-allocation clone-pool potential theory shared across
`Cli.SmallClonePool{,1}` (`1`-slot granularity) and `Protocol.PoolAlloc{1,2a,2d,2}` (`1`-slot
and `1/64`-slot granularities):
1. `metaCredit` / `slotMetaCredit64` / `slotMetaCredit100` & `clonePoolCredit` / `cloneSlotCredit64`;
2. `AllocSlotStepTrace`, `SlottedOpenStepAt`, and `Mmap63OpenStepAt` conservation at `1/64`-slot
   granularity (subsuming `1`-slot granularity);
3. Unified `CodecClonePred64` / `CodecCloneHeap64`, `CodecClonePred` / `CodecCloneHeap`,
   `rdlAllocAmortized64Spec` / `rdlAllocAmortizedSpec`, and their full-range `malloc` / `__rust_alloc`
   contracts.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.PoolPotentialCoreClone

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails GName AbiSpec AbiCallOk Reaches StackBelow regsOwn
  ptsToUninit sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (HeapStatePred Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt
  MallocngBlock MallocngHeapPAt MallocngHeapCorePAt MallocngHeapPAt_eq_errno_sep
  MallocngCodeRodataCtx mkMallocngIfaceGib2
  SlottedSizeClassChoice SlottedOpenStepAt Mmap63OpenStepAt
  mallocOpenPoolStepSpecAt mallocReqStepSpec
  malloc_open_pool_step_sym_ok_at malloc_req_pq_sym_ok_at maxMallocReqAt_gib2)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MAX_MALLOC_REQ MMAP_THRESHOLD MMAP_SC mallocPhysCost mallocSlotsCost
  sizeClassStride sizeToClass smallCntTabBytes exactSmallCntIdx exactSmallCntIdx_lt_3
  exactAllocSlotCnt allocSlotPhysNeed allocSlotPhysNeed_le_mallocPhysCost allocSlotSlotsNeed
  allocSlotMaxDepth allocSlotMaxDepth_le_6 allocSlotMaxDepth_rec ctz32Pure
  isGuardedCntOverride_iff heapPhysUsed mappedGroupCount heapSlotsUsed
  MetaSupplyStep AllocSlotStepTrace commitUserAllocState)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSym rdlAllocSpec
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (freeMetaSupply isFreeSlot groupFreeSlots
  classFreeSlots isClonePoolSc ZeroMaskNoFree zeroMaskNoFree_of_inv groupFreeSlots_replicate_free
  filter_len_set_free_to_nonfree filter_map_set_eq_cond map_sum_set_eq
  groupsSlotRel_preserves_free zeroMaskNoFree_of_groupsSlotRel
  medIterCnt exactAllocSlotCnt_eq_medIterCnt slottedChoice_le_5_of_le_64
  large_root_pgLen_fin proc_pageAlignUp_eq req_le_maxMmapSlotReqAt_gib2
  gib2IfacePred_slot_bound gib2IfacePred_slotted gib2IfacePred_mmap
  gib2IfacePred_slotted_zero gib2IfacePred_mmap_zero mallocngHeapCoreP_rebudget mallocngHeapP_rebudget)

/-! ## 1. `meta` Supply & Clone-Pool Potential Primitives -/

@[expose] def metaCredit (st : MallocngState) : Nat := 64 * min 100 (freeMetaSupply st)
@[expose] def slotMetaCredit64 (st : MallocngState) : Nat := 2 * min 100 (freeMetaSupply st)

theorem metaCredit_le (st : MallocngState) : metaCredit st ≤ 6400 := by unfold metaCredit; omega
theorem slotMetaCredit64_le (st : MallocngState) : slotMetaCredit64 st ≤ 200 := by unfold slotMetaCredit64; omega

theorem metaSupplyStep_pot {st0 st2 : MallocngState} (h : MetaSupplyStep st0 st2) :
    4096 * st2.metaAreas.length + metaCredit st0 ≤ 4096 * st0.metaAreas.length + metaCredit st2 + 64 ∧
    128 * st2.metaAreas.length + slotMetaCredit64 st0 ≤
      128 * st0.metaAreas.length + slotMetaCredit64 st2 + 2 := by
  unfold metaCredit slotMetaCredit64 freeMetaSupply
  rcases h with ⟨_, _⟩ | ⟨hf0, ha0, hma, hf2, ha2⟩
  · exact ⟨by omega, by omega⟩
  · rw [hf0, ha0, hma, hf2, ha2]; simp only [List.length_nil]; exact ⟨by omega, by omega⟩

theorem metaSupplyStep_drop {st0 st2 : MallocngState} (h : MetaSupplyStep st0 st2) :
    metaCredit st0 ≤ metaCredit st2 + 64 ∧ slotMetaCredit64 st0 ≤ slotMetaCredit64 st2 + 2 ∧
    st2.metaAreas.length ≤ st0.metaAreas.length + 1 := by
  unfold metaCredit slotMetaCredit64 freeMetaSupply
  rcases h with ⟨_, _⟩ | ⟨hf0, ha0, hma, hf2, ha2⟩
  · exact ⟨by omega, by omega, by omega⟩
  · rw [hf0, ha0, hma, hf2, ha2]; simp only [List.length_nil]; exact ⟨by omega, by omega, by omega⟩

@[expose] def cloneScWeight (c : Nat) : Nat :=
  if c ≤ 5 then 160 else if c = 15 then 608 else if c = 19 then 1120 else if c = 23 then 2112 else 0

@[expose] def cloneSlotWeight64 (c : Nat) : Nat :=
  if c ≤ 5 then 4 else if c = 15 then 18 else if c = 19 then 34 else if c = 23 then 66 else 0

@[expose] def cloneTrackedClasses : List Nat := [0, 1, 2, 3, 4, 5, 15, 19, 23]

@[expose] def clonePoolCredit (st : MallocngState) : Nat :=
  metaCredit st + (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st c))).sum

@[expose] def cloneSlotCredit64 (st : MallocngState) : Nat :=
  slotMetaCredit64 st + (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st c))).sum

theorem clonePoolCredit_le (st : MallocngState) : clonePoolCredit st ≤ 160000 := by
  have hm := metaCredit_le st
  have hle : ∀ c, min 32 (classFreeSlots st c) ≤ 32 := fun _ => Nat.min_le_left _ _
  have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4
  have := hle 5; have := hle 15; have := hle 19; have := hle 23
  unfold clonePoolCredit cloneTrackedClasses cloneScWeight
  simp only [List.map, List.sum_cons, List.sum_nil, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]; omega

theorem cloneSlotCredit64_le (st : MallocngState) : cloneSlotCredit64 st ≤ 4744 := by
  have hm := slotMetaCredit64_le st
  have hle : ∀ c, min 32 (classFreeSlots st c) ≤ 32 := fun _ => Nat.min_le_left _ _
  have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4
  have := hle 5; have := hle 15; have := hle 19; have := hle 23
  unfold cloneSlotCredit64 cloneTrackedClasses cloneSlotWeight64
  simp only [List.map, List.sum_cons, List.sum_nil, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte]; omega

@[expose] def CLONE_WARMUP_PHYS : Nat := 1310720
@[expose] def CLONE_WARMUP_SLOTS : Nat := 112

@[expose] def amortizedAllocPhys (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 2048 else mallocPhysCost req

@[expose] def amortizedAllocSlots (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 1 else mallocSlotsCost req

@[expose] def amortizedAllocSlots64 (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 4 else 64 * mallocSlotsCost req

theorem amortizedAllocPhys_le_mallocPhysCost (req : Nat) :
    amortizedAllocPhys req ≤ (if req = 0 then 0 else mallocPhysCost req) := by
  unfold amortizedAllocPhys mallocPhysCost MMAP_THRESHOLD
  by_cases h0 : req = 0 <;> by_cases h64 : req ≤ 64 <;> by_cases hlt : req < 131052 <;>
    simp only [h0, h64, hlt, ↓reduceIte, Nat.min_def] <;> try (split <;> omega)
  all_goals omega

theorem amortizedAllocSlots_le_mallocSlotsCost (req : Nat) :
    amortizedAllocSlots req ≤ (if req = 0 then 0 else mallocSlotsCost req) := by
  unfold amortizedAllocSlots mallocSlotsCost MMAP_THRESHOLD
  by_cases h0 : req = 0 <;> by_cases h64 : req ≤ 64 <;> by_cases hlt : req < 131052 <;>
    simp [h0, h64, hlt]

theorem amortizedAllocSlots64_le_mallocSlotsCost (req : Nat) :
    amortizedAllocSlots64 req ≤ (if req = 0 then 0 else 64 * mallocSlotsCost req) := by
  unfold amortizedAllocSlots64 mallocSlotsCost MMAP_THRESHOLD
  by_cases h0 : req = 0 <;> by_cases h64 : req ≤ 64 <;> by_cases hlt : req < 131052 <;>
    simp [h0, h64, hlt]

theorem amortizedAllocSlots64_le_64_mul (req : Nat) :
    amortizedAllocSlots64 req ≤ 64 * amortizedAllocSlots req := by
  unfold amortizedAllocSlots64 amortizedAllocSlots
  by_cases h0 : req = 0 <;> by_cases h64 : req ≤ 64 <;> simp [h0, h64]

/-! ## 2. `AllocSlotStepTrace`, `SlottedOpenStepAt`, & `Mmap63OpenStepAt` Conservation -/

private theorem filter_sum_set_sub1 :
    ∀ (gs : List GroupDesc) {i : Nat} (hi : i < gs.length) (g' : GroupDesc),
      g'.sc = (gs[i]'hi).sc → groupFreeSlots g' + 1 = groupFreeSlots (gs[i]'hi) →
      (((gs.set i g').filter (·.sc == (gs[i]'hi).sc)).map groupFreeSlots).sum + 1 =
        ((gs.filter (·.sc == (gs[i]'hi).sc)).map groupFreeSlots).sum
  | [], _, hi, _, _, _ => nomatch hi
  | g0 :: _, 0, _, _, hsc, hsub => by
    simp only [List.getElem_cons_zero] at hsc hsub ⊢
    simp only [List.set, List.filter_cons, hsc, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
  | g0 :: tl, j + 1, hi, g', hsc, hsub => by
    have hj := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hsc hsub ⊢
    have ih := filter_sum_set_sub1 tl hj g' hsc hsub
    dsimp only [List.set, List.filter]; cases (g0.sc == (tl[j]'hj).sc) <;> simp <;> omega

private theorem pot_sum_eq_of_freeSlots_eq {st0 st1 : MallocngState}
    (heq : ∀ c, classFreeSlots st1 c = classFreeSlots st0 c) :
    (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st1 c))).sum =
      (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st0 c))).sum ∧
    (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st1 c))).sum =
      (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st0 c))).sum :=
  ⟨congrArg List.sum (List.map_congr_left fun c _ => by rw [heq c]),
   congrArg List.sum (List.map_congr_left fun c _ => by rw [heq c])⟩

private theorem pot_sum_mono_of_freeSlots_le {st0 st1 : MallocngState}
    (hle : ∀ c, classFreeSlots st0 c ≤ classFreeSlots st1 c) :
    (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st0 c))).sum ≤
      (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st1 c))).sum ∧
    (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st0 c))).sum ≤
      (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st1 c))).sum := by
  have haux : ∀ (w : Nat → Nat) (cs : List Nat),
      (cs.map (fun c => w c * min 32 (classFreeSlots st0 c))).sum ≤
        (cs.map (fun c => w c * min 32 (classFreeSlots st1 c))).sum := fun w cs => by
    induction cs with
    | nil => exact Nat.le_refl 0
    | cons c tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hm := Nat.mul_le_mul_left (w c) (show min 32 (classFreeSlots st0 c) ≤ min 32 (classFreeSlots st1 c) by have := hle c; omega)
      omega
  exact ⟨haux cloneScWeight cloneTrackedClasses, haux cloneSlotWeight64 cloneTrackedClasses⟩

private theorem pot_sum_drop1 {st0 st1 : MallocngState} (c0 : Nat)
    (hdrop : classFreeSlots st1 c0 + 1 = classFreeSlots st0 c0)
    (hne : ∀ d, d ≠ c0 → classFreeSlots st1 d = classFreeSlots st0 d) :
    (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st0 c))).sum ≤
      (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st1 c))).sum +
        cloneScWeight c0 ∧
    (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st0 c))).sum ≤
      (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st1 c))).sum +
        cloneSlotWeight64 c0 := by
  have haux : ∀ (w : Nat → Nat) (cs : List Nat), cs.Nodup →
      (cs.map (fun c => w c * min 32 (classFreeSlots st0 c))).sum ≤
        (cs.map (fun c => w c * min 32 (classFreeSlots st1 c))).sum + (if c0 ∈ cs then w c0 else 0) := by
    intro w cs hnd; induction cs with
    | nil => simp
    | cons c tl ih =>
      rw [List.nodup_cons] at hnd
      have iht := ih hnd.2
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases heq : c0 = c
      · subst heq
        have hnot : c0 ∉ tl := hnd.1
        simp only [true_or, ↓reduceIte]
        simp only [hnot, ↓reduceIte, Nat.add_zero] at iht
        have hm : min 32 (classFreeSlots st0 c0) ≤ min 32 (classFreeSlots st1 c0) + 1 := by omega
        have hmul := Nat.mul_le_mul_left (w c0) hm; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      · have hceq : classFreeSlots st1 c = classFreeSlots st0 c := hne c (Ne.symm heq)
        simp only [heq, false_or, hceq]; omega
  have hnd : cloneTrackedClasses.Nodup := by decide
  have h1 := haux cloneScWeight cloneTrackedClasses hnd
  have h2 := haux cloneSlotWeight64 cloneTrackedClasses hnd
  split at h1 <;> split at h2 <;> exact ⟨by omega, by omega⟩

private theorem pot_sum_gain_at {st0 st1 : MallocngState} {c0 cnt : Nat}
    (hc0 : isClonePoolSc c0 = true) (hcnt32 : cnt ≤ 32)
    (h0 : classFreeSlots st0 c0 = 0) (h1 : classFreeSlots st1 c0 = cnt)
    (hne : ∀ d, d ≠ c0 → classFreeSlots st1 d = classFreeSlots st0 d) :
    (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st0 c))).sum +
        cloneScWeight c0 * cnt =
      (cloneTrackedClasses.map (fun c => cloneScWeight c * min 32 (classFreeSlots st1 c))).sum ∧
    (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st0 c))).sum +
        cloneSlotWeight64 c0 * cnt =
      (cloneTrackedClasses.map (fun c => cloneSlotWeight64 c * min 32 (classFreeSlots st1 c))).sum := by
  have hmem : c0 ∈ cloneTrackedClasses := by
    unfold isClonePoolSc at hc0; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc0
    unfold cloneTrackedClasses; rcases hc0 with ((h | rfl) | rfl) | rfl <;> (try omega) <;> simp
    omega
  have haux : ∀ (w : Nat → Nat) (cs : List Nat), cs.Nodup →
      (cs.map (fun c => w c * min 32 (classFreeSlots st0 c))).sum + (if c0 ∈ cs then w c0 * cnt else 0) =
        (cs.map (fun c => w c * min 32 (classFreeSlots st1 c))).sum := by
    intro w cs hnd; induction cs with
    | nil => simp
    | cons c tl ih =>
      rw [List.nodup_cons] at hnd
      have iht := ih hnd.2
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases heq : c0 = c
      · subst heq
        have hnot : c0 ∉ tl := hnd.1
        simp only [true_or, ↓reduceIte]; simp only [hnot, ↓reduceIte, Nat.add_zero] at iht
        rw [h0, h1, Nat.min_eq_right (Nat.zero_le _), Nat.mul_zero, Nat.zero_add,
          Nat.min_eq_right hcnt32]; omega
      · have hceq : classFreeSlots st1 c = classFreeSlots st0 c := hne c (Ne.symm heq)
        simp only [heq, false_or, hceq]; omega
  have hnd : cloneTrackedClasses.Nodup := by decide
  have hp := haux cloneScWeight cloneTrackedClasses hnd
  have hs := haux cloneSlotWeight64 cloneTrackedClasses hnd
  simp only [hmem, ↓reduceIte] at hp hs; exact ⟨hp, hs⟩

private theorem small_nested_table_fin (sc : Fin 6) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * sc.val + j.val) 0#8).toNat
    let pSc := sizeToClass (cnt * sizeClassStride sc.val + 12)
    cnt ≤ 31 ∧ isClonePoolSc pSc = true ∧
      cloneScWeight pSc + 64 ≤ cloneScWeight sc.val * cnt ∧
      cloneSlotWeight64 pSc + 2 ≤ cloneSlotWeight64 sc.val * cnt := by
  revert sc j; decide

private theorem med_pool_table_fin (k : Fin 6) :
    ∀ sc ∈ [15, 19, 23],
      let cnt := medIterCnt sc k.val
      (cnt * sizeClassStride sc + 16 ≤ 2048 →
        let pSc := sizeToClass (cnt * sizeClassStride sc + 12)
        cnt ≤ 32 ∧ isClonePoolSc pSc = true ∧
          cloneScWeight pSc + 64 ≤ cloneScWeight sc * cnt ∧
          cloneSlotWeight64 pSc + 2 ≤ cloneSlotWeight64 sc * cnt) ∧
      (2048 < cnt * sizeClassStride sc + 16 →
        let pg := Arm64.Process.pageAlignUp (cnt * sizeClassStride sc + 16)
        cnt ≤ 32 ∧ pg + 64 ≤ cloneScWeight sc * cnt ∧ 128 + 2 ≤ cloneSlotWeight64 sc * cnt) := by
  revert k; decide

private theorem cloneWeight_bounds (c : Nat) :
    cloneScWeight c ≤ 2112 ∧ cloneSlotWeight64 c ≤ 66 := by
  unfold cloneScWeight cloneSlotWeight64
  by_cases h5 : c ≤ 5
  · simp [h5]
  · by_cases h15 : c = 15
    · simp [h15]
    · by_cases h19 : c = 19
      · simp [h19]
      · by_cases h23 : c = 23 <;> simp [h5, h15, h19, h23]

theorem allocSlotStepTrace_clone_pot {sc req : Nat} {st0 st1 : MallocngState}
    (htr : AllocSlotStepTrace sc req st0 st1)
    (hsc : isClonePoolSc sc = true) (hz0 : ZeroMaskNoFree st0) :
    heapPhysUsed st1 + clonePoolCredit st0 ≤ heapPhysUsed st0 + clonePoolCredit st1 ∧
    64 * heapSlotsUsed st1 + cloneSlotCredit64 st0 ≤ 64 * heapSlotsUsed st0 + cloneSlotCredit64 st1 ∧
    ∀ d < sc, classFreeSlots st1 d = classFreeSlots st0 d := by
  induction htr with
  | @reuse sc req st st' hgrps hma hcnt =>
    obtain ⟨hpb, hmc, hfr⟩ := groupsSlotRel_preserves_free hgrps
    obtain ⟨hp, hs⟩ := pot_sum_eq_of_freeSlots_eq hfr
    have hmc_eq : metaCredit st' = metaCredit st := by unfold metaCredit freeMetaSupply; omega
    have hsc_eq : slotMetaCredit64 st' = slotMetaCredit64 st := by
      unfold slotMetaCredit64 freeMetaSupply; omega
    refine ⟨?_, ?_, fun d _ => hfr d⟩
    · unfold heapPhysUsed clonePoolCredit; rw [hma, hpb, hmc_eq, hp]; exact Nat.le_refl _
    · unfold heapSlotsUsed cloneSlotCredit64 mappedGroupCount; rw [hma, hmc, hsc_eq, hs]; exact Nat.le_refl _
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG
      hsc7 hreq_sc _ hmp hng hprev hgrps' hmeta hfull hgt2048 hchoice =>
    have hsc_med : sc = 15 ∨ sc = 19 ∨ sc = 23 := by
      unfold isClonePoolSc at hsc; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc; omega
    have hstr2032 : sizeClassStride sc ≤ 2032 := by rcases hsc_med with rfl | rfl | rfl <;> decide
    have hmod3 : sc % 4 = 3 := by rcases hsc_med with rfl | rfl | rfl <;> rfl
    have hov : VerifiedLibraries.Mallocng.Pure.isGuardedCntOverride sc
          (exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat) cnt' = true ∧
        pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) := by
      rcases hchoice with h | ⟨_, hpg_eq, hsub⟩
      · exact h
      · exfalso
        have h4k : Arm64.Process.pageAlignUp (req + 20) = 4096 := by simp only [proc_pageAlignUp_eq]; omega
        rcases hsub with hlt | ⟨_, h16k⟩ <;> rw [hpg_eq, h4k] at * <;> omega
    have hcnt'_eq : cnt' = exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat := by
      have h1 := hov.1; unfold VerifiedLibraries.Mallocng.Pure.isGuardedCntOverride at h1; rw [hmod3] at h1; simpa using h1
    rw [← hcnt'_eq] at hgt2048
    obtain ⟨k, hk5, hk_med⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
      (inUse := (st.usageByClass.getD sc 0#64).toNat) (by omega)
    have hcnt'_med : cnt' = medIterCnt sc k := hcnt'_eq.trans hk_med
    have hsc_mem : sc ∈ [15, 19, 23] := by rcases hsc_med with rfl | rfl | rfl <;> simp
    have hmed_bds : cnt' ≤ 32 ∧ pgLen + 64 ≤ cloneScWeight sc * cnt' ∧
        128 + 2 ≤ cloneSlotWeight64 sc * cnt' := by
      rw [hov.2]; rw [hcnt'_med] at hgt2048 ⊢; exact (med_pool_table_fin ⟨k, by omega⟩ sc hsc_mem).2 hgt2048
    obtain ⟨hpb_prev, hmc_prev, hfr_prev⟩ := groupsSlotRel_preserves_free (st0 := st)
      (st1 := { st' with groups := prevGroups }) hprev
    obtain ⟨hmp_p, hmp_s⟩ := metaSupplyStep_pot hmeta.1
    have hfr0 : classFreeSlots st sc = 0 := hz0 sc hsc7.2 hfull
    have hng_free : groupFreeSlots newG = cnt' := by
      unfold groupFreeSlots; rw [hng.2.2]; exact groupFreeSlots_replicate_free cnt'
    have hfr_p : ∀ c, ((prevGroups.filter (·.sc == c)).map groupFreeSlots).sum =
        ((st.groups.filter (·.sc == c)).map groupFreeSlots).sum := hfr_prev
    have hfr_sc1 : classFreeSlots st' sc = cnt' := by
      unfold classFreeSlots at hfr0 ⊢
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hfr_p sc, hfr0]
      simp [hng.1, hng_free]
    have hfr_ne : ∀ d, d ≠ sc → classFreeSlots st' d = classFreeSlots st d := fun d hne => by
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hfr_p d]
      simp [hng.1, beq_false_of_ne (Ne.symm hne)]
    obtain ⟨hp_gain, hs_gain⟩ := pot_sum_gain_at hsc hmed_bds.1 hfr0 hfr_sc1 hfr_ne
    have hpb1 : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum + pgLen := by
      rw [hgrps', List.map_append, List.sum_append, hpb_prev]; simp [hmp.2]
    have hmc1 : mappedGroupCount st' = mappedGroupCount st + 1 := by
      unfold mappedGroupCount; rw [hgrps', List.filter_append, List.length_append, hmc_prev]
      simp [decide_eq_true hmp.1]
    refine ⟨?_, ?_, fun d hd => hfr_ne d (by omega)⟩
    · unfold heapPhysUsed clonePoolCredit; rw [hpb1, ← hp_gain]; omega
    · unfold heapSlotsUsed cloneSlotCredit64; rw [hmc1, ← hs_gain]; omega
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds _ hcnt_eq hfit2048 hpreq hfull_sc hrel2 _ _ _ hcommit ih =>
    obtain ⟨hg2, _, hmasks2, hmeta2⟩ := hrel2
    obtain ⟨hpPos, hpg_sc, hpIdx_lt, hpSlot, _, hpg_sc', _, hpg_mp, _,
      hpg_slots, hch_sc, hch_mp, _, hch_slots, hgrps', hma', hcnt'⟩ := hcommit
    obtain ⟨hpb20, hmc20, hfr20⟩ := groupsSlotRel_preserves_free hg2
    obtain ⟨hmp2_p, hmp2_s⟩ := metaSupplyStep_pot hmeta2
    have hz2 := zeroMaskNoFree_of_groupsSlotRel hg2 hmasks2 hz0
    have hnest_bds : cnt ≤ 32 ∧ isClonePoolSc pSc = true ∧
        cloneScWeight pSc + 64 ≤ cloneScWeight sc * cnt ∧
        cloneSlotWeight64 pSc + 2 ≤ cloneSlotWeight64 sc * cnt := by
      have hsc_c : sc ≤ 5 ∨ sc = 15 ∨ sc = 19 := by
        unfold isClonePoolSc at hsc; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc; omega
      rcases hsc_c with hle5 | hmed_sc
      · have hj := exactSmallCntIdx_lt_3 sc (st.usageByClass.getD sc 0#64).toNat
        have hce : cnt = (smallCntTabBytes.getD
            (3 * sc + exactSmallCntIdx sc (st.usageByClass.getD sc 0#64).toNat) 0#8).toNat := by
          rw [hcnt_eq]; unfold exactAllocSlotCnt; simp [show sc ≤ 8 by omega]
        obtain ⟨hc31, hp1, hp2, hp3⟩ := small_nested_table_fin ⟨sc, by omega⟩ ⟨_, hj⟩
        dsimp only at hc31 hp1 hp2 hp3
        rw [← hce, ← hpreq.1, ← hpreq.2] at hp1 hp2 hp3; exact ⟨by omega, hp1, hp2, hp3⟩
      · obtain ⟨k, hk5, hk_med⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
          (inUse := (st.usageByClass.getD sc 0#64).toNat) (by omega)
        have hce : cnt = medIterCnt sc k := hcnt_eq.trans hk_med
        have hmem : sc ∈ [15, 19, 23] := by rcases hmed_sc with rfl | rfl <;> simp
        have hf := (med_pool_table_fin ⟨k, by omega⟩ sc hmem).1 (by rw [← hce]; exact hfit2048)
        dsimp only at hf; rw [← hce, ← hpreq.1, ← hpreq.2] at hf; exact hf
    obtain ⟨ih_p, ih_s, ih_low⟩ := ih hnest_bds.2.1 hz2
    obtain ⟨hp20_eq, hs20_eq⟩ := pot_sum_eq_of_freeSlots_eq hfr20
    let stSet : MallocngState := { st3 with groups := st3.groups.set pPos pg' }
    have hpSlot_eq : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx_lt = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx_lt] at hpSlot; injection hpSlot
    have hpg'_free : groupFreeSlots pg' + 1 = groupFreeSlots (st3.groups[pPos]'hpPos) := by
      unfold groupFreeSlots; rw [hpg_slots]; exact filter_len_set_free_to_nonfree _ hpIdx_lt hpSlot_eq rfl
    have hset_pSc : classFreeSlots stSet pSc + 1 = classFreeSlots st3 pSc := by
      unfold classFreeSlots; dsimp only [stSet]; rw [← hpg_sc]
      exact filter_sum_set_sub1 st3.groups hpPos pg' hpg_sc' hpg'_free
    have hset_ne : ∀ d, d ≠ pSc → classFreeSlots stSet d = classFreeSlots st3 d := fun d hne => by
      unfold classFreeSlots; dsimp only [stSet]
      exact congrArg List.sum (filter_map_set_eq_cond st3.groups hpPos pg' (·.sc == d) groupFreeSlots
        (by rw [hpg_sc']) (fun hb => absurd (beq_iff_eq.mp hb) (by rw [hpg_sc]; exact Ne.symm hne)))
    obtain ⟨hp_drop, hs_drop⟩ := pot_sum_drop1 pSc hset_pSc hset_ne
    have hfr_set_sc0 : classFreeSlots stSet sc = 0 := by
      rw [hset_ne sc (by omega), ih_low sc hsc_bounds.2.2.2.1, hfr20 sc]; exact hz0 sc (by omega) hfull_sc
    have hch_free : groupFreeSlots childG = cnt := by
      unfold groupFreeSlots; rw [hch_slots]; exact groupFreeSlots_replicate_free cnt
    have hfr_sc1 : classFreeSlots st' sc = cnt := by
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
      change classFreeSlots stSet sc + _ = cnt; rw [hfr_set_sc0]; simp [hch_sc, hch_free]
    have hfr_ne_sc : ∀ d, d ≠ sc → classFreeSlots st' d = classFreeSlots stSet d := fun d hne => by
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
      change classFreeSlots stSet d + _ = classFreeSlots stSet d
      simp [hch_sc, beq_false_of_ne (Ne.symm hne)]
    obtain ⟨hp_gain, hs_gain⟩ := pot_sum_gain_at hsc hnest_bds.1 hfr_set_sc0 hfr_sc1 hfr_ne_sc
    have hpb3' : (st'.groups.map GroupDesc.physBytes).sum = (st3.groups.map GroupDesc.physBytes).sum := by
      have hpb_set : ((st3.groups.set pPos pg').map GroupDesc.physBytes).sum =
          (st3.groups.map GroupDesc.physBytes).sum := by
        have hsum := map_sum_set_eq st3.groups hpPos pg' GroupDesc.physBytes
        have heq_pb : pg'.physBytes = (st3.groups[pPos]'hpPos).physBytes := by unfold GroupDesc.physBytes; rw [hpg_mp]
        omega
      have hch_pb : childG.physBytes = 0 := by unfold GroupDesc.physBytes; rw [hch_mp]
      rw [hgrps', List.map_append, List.sum_append, hpb_set]; simp [hch_pb]
    have hmc3' : mappedGroupCount st' = mappedGroupCount st3 := by
      unfold mappedGroupCount; rw [hgrps', List.filter_append, List.length_append]
      have hset := congrArg List.length (filter_map_set_eq_cond st3.groups hpPos pg'
        (fun g => decide (0 < g.mapPages)) (fun _ => ()) (by rw [hpg_mp]) (fun _ => rfl))
      simp only [List.length_map] at hset; simp [hset, hch_mp]
    have hmc_eq3' : metaCredit st' = metaCredit st3 := by unfold metaCredit freeMetaSupply; omega
    have hsc_eq3' : slotMetaCredit64 st' = slotMetaCredit64 st3 := by
      unfold slotMetaCredit64 freeMetaSupply; omega
    refine ⟨?_, ?_, fun d hd => ?_⟩
    · unfold heapPhysUsed clonePoolCredit at ih_p ⊢
      rw [hma', hpb3', hmc_eq3', ← hp_gain]; rw [hpb20, hp20_eq] at ih_p; omega
    · have hmc20' : mappedGroupCount st2 = mappedGroupCount st := hmc20
      unfold heapSlotsUsed cloneSlotCredit64 at ih_s ⊢
      rw [hma', hmc3', hsc_eq3', ← hs_gain]; rw [hmc20', hs20_eq] at ih_s; omega
    · rw [hfr_ne_sc d (by omega), hset_ne d (by omega), ih_low d (by omega), hfr20 d]

private theorem allocSlotStepTrace_any_pot_drop {sc req : Nat} {st0 st1 : MallocngState}
    (hsc48 : sc < 48) (htr : AllocSlotStepTrace sc req st0 st1) :
    clonePoolCredit st0 ≤ clonePoolCredit st1 + 64 + 2176 * allocSlotMaxDepth sc ∧
    cloneSlotCredit64 st0 ≤ cloneSlotCredit64 st1 + 2 + 68 * allocSlotMaxDepth sc := by
  induction htr with
  | @reuse _ _ st st' hgrps _ hcnt =>
    obtain ⟨_, _, hfr⟩ := groupsSlotRel_preserves_free hgrps
    obtain ⟨hp, hs⟩ := pot_sum_eq_of_freeSlots_eq hfr
    have hmc : metaCredit st' = metaCredit st := by unfold metaCredit freeMetaSupply; omega
    have hsc : slotMetaCredit64 st' = slotMetaCredit64 st := by unfold slotMetaCredit64 freeMetaSupply; omega
    unfold clonePoolCredit cloneSlotCredit64; rw [hmc, hsc, hp, hs]; exact ⟨by omega, by omega⟩
  | @rootMmap _ _ _ _ st st' prevGroups _ _ _ _ _ _ hprev hgrps' hmeta _ _ _ =>
    obtain ⟨_, _, hfr_prev⟩ := groupsSlotRel_preserves_free (st0 := st)
      (st1 := { st' with groups := prevGroups }) hprev
    have hfr_p : ∀ c, ((prevGroups.filter (·.sc == c)).map groupFreeSlots).sum =
        ((st.groups.filter (·.sc == c)).map groupFreeSlots).sum := hfr_prev
    obtain ⟨hmc_d, hsc_d, _⟩ := metaSupplyStep_drop hmeta.1
    have hle : ∀ d, classFreeSlots st d ≤ classFreeSlots st' d := fun d => by
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hfr_p d]; omega
    obtain ⟨hp, hs⟩ := pot_sum_mono_of_freeSlots_le hle
    unfold clonePoolCredit cloneSlotCredit64; exact ⟨by omega, by omega⟩
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds _ hfit2048 hpreq _ hrel2 _ _ _ hcommit ih =>
    obtain ⟨hg2, _, _, hmeta2⟩ := hrel2
    obtain ⟨hpPos, hpg_sc, hpIdx_lt, hpSlot, _, hpg_sc', _, _, _, hpg_slots, _, _, _, _, hgrps', _, hcnt'⟩ := hcommit
    obtain ⟨_, _, hfr20⟩ := groupsSlotRel_preserves_free hg2
    obtain ⟨hp20, hs20⟩ := pot_sum_eq_of_freeSlots_eq hfr20
    obtain ⟨hmc20, hsc20, _⟩ := metaSupplyStep_drop hmeta2
    obtain ⟨_, _, hdepth_lt⟩ := allocSlotMaxDepth_rec hsc48 hcnt_bds.1 (by omega) (by omega)
    have hdepth_p : allocSlotMaxDepth pSc < allocSlotMaxDepth sc := by rw [hpreq.2, hpreq.1]; exact hdepth_lt
    obtain ⟨ih_p, ih_s⟩ := ih (by omega)
    let stSet : MallocngState := { st3 with groups := st3.groups.set pPos pg' }
    have hpSlot_eq : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx_lt = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx_lt] at hpSlot; injection hpSlot
    have hpg'_free : groupFreeSlots pg' + 1 = groupFreeSlots (st3.groups[pPos]'hpPos) := by
      unfold groupFreeSlots; rw [hpg_slots]; exact filter_len_set_free_to_nonfree _ hpIdx_lt hpSlot_eq rfl
    have hset_pSc : classFreeSlots stSet pSc + 1 = classFreeSlots st3 pSc := by
      unfold classFreeSlots; dsimp only [stSet]; rw [← hpg_sc]
      exact filter_sum_set_sub1 st3.groups hpPos pg' hpg_sc' hpg'_free
    have hset_ne : ∀ d, d ≠ pSc → classFreeSlots stSet d = classFreeSlots st3 d := fun d hne => by
      unfold classFreeSlots; dsimp only [stSet]
      exact congrArg List.sum (filter_map_set_eq_cond st3.groups hpPos pg' (·.sc == d) groupFreeSlots
        (by rw [hpg_sc']) (fun hb => absurd (beq_iff_eq.mp hb) (by rw [hpg_sc]; exact Ne.symm hne)))
    obtain ⟨hp_drop, hs_drop⟩ := pot_sum_drop1 pSc hset_pSc hset_ne
    have hle_app : ∀ d, classFreeSlots stSet d ≤ classFreeSlots st' d := fun d => by
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
      change classFreeSlots stSet d ≤ classFreeSlots stSet d + _; omega
    obtain ⟨hp_app, hs_app⟩ := pot_sum_mono_of_freeSlots_le hle_app
    have hmc3' : metaCredit st' = metaCredit st3 := by unfold metaCredit freeMetaSupply; omega
    have hsc3' : slotMetaCredit64 st' = slotMetaCredit64 st3 := by unfold slotMetaCredit64 freeMetaSupply; omega
    obtain ⟨hwp, hws⟩ := cloneWeight_bounds pSc
    unfold clonePoolCredit at ih_p ⊢; unfold cloneSlotCredit64 at ih_s ⊢
    rw [hmc3', hsc3']; rw [hp20] at ih_p; rw [hs20] at ih_s; exact ⟨by omega, by omega⟩

private theorem slotted_hi25_step_pot {sc req : Nat} {st st' : MallocngState}
    (h1 : 1 ≤ req) (hreq_lt : req < MMAP_THRESHOLD) (hsc25 : 25 ≤ sc) (hsc48 : sc < 48)
    (hch : SlottedSizeClassChoice req sc) (htr : AllocSlotStepTrace sc req st st') :
    heapPhysUsed st' + clonePoolCredit st ≤ heapPhysUsed st + clonePoolCredit st' + mallocPhysCost req ∧
    heapSlotsUsed st' ≤ heapSlotsUsed st + 4 ∧
    cloneSlotCredit64 st ≤ cloneSlotCredit64 st' + 2 := by
  cases htr with
  | reuse hgrps hma hcnt =>
    obtain ⟨hpb, hmc, hfr⟩ := groupsSlotRel_preserves_free hgrps
    obtain ⟨hp, hs⟩ := pot_sum_eq_of_freeSlots_eq hfr
    have hmc_eq : metaCredit st' = metaCredit st := by unfold metaCredit freeMetaSupply; omega
    have hsc_eq : slotMetaCredit64 st' = slotMetaCredit64 st := by unfold slotMetaCredit64 freeMetaSupply; omega
    refine ⟨by unfold heapPhysUsed clonePoolCredit; rw [hma, hpb, hmc_eq, hp]; omega,
      by unfold heapSlotsUsed mappedGroupCount; rw [hma, hmc]; omega,
      by unfold cloneSlotCredit64; rw [hsc_eq, hs]; omega⟩
  | @rootMmap _ _ cnt' pgLen _ _ prevGroups newG _ hreq_sc _ hmp _ hprev hgrps' hmeta _ _ hchoice =>
    obtain ⟨hpb_prev, hmc_prev, hfr_prev⟩ := groupsSlotRel_preserves_free (st0 := st)
      (st1 := { st' with groups := prevGroups }) hprev
    have hfr_p : ∀ c, ((prevGroups.filter (·.sc == c)).map groupFreeSlots).sum =
        ((st.groups.filter (·.sc == c)).map groupFreeSlots).sum := hfr_prev
    obtain ⟨hmc_d, hsc_d, hma_le⟩ := metaSupplyStep_drop hmeta.1
    have hle : ∀ d, classFreeSlots st d ≤ classFreeSlots st' d := fun d => by
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hfr_p d]; omega
    obtain ⟨hp, hs⟩ := pot_sum_mono_of_freeSlots_le hle
    have hpg_bds : pgLen ≤ 1048576 ∧
        pgLen ≤ Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16)) := by
      rcases hchoice with ⟨hov, rfl⟩ | ⟨_, rfl, _⟩
      · obtain ⟨k, hk5, hce⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
          (inUse := (st.usageByClass.getD sc 0#64).toNat) (by omega)
        rw [hce] at hov
        have hmem : cnt' ∈ [medIterCnt sc k, 2, 3, 5] := by
          rcases (isGuardedCntOverride_iff.mp hov).untyped with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp
        obtain ⟨h1m, hle32⟩ := large_root_pgLen_fin ⟨sc, hsc48⟩ ⟨k, by omega⟩ hsc25 cnt' hmem hov
        refine ⟨h1m, Nat.le_trans hle32 ?_⟩
        simp only [proc_pageAlignUp_eq, Nat.max_def]; split <;> omega
      · refine ⟨by unfold MMAP_THRESHOLD at hreq_lt; simp only [proc_pageAlignUp_eq]; omega,
          by simp only [proc_pageAlignUp_eq, Nat.max_def]; split <;> omega⟩
    have hneed_le := allocSlotPhysNeed_le_mallocPhysCost h1 hreq_lt hsc48 hch.to_or
    have hcost : pgLen + 4096 + 64 ≤ mallocPhysCost req := by
      unfold allocSlotPhysNeed Nat.min at hneed_le
      rw [ite_eq_right (fun h => absurd h (by omega))] at hneed_le; omega
    have hpb1 : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum + pgLen := by
      rw [hgrps', List.map_append, List.sum_append, hpb_prev]; simp [hmp.2]
    have hmc1 : mappedGroupCount st' = mappedGroupCount st + 1 := by
      unfold mappedGroupCount; rw [hgrps', List.filter_append, List.length_append, hmc_prev]
      simp [decide_eq_true hmp.1]
    exact ⟨by unfold heapPhysUsed clonePoolCredit; rw [hpb1]; omega,
      by unfold heapSlotsUsed; rw [hmc1]; omega, by unfold cloneSlotCredit64; omega⟩
  | nested hsc_bounds _ _ _ _ _ _ _ _ _ _ => omega

theorem slottedOpenStep_clone_pot64 {req pe se physRem slotsRem : Nat} {st st'' : MallocngState}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD) (hinv : MallocngStateInv st)
    (hpe_need : mallocPhysCost req ≤ pe) (hse_need : mallocSlotsCost req ≤ se)
    (hstep : SlottedOpenStepAt .gib2 false req pe se st st'' physRem slotsRem) :
    pe + clonePoolCredit st ≤ physRem + clonePoolCredit st'' + amortizedAllocPhys req ∧
    64 * se + cloneSlotCredit64 st ≤
      64 * slotsRem + cloneSlotCredit64 st'' + amortizedAllocSlots64 req := by
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  obtain ⟨hphys_std, hslots_std, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, hdr3, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hhp_eq : heapPhysUsed st'' = heapPhysUsed st' := by
    have hpb_set : ((st'.groups.set gPos g').map GroupDesc.physBytes).sum =
        (st'.groups.map GroupDesc.physBytes).sum := by
      have hs := map_sum_set_eq st'.groups hgPos g' GroupDesc.physBytes
      have heq : g'.physBytes = (st'.groups[gPos]'hgPos).physBytes := rfl; omega
    unfold heapPhysUsed; rw [hst'']; dsimp only [commitUserAllocState]; rw [hpb_set]
  have hhs_eq : heapSlotsUsed st'' = heapSlotsUsed st' := by
    unfold heapSlotsUsed mappedGroupCount; rw [hst'']; dsimp only [commitUserAllocState]
    have hset := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
      (fun x => decide (0 < x.mapPages)) (fun _ => ()) rfl (fun _ => rfl))
    simp only [List.length_map] at hset; rw [hset]
  have hmc_eq : metaCredit st'' = metaCredit st' := by rw [hst'']; rfl
  have hsc_eq : slotMetaCredit64 st'' = slotMetaCredit64 st' := by rw [hst'']; rfl
  have hg'_free : groupFreeSlots g' + 1 = groupFreeSlots g := by
    unfold groupFreeSlots; exact filter_len_set_free_to_nonfree g.slots hidx hsl_free rfl
  have hfr_sc_drop : classFreeSlots st'' sc + 1 = classFreeSlots st' sc := by
    unfold classFreeSlots; rw [hst'']; dsimp only [commitUserAllocState]
    have hg_sc' : (st'.groups[gPos]'hgPos).sc = sc := hg_sc
    rw [← hg_sc']; exact filter_sum_set_sub1 st'.groups hgPos g' rfl hg'_free
  have hfr_ne : ∀ d, d ≠ sc → classFreeSlots st'' d = classFreeSlots st' d := fun d hne => by
    unfold classFreeSlots; rw [hst'']; dsimp only [commitUserAllocState]
    exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g' (·.sc == d) groupFreeSlots
      rfl (fun hb => absurd (beq_iff_eq.mp hb) (by rw [hg_sc]; exact Ne.symm hne)))
  obtain ⟨hp_com, hs_com⟩ := pot_sum_drop1 sc hfr_sc_drop hfr_ne
  have hcom_pot : clonePoolCredit st' ≤ clonePoolCredit st'' + cloneScWeight sc ∧
      cloneSlotCredit64 st' ≤ cloneSlotCredit64 st'' + cloneSlotWeight64 sc := by
    unfold clonePoolCredit cloneSlotCredit64; rw [hmc_eq, hsc_eq]; exact ⟨by omega, by omega⟩
  by_cases h64 : req ≤ 64
  · have hsc5 : sc ≤ 5 := slottedChoice_le_5_of_le_64 h1 h64 hch
    have hisClone : isClonePoolSc sc = true := by unfold isClonePoolSc; simp [hsc5]
    obtain ⟨htr_p, htr_s, _⟩ := allocSlotStepTrace_clone_pot htr hisClone (zeroMaskNoFree_of_inv hinv)
    have hw_sc : cloneScWeight sc = 160 ∧ cloneSlotWeight64 sc = 4 := by
      unfold cloneScWeight cloneSlotWeight64; simp [hsc5]
    have ham : amortizedAllocPhys req = 2048 ∧ amortizedAllocSlots64 req = 4 := by
      unfold amortizedAllocPhys amortizedAllocSlots64; simp [show req ≠ 0 by omega, h64]
    rw [ham.1, ham.2]; rw [hw_sc.1, hw_sc.2] at hcom_pot; exact ⟨by omega, by omega⟩
  · have ham : amortizedAllocPhys req = mallocPhysCost req ∧
        amortizedAllocSlots64 req = 64 * mallocSlotsCost req := by
      unfold amortizedAllocPhys amortizedAllocSlots64; simp [show req ≠ 0 by omega, h64]
    have hm_slots : mallocSlotsCost req = 32 := by unfold mallocSlotsCost; simp [hlt]
    rw [ham.1, ham.2]
    by_cases hsc24 : sc ≤ 24
    · obtain ⟨hd_p, hd_s⟩ := allocSlotStepTrace_any_pot_drop hsc48 htr
      have hd6 := allocSlotMaxDepth_le_6 sc
      obtain ⟨hwp, hws⟩ := cloneWeight_bounds sc
      have hp_need : allocSlotPhysNeed sc req ≤ 118784 := by unfold allocSlotPhysNeed; simp [hsc24]; omega
      have hs_need : allocSlotSlotsNeed sc ≤ 16 := by unfold allocSlotSlotsNeed; omega
      have hm_ge : 134192 ≤ mallocPhysCost req := by
        unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
      rw [hm_slots] at hse_need ⊢; exact ⟨by omega, by omega⟩
    · obtain ⟨hhi_p, hhi_s, hhi_sp⟩ := slotted_hi25_step_pot h1 hlt (by omega) hsc48 hch htr
      have hw0 : cloneScWeight sc = 0 ∧ cloneSlotWeight64 sc = 0 := by
        unfold cloneScWeight cloneSlotWeight64
        simp [show ¬ sc ≤ 5 by omega, show sc ≠ 15 by omega, show sc ≠ 19 by omega, show sc ≠ 23 by omega]
      rw [hw0.1, hw0.2] at hcom_pot; rw [hm_slots] at hse_need ⊢; exact ⟨by omega, by omega⟩

theorem mmap63OpenStep_clone_pot64 {req pe se physRem slotsRem : Nat}
    {st st' : MallocngState} {newG : GroupDesc}
    (hge : MMAP_THRESHOLD ≤ req) (_hse_need : mallocSlotsCost req ≤ se)
    (_hpe_need : mallocPhysCost req ≤ pe)
    (hstep : Mmap63OpenStepAt .gib2 false req pe se st st' newG physRem slotsRem) :
    pe + clonePoolCredit st ≤ physRem + clonePoolCredit st' + amortizedAllocPhys req ∧
    64 * se + cloneSlotCredit64 st ≤
      64 * slotsRem + cloneSlotCredit64 st' + amortizedAllocSlots64 req := by
  obtain ⟨_, _, _, _, _, _, hsc63, _, _, _, _, hgrps', _, _, hout⟩ := hstep
  have h64 : ¬ req ≤ 64 := by unfold MMAP_THRESHOLD at hge; omega
  have ham : amortizedAllocPhys req = mallocPhysCost req ∧
      amortizedAllocSlots64 req = 64 * mallocSlotsCost req := by
    unfold amortizedAllocPhys amortizedAllocSlots64; simp [show req ≠ 0 by omega, h64]
  have hm_phys : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hm_slots : mallocSlotsCost req = 12 := by unfold mallocSlotsCost; simp [Nat.not_lt.mpr hge]
  have hfr_eq : ∀ d, d ∈ cloneTrackedClasses → classFreeSlots st' d = classFreeSlots st d :=
    fun d hd => by
      have hne : newG.sc ≠ d := by rw [hsc63]; unfold MMAP_SC; simp [cloneTrackedClasses] at hd; omega
      unfold classFreeSlots; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
      simp [beq_false_of_ne hne]
  have hsum_p :
      (cloneTrackedClasses.map (fun d => cloneScWeight d * min 32 (classFreeSlots st' d))).sum =
      (cloneTrackedClasses.map (fun d => cloneScWeight d * min 32 (classFreeSlots st d))).sum :=
    congrArg List.sum (List.map_congr_left fun d hd => by rw [hfr_eq d hd])
  have hsum_s :
      (cloneTrackedClasses.map (fun d => cloneSlotWeight64 d * min 32 (classFreeSlots st' d))).sum =
      (cloneTrackedClasses.map (fun d => cloneSlotWeight64 d * min 32 (classFreeSlots st d))).sum :=
    congrArg List.sum (List.map_congr_left fun d hd => by rw [hfr_eq d hd])
  rw [ham.1, ham.2, hm_phys, hm_slots] at *
  unfold clonePoolCredit cloneSlotCredit64 metaCredit slotMetaCredit64 freeMetaSupply
  rw [hsum_p, hsum_s]
  rcases hout with ⟨_, _, _, _, _⟩ | ⟨_, hf0, ha0, _, hf', ha', _, _, _, _⟩
  · exact ⟨by omega, by omega⟩
  · rw [hf0, ha0, hf', ha']; simp only [List.length_nil]; exact ⟨by omega, by omega⟩

/-! ## 3. Unified `CodecCloneHeap64` & Amortized `__rust_alloc` Contracts -/

@[expose] def CodecClonePred64 (remPhys remSlots64 : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    CLONE_WARMUP_PHYS + remPhys ≤ pe + clonePoolCredit st ∧
    64 * CLONE_WARMUP_SLOTS + remSlots64 ≤ 64 * se + cloneSlotCredit64 st ∧
    Gib2IfacePred st pa pe sa se

@[expose] def CodecCloneHeap64 (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor remPhys remSlots64 : Nat) : SepProp :=
  MallocngHeapPAt .gib2 (CodecClonePred64 remPhys remSlots64) γ pl paFloor saFloor

theorem enter_codecCloneHeap64 (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor remPhys remSlots64 : Nat) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + CLONE_WARMUP_PHYS + remPhys)
      (saFloor + CLONE_WARMUP_SLOTS + (remSlots64 + 63) / 64) ⊢
      CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64 :=
  mallocngHeapP_rebudget fun _ pe1 se1 _ hgib =>
    ⟨pe1 + CLONE_WARMUP_PHYS + remPhys, se1 + CLONE_WARMUP_SLOTS + (remSlots64 + 63) / 64,
      by omega, by omega, by unfold CodecClonePred64; unfold Gib2IfacePred at hgib ⊢; exact ⟨by omega, by omega, by omega⟩⟩

theorem codecCloneHeap64_mono (γ : GName) (pl : LinkPlacement)
    {paFloor paFloor' saFloor saFloor' remPhys remPhys' remSlots64 remSlots64' : Nat}
    (hpa : paFloor' ≤ paFloor) (hsa : saFloor' ≤ saFloor)
    (hrp : remPhys' ≤ remPhys) (hrs : remSlots64' ≤ remSlots64) :
    CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64 ⊢
      CodecCloneHeap64 γ pl paFloor' saFloor' remPhys' remSlots64' :=
  mallocngHeapP_rebudget fun _ pe1 se1 _ ⟨hp, hs, hgib⟩ =>
    ⟨pe1 + (paFloor - paFloor'), se1 + (saFloor - saFloor'), by omega, by omega,
      by unfold CodecClonePred64; unfold Gib2IfacePred at hgib ⊢; exact ⟨by omega, by omega, by omega⟩⟩

theorem exit_codecCloneHeap64 (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor remPhys remSlots64 : Nat) :
    CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64 ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + remPhys) (saFloor + remSlots64 / 64) :=
  mallocngHeapP_rebudget fun st pe1 se1 _ ⟨hp, hs, hgib⟩ => by
    have hcp := clonePoolCredit_le st; have hcs := cloneSlotCredit64_le st
    unfold CLONE_WARMUP_PHYS at hp; unfold CLONE_WARMUP_SLOTS at hs
    unfold Gib2IfacePred at hgib ⊢
    exact ⟨pe1 - remPhys, se1 - remSlots64 / 64, by omega, by omega, by omega⟩

@[expose] def rdlAllocAmortizedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat; let align := rb.x1.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      amortizedAllocPhys req ≤ physAvail ∧ amortizedAllocSlots req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - amortizedAllocPhys req) (slotsAvail - amortizedAllocSlots req)

@[simp] theorem rdlAllocAmortizedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    (rdlAllocAmortizedSpec heap block pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocAmortizedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    (rdlAllocAmortizedSpec heap block pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def rdlAllocAmortized64Spec (heap64 : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail64 : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat; let align := rb.x1.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      amortizedAllocPhys req ≤ physAvail ∧ amortizedAllocSlots64 req ≤ slotsAvail64⌝ ∗
    heap64 physAvail slotsAvail64
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap64 (physAvail - amortizedAllocPhys req) (slotsAvail64 - amortizedAllocSlots64 req)

@[simp] theorem rdlAllocAmortized64Spec_frameX16 (heap64 : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa64 sn : Nat) :
    (rdlAllocAmortized64Spec heap64 block pa sa64 sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocAmortized64Spec_frameX30 (heap64 : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa64 sn : Nat) :
    (rdlAllocAmortized64Spec heap64 block pa sa64 sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def rdlAllocStd64Spec (heap64 : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail64 : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat; let align := rb.x1.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ 64 * mallocSlotsCost req ≤ slotsAvail64⌝ ∗
    heap64 physAvail slotsAvail64
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap64 (physAvail - mallocPhysCost req) (slotsAvail64 - 64 * mallocSlotsCost req)

@[simp] theorem rdlAllocStd64Spec_frameX16 (heap64 : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa64 sn : Nat) :
    (rdlAllocStd64Spec heap64 block pa sa64 sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocStd64Spec_frameX30 (heap64 : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa64 sn : Nat) :
    (rdlAllocStd64Spec heap64 block pa sa64 sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rdl_alloc_std_of_amortized {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa sn : Nat}
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (ham : AbiCallOk onExit entry ctx (rdlAllocAmortizedSpec heap block pa sa sn)) :
    AbiCallOk onExit entry ctx (rdlAllocSpec heap block pa sa sn) := by
  refine AbiCallOk.conseq (spec := rdlAllocAmortizedSpec heap block pa sa sn)
    (spec' := rdlAllocSpec heap block pa sa sn) (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_) ham
  · dsimp only [rdlAllocSpec, rdlAllocAmortizedSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hp, hs⟩ => ?_
    have hm_p := amortizedAllocPhys_le_mallocPhysCost rb.x0.toNat
    have hm_s := amortizedAllocSlots_le_mallocSlotsCost rb.x0.toNat
    simp only [show rb.x0.toNat ≠ 0 by omega, ↓reduceIte] at hm_p hm_s
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, Nat.le_trans hm_p hp, Nat.le_trans hm_s hs⟩ Entails.rfl
  · dsimp only [rdlAllocSpec, rdlAllocAmortizedSpec]
    have hm_p := amortizedAllocPhys_le_mallocPhysCost rb.x0.toNat
    have hm_s := amortizedAllocSlots_le_mallocSlotsCost rb.x0.toNat
    by_cases hz : rb.x0.toNat = 0
    · simp only [hz, amortizedAllocPhys, amortizedAllocSlots, ↓reduceIte, Nat.sub_zero]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (hmono (Nat.sub_le _ _) (Nat.sub_le _ _))))
    · simp only [hz, ↓reduceIte] at hm_p hm_s
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (hmono (by omega) (by omega))))

theorem rdl_alloc_std64_of_amortized64 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap64 : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa64 sn : Nat}
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap64 pa0 sa0 ⊢ heap64 pa' sa')
    (ham : AbiCallOk onExit entry ctx (rdlAllocAmortized64Spec heap64 block pa sa64 sn)) :
    AbiCallOk onExit entry ctx (rdlAllocStd64Spec heap64 block pa sa64 sn) := by
  refine AbiCallOk.conseq (spec := rdlAllocAmortized64Spec heap64 block pa sa64 sn)
    (spec' := rdlAllocStd64Spec heap64 block pa sa64 sn) (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_) ham
  · dsimp only [rdlAllocStd64Spec, rdlAllocAmortized64Spec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hp, hs⟩ => ?_
    have hm_p := amortizedAllocPhys_le_mallocPhysCost rb.x0.toNat
    have hm_s := amortizedAllocSlots64_le_mallocSlotsCost rb.x0.toNat
    simp only [show rb.x0.toNat ≠ 0 by omega, ↓reduceIte] at hm_p hm_s
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, Nat.le_trans hm_p hp, Nat.le_trans hm_s hs⟩ Entails.rfl
  · dsimp only [rdlAllocStd64Spec, rdlAllocAmortized64Spec]
    have hm_p := amortizedAllocPhys_le_mallocPhysCost rb.x0.toNat
    have hm_s := amortizedAllocSlots64_le_mallocSlotsCost rb.x0.toNat
    by_cases hz : rb.x0.toNat = 0
    · simp only [hz, amortizedAllocPhys, amortizedAllocSlots64, ↓reduceIte, Nat.sub_zero]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (hmono (Nat.sub_le _ _) (Nat.sub_le _ _))))
    · simp only [hz, ↓reduceIte] at hm_p hm_s
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (hmono (by omega) (by omega))))

/-- Parametric zero-floor clone-pool predicate parameterized by `warmupPhys ≥ 295168`,
subsuming both `SmallClonePoolPred` (`295,168` B) and `CodecCloneHeap64` (`1,310,720` B). -/
@[expose] def CloneZeroPred64 (warmupPhys paFloor saFloor remPhys remSlots64 : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    pa = 0 ∧ sa = 0 ∧
    paFloor + warmupPhys + remPhys ≤ pe + clonePoolCredit st ∧
    64 * (saFloor + CLONE_WARMUP_SLOTS) + remSlots64 ≤ 64 * se + cloneSlotCredit64 st ∧
    Gib2IfacePred st pa pe sa se

theorem malloc_cloneZero64_req_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (warmupPhys paFloor saFloor req remPhys remSlots64 : Nat) (hw : 295168 ≤ warmupPhys)
    (_h1 : 1 ≤ req) (_hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : amortizedAllocPhys req ≤ remPhys) (hsa : amortizedAllocSlots64 req ≤ remSlots64) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib64 (· = req)
        (MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor remPhys remSlots64) γ pl 0 0)
        (MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor
          (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req)) γ pl 0 0)
        (MallocngBlock γ) 4880) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  have hm' : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := hm
  by_cases h1g : req ≤ 2 ^ 30
  · have hzero : AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocOpenPoolStepSpecAt .gib2 (· = req)
          (MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor remPhys remSlots64) γ pl 0 0)
          (MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor
            (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req)) γ pl 0 0)
          (MallocngBlock γ) 4880) := by
      refine malloc_open_pool_step_sym_ok_at (vg := .gib2)
        (P := CloneZeroPred64 warmupPhys paFloor saFloor remPhys remSlots64)
        (Q := CloneZeroPred64 warmupPhys paFloor saFloor
          (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req))
        (reqCond := (· = req)) (γ := γ) hplM deps hm' ?_ ?_ ?_ (hmeta_guard := fun _ _ _ _ _ _ _ _ _ _ => trivial)
      · intro st pe se r hr1 _ hreq_eq _ ⟨_, _, hp_pot, hs_pot, _⟩
        subst hreq_eq; have hcp := clonePoolCredit_le st; have hcs := cloneSlotCredit64_le st
        unfold CLONE_WARMUP_SLOTS at hs_pot
        by_cases h64 : r ≤ 64
        · have hlt : r < MMAP_THRESHOLD := by unfold MMAP_THRESHOLD; omega
          have hmp : mallocPhysCost r ≤ 134144 := by
            unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
          have hms : mallocSlotsCost r = 32 := by unfold mallocSlotsCost; simp [hlt]
          exact ⟨by omega, by omega⟩
        · have ham : amortizedAllocPhys r = mallocPhysCost r ∧
              amortizedAllocSlots64 r = 64 * mallocSlotsCost r := by
            unfold amortizedAllocPhys amortizedAllocSlots64; simp [show r ≠ 0 by omega, h64]
          exact ⟨by omega, by omega⟩
      · intro st st'' pe se r physRem slotsRem hr1 hr_lt hreq_eq hinv _ ⟨_, _, hp_pot, hs_pot, hgib⟩ hstep
        subst hreq_eq; have hcp := clonePoolCredit_le st; have hcs := cloneSlotCredit64_le st
        unfold CLONE_WARMUP_SLOTS at hs_pot
        have hbud : mallocPhysCost r ≤ pe ∧ mallocSlotsCost r ≤ se := by
          by_cases h64 : r ≤ 64
          · have hmp : mallocPhysCost r ≤ 134144 := by
              unfold mallocPhysCost; simp only [hr_lt, ↓reduceIte, Nat.min_def]; split <;> omega
            have hms : mallocSlotsCost r = 32 := by unfold mallocSlotsCost; simp [hr_lt]
            exact ⟨by omega, by omega⟩
          · have ham : amortizedAllocPhys r = mallocPhysCost r ∧
                amortizedAllocSlots64 r = 64 * mallocSlotsCost r := by
              unfold amortizedAllocPhys amortizedAllocSlots64; simp [show r ≠ 0 by omega, h64]
            exact ⟨by omega, by omega⟩
        obtain ⟨hstep_p, hstep_s⟩ := slottedOpenStep_clone_pot64 hr1 hr_lt hinv hbud.1 hbud.2 hstep
        have hgib' := gib2IfacePred_slotted_zero hr1 hr_lt hgib hstep
        unfold CloneZeroPred64 CLONE_WARMUP_SLOTS; exact ⟨rfl, rfl, by omega, by omega, hgib'⟩
      · intro st st' newG pe se r physRem slotsRem hge _ hreq_eq _ _ ⟨_, _, hp_pot, hs_pot, hgib⟩ hstep
        subst hreq_eq; have h64 : ¬ r ≤ 64 := by unfold MMAP_THRESHOLD at hge; omega
        have ham : amortizedAllocPhys r = mallocPhysCost r ∧
            amortizedAllocSlots64 r = 64 * mallocSlotsCost r := by
          unfold amortizedAllocPhys amortizedAllocSlots64; simp [show r ≠ 0 by omega, h64]
        have hcp := clonePoolCredit_le st; have hcs := cloneSlotCredit64_le st
        unfold CLONE_WARMUP_SLOTS at hs_pot
        obtain ⟨hstep_p, hstep_s⟩ := mmap63OpenStep_clone_pot64 hge (by omega) (by omega) hstep
        have hgib' := gib2IfacePred_mmap_zero hge (by omega) hgib hstep
        unfold CloneZeroPred64 CLONE_WARMUP_SLOTS; exact ⟨rfl, rfl, by omega, by omega, hgib'⟩
    refine AbiCallOk.conseq
      (spec := mallocOpenPoolStepSpecAt .gib2 (· = req)
        (MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor remPhys remSlots64) γ pl 0 0)
        (MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor
          (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req)) γ pl 0 0)
        (MallocngBlock γ) 4880)
      (Nat.le_refl 4880) (fun rb => ?_) (fun _ _ => Entails.rfl) hzero
    dsimp only [mallocOpenPoolStepSpecAt]
    refine pure_sepConj_elim_left fun ⟨hr1, _, hreq⟩ =>
      pure_sepConj_intro_left ⟨hr1, by rw [hreq, maxMallocReqAt_gib2]; exact h1g, hreq⟩ Entails.rfl
  · have h64 : ¬ req ≤ 64 := by omega
    have ham : amortizedAllocPhys req = mallocPhysCost req ∧
        amortizedAllocSlots64 req = 64 * mallocSlotsCost req := by
      unfold amortizedAllocPhys amortizedAllocSlots64; simp [show req ≠ 0 by omega, h64]
    let Pin : HeapStatePred := fun st pa pe sa se =>
      pa = mallocPhysCost req ∧ sa = mallocSlotsCost req ∧
      paFloor + warmupPhys + (remPhys - mallocPhysCost req) ≤ pe + clonePoolCredit st ∧
      64 * (saFloor + CLONE_WARMUP_SLOTS) + (remSlots64 - 64 * mallocSlotsCost req) ≤
        64 * se + cloneSlotCredit64 st ∧
      Gib2IfacePred st pa pe sa se
    have hbig := malloc_req_pq_sym_ok_at (vg := .gib2) (P := Pin)
      (Q := CloneZeroPred64 warmupPhys paFloor saFloor
        (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req))
      (γ := γ) hplM deps hm' req (mallocPhysCost req) (mallocSlotsCost req)
      (fun _ _ _ _ _ _ _ hlt => by unfold MMAP_THRESHOLD at hlt; omega)
      (fun st st' newG pe se physRem slotsRem hge _ _ _ _ _ ⟨_, _, hp_pot, hs_pot, hgib⟩ hstep => by
        obtain ⟨hstep_p, hstep_s⟩ := mmap63OpenStep_clone_pot64 hge
          (Nat.le_add_right _ _) (Nat.le_add_right _ _) hstep
        have hgib' := gib2IfacePred_mmap hge (Nat.le_refl _) hgib hstep
        simp only [Nat.sub_self, Nat.sub_zero, ham.1, ham.2] at hgib' ⊢
        exact ⟨rfl, rfl, by omega, by omega, hgib'⟩)
      (fun hge _ hpc _ _ _ _ _ ⟨_, _, _, _, hgib⟩ =>
        req_le_maxMmapSlotReqAt_gib2 hge hpc (gib2IfacePred_slot_bound hgib))
      (hmeta_guard := fun _ _ _ _ _ _ => trivial)
    intro rb cap hsp hle
    dsimp only [mallocOpenPoolStepSpecAt]
    refine Reaches.mono_pre
      (P' := ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ VerifiedLibraries.Mallocng.maxMallocReqAt .gib64 ∧ rb.x0.toNat = req⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          MallocngHeapPAt .gib2 (CloneZeroPred64 warmupPhys paFloor saFloor remPhys remSlots64) γ pl 0 0))
      (by sep_perm) (Reaches.pure_left fun ⟨_, _, hreq⟩ => ?_)
    refine Reaches.conseq ?_ ?_ (hbig rb cap hsp hle)
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [mallocReqStepSpec]
      refine pure_sepConj_intro_left ⟨hreq, _h1, _hmax, Nat.le_refl _, Nat.le_refl _⟩ ?_
      refine mallocngHeapP_rebudget fun st pe1 se1 _ ⟨_, _, hp, hs, hgib⟩ => ?_
      have hcp := clonePoolCredit_le st; have hcs := cloneSlotCredit64_le st; dsimp only [Pin]
      rw [ham.1] at hpa; rw [ham.2] at hsa; unfold CLONE_WARMUP_SLOTS at hs ⊢
      unfold Gib2IfacePred at hgib ⊢
      exact ⟨pe1 - mallocPhysCost req, se1 - mallocSlotsCost req,
        by omega, by omega, rfl, rfl, by omega, by omega, by omega⟩
    · intro _
      refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocReqStepSpec, VerifiedLibraries.Mallocng.mallocNonOomSpec, mallocOpenPoolStepSpecAt]
      rw [hreq, Nat.sub_self, Nat.sub_self]; exact Entails.rfl

theorem rdl_alloc_of_malloc_open64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (cond : Nat → Prop)
    (hmalloc : ∀ req, 1 ≤ req → req ≤ MAX_MALLOC_REQ → cond req →
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocOpenPoolStepSpecAt .gib64 (· = req) heapIn (heapOut req) block 4880)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      { stackNeed := 4880
        pre := fun rb =>
          let req := rb.x0.toNat; let align := rb.x1.toNat
          ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧ cond req⌝ ∗ heapIn
        post := fun rb rb' =>
          let req := rb.x0.toNat; let ptr := rb'.x0
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗ block ptr req ∗ heapOut req } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only
  refine Reaches.mono_pre (P' :=
      ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
        cond rb.x0.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗ heapIn))
    (by sep_perm) (Reaches.pure_left fun ⟨h1, hmax, hal16, halReq, hc⟩ => ?_)
  sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hcall := hmalloc rb.x0.toNat h1 hmax hc
      sym_call hcall

private theorem codecCloneHeap64_iff_zero (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor remPhys remSlots64 : Nat) :
    (CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64 ⊢
      MallocngHeapPAt .gib2 (CloneZeroPred64 CLONE_WARMUP_PHYS paFloor saFloor remPhys remSlots64) γ pl 0 0) ∧
    (MallocngHeapPAt .gib2 (CloneZeroPred64 CLONE_WARMUP_PHYS paFloor saFloor remPhys remSlots64) γ pl 0 0 ⊢
      CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64) :=
  ⟨mallocngHeapP_rebudget fun _ pe1 se1 _ ⟨hp, hs, hgib⟩ =>
    ⟨paFloor + pe1, saFloor + se1, by omega, by omega, rfl, rfl, by omega, by omega,
      by unfold Gib2IfacePred at hgib ⊢; omega⟩,
   mallocngHeapP_rebudget fun st pe2 se2 _ ⟨_, _, hp, hs, hgib⟩ => by
    have hcp := clonePoolCredit_le st; have hcs := cloneSlotCredit64_le st
    unfold CLONE_WARMUP_PHYS at hp; unfold CLONE_WARMUP_SLOTS at hs
    refine ⟨pe2 - paFloor, se2 - saFloor, by omega, by omega, ?_⟩
    unfold CodecClonePred64 CLONE_WARMUP_PHYS CLONE_WARMUP_SLOTS
    unfold Gib2IfacePred at hgib ⊢; exact ⟨by omega, by omega, by omega⟩⟩

theorem malloc_cloneHeap64_req_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (paFloor saFloor req remPhys remSlots64 : Nat)
    (h1 : 1 ≤ req) (hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : amortizedAllocPhys req ≤ remPhys) (hsa : amortizedAllocSlots64 req ≤ remSlots64) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib64 (· = req)
        (CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64)
        (CodecCloneHeap64 γ pl paFloor saFloor
          (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req))
        (MallocngBlock γ) 4880) := by
  refine AbiCallOk.conseq (Nat.le_refl 4880) (fun _ => ?_) (fun _ _ => ?_)
    (malloc_cloneZero64_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
      CLONE_WARMUP_PHYS paFloor saFloor req remPhys remSlots64 (by decide) h1 hmax hpa hsa)
  · dsimp only [mallocOpenPoolStepSpecAt]
    exact sepConj_mono_right _ (codecCloneHeap64_iff_zero γ pl paFloor saFloor remPhys remSlots64).1
  · dsimp only [mallocOpenPoolStepSpecAt]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (codecCloneHeap64_iff_zero γ pl paFloor saFloor
        (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req)).2))

theorem rdl_alloc_cloneHeap64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (paFloor saFloor remPhys remSlots64 : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocAmortized64Spec (CodecCloneHeap64 γ pl paFloor saFloor) (MallocngBlock γ)
        remPhys remSlots64 4880) := by
  refine AbiCallOk.conseq (Nat.le_refl 4880) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (rdl_alloc_of_malloc_open64_ok hrdl hven
      (CodecCloneHeap64 γ pl paFloor saFloor remPhys remSlots64)
      (fun req => CodecCloneHeap64 γ pl paFloor saFloor
        (remPhys - amortizedAllocPhys req) (remSlots64 - amortizedAllocSlots64 req))
      (MallocngBlock γ)
      (fun req => amortizedAllocPhys req ≤ remPhys ∧ amortizedAllocSlots64 req ≤ remSlots64)
      (fun req h1 hmax ⟨hpa, hsa⟩ =>
        malloc_cloneHeap64_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
          paFloor saFloor req remPhys remSlots64 h1 hmax hpa hsa))
  dsimp only [rdlAllocAmortized64Spec]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl

theorem rust_alloc_amortized64_cloneHeap_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (paFloor saFloor remPhys remSlots64 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocAmortized64Spec (CodecCloneHeap64 γ pl paFloor saFloor) (MallocngBlock γ)
        remPhys remSlots64 4880) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  exact rdl_alloc_cloneHeap64_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hrdl hplR.ven_rdl_alloc hm paFloor saFloor remPhys remSlots64

theorem rust_alloc_std64_cloneHeap_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (paFloor saFloor remPhys remSlots64 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocStd64Spec (CodecCloneHeap64 γ pl paFloor saFloor) (MallocngBlock γ)
        remPhys remSlots64 4880) :=
  rdl_alloc_std64_of_amortized64
    (fun hp hs => codecCloneHeap64_mono γ pl (Nat.le_refl _) (Nat.le_refl _) hp hs)
    (rust_alloc_amortized64_cloneHeap_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplR hrt hm paFloor saFloor remPhys remSlots64)

end LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
