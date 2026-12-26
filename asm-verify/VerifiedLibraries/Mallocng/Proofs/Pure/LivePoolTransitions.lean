/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.LivePoolBounds

/-!
# Pure Transitions for the Parametric Live-Occupancy Recycling Pool (`VerifiedLibraries.Mallocng.Proofs.Pure.LivePoolTransitions`)

Defines `LivePoolStateInv cfg liveBytes liveBlocks` and proves its initialization,
pre-call headroom, and transition closure across all five `mallocng` heap mutations:
- slotted allocation (`LivePoolStateInv_alloc_slotted`),
- individual `sc = 63` `mmap` allocation (`LivePoolStateInv_alloc_mmap63`),
- `free` with automatic `req ≤ liveBytes ∧ 1 ≤ liveBlocks` extraction and full
  `(req, 1)` credit restoration (`LivePoolStateInv_free`),
- in-place slotted `realloc` (`LivePoolStateInv_realloc_in_place`), and
- `sc = 63` `mremap` `realloc` (`LivePoolStateInv_realloc_mremap`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Small Private List & Arithmetic Helpers -/

private theorem pageAlignUp_mono {a b : Nat} (h : a ≤ b) :
    Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

private theorem list_map_sum_set {α : Type} (f : α → Nat) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (v : α),
      ((xs.set i v).map f).sum + f (xs[i]'hi) = (xs.map f).sum + f v
  | [], _, hi, _ => nomatch hi
  | x :: tl, 0, _, v => by simp [List.set]; omega
  | x :: tl, i + 1, hi, v => by
    have ih := list_map_sum_set f tl (Nat.lt_of_succ_lt_succ hi) v
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

private theorem list_le_sum_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | [], _, h => nomatch h
  | _ :: tl, x, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := list_le_sum_of_mem ht; simp only [List.sum_cons]; omega

private theorem list_filter_true {α : Type} : ∀ (xs : List α), xs.filter (fun _ => true) = xs
  | [] => rfl
  | _ :: tl => by simp [list_filter_true tl]

private theorem nodup_len_insert_all {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup) (hfresh : a ∉ xs)
    (hmem : ∀ x, x ∈ ys ↔ x = a ∨ x ∈ xs) :
    ys.length = xs.length + 1 := by
  have h := nodup_filter_len_insert (fun _ => true) (fun _ => true) hnd_x hnd_y hfresh hmem (fun _ _ => rfl)
  rw [list_filter_true, list_filter_true] at h
  simpa using h

private theorem nodup_len_erase_all {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup) (hin : a ∈ xs)
    (hmem : ∀ x, x ∈ ys ↔ x ∈ xs ∧ x ≠ a) :
    ys.length + 1 = xs.length := by
  have h := nodup_filter_len_erase (fun _ => true) (fun _ => true) hnd_x hnd_y hin hmem (fun _ _ => rfl)
  rw [list_filter_true, list_filter_true] at h
  simpa using h

private theorem list_filter_set_len_eq {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (v : α),
      p v = p (xs[i]'hi) → ((xs.set i v).filter p).length = (xs.filter p).length
  | [], _, hi, _, _ => nomatch hi
  | x :: tl, 0, _, v, hp => by
    simp only [List.getElem_cons_zero] at hp
    cases hpx : p x <;> simp [List.set, hp, hpx]
  | x :: tl, i + 1, hi, v, hp => by
    have ih := list_filter_set_len_eq p tl (Nat.lt_of_succ_lt_succ hi) v hp
    simp only [List.set_cons_succ, List.filter_cons]
    cases p x <;> simp [ih]

private theorem mem_set_cases {α : Type} {xs : List α} {i : Nat} {v x : α}
    (hx : x ∈ xs.set i v) : x = v ∨ x ∈ xs := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  by_cases hji : j = i
  · subst hji; left; exact List.getElem_set_self _
  · right; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _

/-! ## 2. `LivePoolStateInv`, Initial Witness, & Headroom -/

/-- Pure 100%-live-recycled `mallocng` state invariant parameterized by `cfg : LivePoolBounds`
    and simultaneously live `(liveBytes, liveBlocks)` bounds (zero monotonic history counters). -/
structure LivePoolStateInv (cfg : LivePoolBounds) (liveBytes liveBlocks : Nat)
    (st : MallocngState) (physAvail physExtra slotsAvail slotsExtra : Nat) : Prop where
  state_inv       : MallocngStateInv st
  pool_inv        : PoolStructInv st
  phys_conserved  : cfg.physInit ≤ physAvail + physExtra + heapPhysUsed st
  slots_conserved : cfg.slotsInit ≤ slotsAvail + slotsExtra + heapSlotsUsed st
  meta_areas_le   : st.metaAreas.length ≤ cfg.maxMetaAreas
  root_phys_ok    : ∀ g ∈ st.groups, RootGroupPhysBounded g
  slotted_req_ok  : ∀ g ∈ st.groups, SlottedMinReqOk g
  mmap63_req_ge   : ∀ g ∈ st.groups, g.sc = MMAP_SC → ∀ req ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ req
  live_blocks_le  : (allUserAllocIds st).length ≤ liveBlocks
  live_bytes_le   : liveUserAllocByteSum st ≤ liveBytes

/-- @[inv_witness LivePoolStateInv reachable]
    Initial `.bss` `MallocngState.empty` satisfies `LivePoolStateInv cfg 0 0`. -/
theorem LivePoolStateInv_init (cfg : LivePoolBounds) {brk0 : BitVec 64}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT)
    (hphys : cfg.physInit ≤ physAvail + physExtra)
    (hslots : cfg.slotsInit ≤ slotsAvail + slotsExtra) :
    LivePoolStateInv cfg 0 0 (.empty brk0) physAvail physExtra slotsAvail slotsExtra where
  state_inv := MallocngStateInv_init hmin hlim
  pool_inv := PoolStructInv_empty brk0
  phys_conserved := by simp [heapUsed_empty]; omega
  slots_conserved := by simp [heapUsed_empty]; omega
  meta_areas_le := by simp [MallocngState.empty]
  root_phys_ok := by intro _ hg; simp [MallocngState.empty] at hg
  slotted_req_ok := by intro _ hg; simp [MallocngState.empty] at hg
  mmap63_req_ge := by intro _ hg; simp [MallocngState.empty] at hg
  live_blocks_le := by simp [allUserAllocIds, MallocngState.empty]
  live_bytes_le := by simp [liveUserAllocByteSum, MallocngState.empty]

theorem LivePoolStateInv.shiftMono (cfg : LivePoolBounds) (lb lk : Nat) :
    ∀ (st : MallocngState) (pa1 pa2 pe sa1 sa2 se : Nat),
      pa2 ≤ pa1 → sa2 ≤ sa1 →
      LivePoolStateInv cfg lb lk st pa1 pe sa1 se →
      LivePoolStateInv cfg lb lk st pa2 (pa1 - pa2 + pe) sa2 (sa1 - sa2 + se) := by
  intro st pa1 pa2 pe sa1 sa2 se _ _ h
  exact { h with
    phys_conserved := by have := h.phys_conserved; omega
    slots_conserved := by have := h.slots_conserved; omega }

theorem LivePoolStateInv.rebudget_zero {cfg : LivePoolBounds} {lb lk : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : LivePoolStateInv cfg lb lk st pa pe sa se) :
    LivePoolStateInv cfg lb lk st 0 (pa + pe) 0 (sa + se) :=
  { h with
    phys_conserved := Nat.le_trans h.phys_conserved (by omega)
    slots_conserved := Nat.le_trans h.slots_conserved (by omega) }

theorem LivePoolStateInv.weaken_live {cfg : LivePoolBounds} {lb lb' lk lk' : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (hlb : lb ≤ lb') (hlk : lk ≤ lk')
    (h : LivePoolStateInv cfg lb lk st pa pe sa se) :
    LivePoolStateInv cfg lb' lk' st pa pe sa se :=
  { h with
    live_blocks_le := Nat.le_trans h.live_blocks_le hlk
    live_bytes_le := Nat.le_trans h.live_bytes_le hlb }

/-- Whenever `cfg.Valid` and `(lb, lk)` are within `(cfg.maxLiveBytes, cfg.maxLiveBlocks)`,
    `(pa + pe, sa + se)` guarantees full `malloc` and `realloc` headroom for any `req ≤ cfg.maxSingleReq`. -/
theorem LivePoolStateInv.pre_call_headroom {cfg : LivePoolBounds} {lb lk : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (hvalid : cfg.Valid) (hlb : lb ≤ cfg.maxLiveBytes) (hlk : lk ≤ cfg.maxLiveBlocks)
    (h : LivePoolStateInv cfg lb lk st pa pe sa se) :
    ∀ req, req ≤ cfg.maxSingleReq →
      req ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost req ≤ reallocPhysCost req ∧
      mallocSlotsCost req ≤ reallocSlotsCost req ∧
      reallocPhysCost req ≤ pa + pe ∧
      reallocSlotsCost req ≤ sa + se := by
  obtain ⟨hmax_req, _, _, hphys_fit, hslots_fit⟩ := hvalid
  obtain ⟨_, _, _, _, hphys_used, hslots_used⟩ :=
    live_groups_resource_bounds h.state_inv h.pool_inv h.root_phys_ok h.slotted_req_ok h.mmap63_req_ge
  have hbody_le : livePoolBodyPhysBound (allUserAllocIds st).length (liveUserAllocByteSum st) ≤
      livePoolBodyPhysBound cfg.maxLiveBlocks cfg.maxLiveBytes :=
    livePoolBodyPhysBound_mono (Nat.le_trans h.live_blocks_le hlk) (Nat.le_trans h.live_bytes_le hlb)
  have hma := h.meta_areas_le
  have hpc := h.phys_conserved
  have hsc := h.slots_conserved
  have hkl := Nat.le_trans h.live_blocks_le hlk
  intro req hreq
  have hrc_p := reallocPhysCost_le_max_headroom hreq
  have hrc_s := reallocSlotsCost_le_36 req
  exact ⟨by omega, mallocPhysCost_le_reallocPhysCost req, mallocSlotsCost_le_reallocSlotsCost req,
    by omega, by omega⟩

/-! ## 3. Allocation, Deallocation, & Reallocation Transitions -/

private theorem rootGroupPhysBounded_of_slotRel {gs0 gs1 : List GroupDesc}
    (hrel : GroupsSlotRel gs0 gs1) (hroot0 : ∀ g ∈ gs0, RootGroupPhysBounded g) :
    ∀ g ∈ gs1, RootGroupPhysBounded g := fun g hg => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hi0 : i < gs0.length := hrel.1 ▸ hi
  have hr := hrel.2 i hi hi0
  intro h48 hmp
  have hpb : (gs1[i]'hi).physBytes = (gs0[i]'hi0).physBytes := by
    unfold GroupDesc.physBytes; rw [hr.2.2.2.1]
  rw [hr.2.1, hpb]
  exact hroot0 _ (List.getElem_mem hi0) (hr.2.1 ▸ h48) (hr.2.2.2.1 ▸ hmp)

private theorem rootGroupPhysBounded_of_trace_fit {sc req : Nat} {st0 st1 : MallocngState}
    (htr : AllocSlotStepTrace sc req st0 st1)
    (hroot0 : ∀ g ∈ st0.groups, RootGroupPhysBounded g)
    (hfit1 : ∀ g ∈ st1.groups, g.sc < 48 → 0 < g.mapPages →
      (g.lastIdx + 1) * g.stride ≤ 0xfffff ∨ g.lastIdx = 0) :
    ∀ g ∈ st1.groups, RootGroupPhysBounded g := by
  induction htr with
  | reuse hgrps _ _ => exact rootGroupPhysBounded_of_slotRel hgrps hroot0
  | @rootMmap sc' req' cnt' pgLen stA stB prevGroups newG hsc hreq_sc hcnt' hmp hng hprev hgrps' _ _ _ hchoice =>
    intro g hg
    rw [hgrps', List.mem_append, List.mem_singleton] at hg
    rcases hg with hg_prev | rfl
    · exact rootGroupPhysBounded_of_slotRel hprev hroot0 g hg_prev
    · have hfit_new := hfit1 g (by rw [hgrps']; simp) (hng.1 ▸ hsc.2) hmp.1
      have hpg_le : pgLen ≤ Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc' + 16) := by
        rcases hchoice with ⟨_, rfl⟩ | ⟨rfl, rfl, _⟩
        · exact Nat.le_refl _
        · exact pageAlignUp_mono (by omega)
      have hfit_or : cnt' * sizeClassStride sc' ≤ 0xfffff ∨ cnt' = 1 := by
        rcases hfit_new with hmul | hl0
        · by_cases hc1 : cnt' = 1
          · exact Or.inr hc1
          · left
            have hli : g.lastIdx + 1 = cnt' := by omega
            have hstr : g.stride = sizeClassStride sc' := by
              rw [← hng.1]
              exact groupStride_multi_slot (hng.1 ▸ hsc.2) (Or.inl (by omega))
            rw [hli, hstr] at hmul; exact hmul
        · exact Or.inr (by omega)
      exact rootGroupPhysBounded_of_step hsc.2 hreq_sc hcnt' hng.1 hmp.2 hfit_or hpg_le
  | @nested sc' req' cnt pSc preq pPos pIdx stA st2 st3 stB pHdr3 pg' childG
      _ _ _ _ _ _ hrel2 _ _ _ hcommit ih =>
    intro g hg
    obtain ⟨hpPos, _, _, _, c4, c5, c6, c7, c8, _, _, c11, _, _, hgrpsB, _, _⟩ := hcommit
    have hr2 := rootGroupPhysBounded_of_slotRel hrel2.1 hroot0
    have hfit3 : ∀ g3 ∈ st3.groups, g3.sc < 48 → 0 < g3.mapPages →
        (g3.lastIdx + 1) * g3.stride ≤ 0xfffff ∨ g3.lastIdx = 0 := by
      intro g3 hg3 h48 hmp3
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg3
      by_cases hip : i = pPos
      · subst hip
        have hf := hfit1 pg' (by rw [hgrpsB]; exact List.mem_append_left _ (List.mem_set hpPos pg'))
          (c5 ▸ h48) (c7 ▸ hmp3)
        rwa [c6, c8] at hf
      · have hset_get : (st3.groups.set pPos pg')[i]'(by simp [hi]) = st3.groups[i]'hi :=
          List.getElem_set_ne (Ne.symm hip) (by simp [hi])
        have hmemB : st3.groups[i]'hi ∈ stB.groups := by
          rw [hgrpsB]; exact List.mem_append_left _ (hset_get ▸ List.getElem_mem _)
        exact hfit1 _ hmemB h48 hmp3
    have hr3 := ih hr2 hfit3
    rw [hgrpsB, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg_set | rfl
    · rcases mem_set_cases hg_set with rfl | hg3
      · intro h48 hmp'
        have hpb : g.physBytes = (st3.groups[pPos]'hpPos).physBytes := by unfold GroupDesc.physBytes; rw [c7]
        rw [c5, hpb]; exact hr3 _ (List.getElem_mem hpPos) (c5 ▸ h48) (c7 ▸ hmp')
      · exact hr3 g hg3
    · intro _ hmp0; omega

private theorem metaAreas_succ_le_of_101 {ma glen kMax maMax : Nat}
    (h101 : 101 * ma ≤ glen) (hg : glen ≤ livePoolMaxGroups (kMax + 1))
    (hma : livePoolMinMetaAreas kMax ≤ maMax) : ma + 1 ≤ maMax := by
  unfold livePoolMinMetaAreas at hma
  have hle : ma ≤ livePoolMaxGroups (kMax + 1) / 101 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans h101 hg)
  omega

/-- Pure slotted (`1 ≤ req < MMAP_THRESHOLD`, `sc < 48`) allocation transition for
    `LivePoolStateInv cfg`, valid whenever `lk + 1 ≤ cfg.maxLiveBlocks + 1` (covering both normal
    `malloc`/`calloc`/`aligned_alloc` and the transient mid-`realloc` step). -/
theorem LivePoolStateInv_alloc_slotted
    {cfg : LivePoolBounds} {lb lk : Nat} {st stMid stOut : MallocngState}
    {req sc gPos off pa pe sa se physRem slotsRem : Nat}
    (h : LivePoolStateInv cfg lb lk st pa pe sa se)
    (hvalid : cfg.Valid)
    (hlk_cap : lk + 1 ≤ cfg.maxLiveBlocks + 1)
    (hpos : 1 ≤ req) (hlt_thr : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hchoice : SlottedChoice req sc)
    (hinvOut : MallocngStateInv stOut)
    (hgPos : gPos < stMid.groups.length)
    (hok : AllocSlotPostOk sc req stMid gPos)
    (hex : ∀ inf, PoolStructInvWithInFlight st inf → PoolStructInvExceptAt stMid gPos inf)
    (hot : AllocSlotOpenTrace sc req st stMid (pa + pe) (sa + se) physRem slotsRem)
    (hstOut : stOut = commitUserAllocState stMid gPos
      { (stMid.groups[gPos]'hgPos) with
        availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
        slots := (stMid.groups[gPos]'hgPos).slots.set
          (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }) :
    LivePoolStateInv cfg (lb + req) (lk + 1) stOut 0 physRem 0 slotsRem := by
  obtain ⟨hg_sc, hidx, hdr3, hfree⟩ := allocSlotPostOk_free_slot hgPos hok
  obtain ⟨hgPos_ok, _, hpoolOut0, _, _, _, _⟩ :=
    PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hex 0 (h.pool_inv.toInFlight 0))
  have hpoolOut : PoolStructInv stOut := by
    have : hgPos_ok = hgPos := Subsingleton.elim _ _; subst this; exact hstOut ▸ hpoolOut0
  obtain ⟨hphys_eq, hslots_le, htr⟩ := hot
  obtain ⟨_, _, _, _, _, hma_step, _, _⟩ := htr.derived hsc48
  obtain ⟨hreqs_mid, _, hbytes_mid⟩ := AllocSlotStepTrace_reqs_preserve hsc48 htr
  obtain ⟨hids_mid, _⟩ := AllocSlotStepTrace_userAllocIds_eq htr
  let gNew : GroupDesc := { (stMid.groups[gPos]'hgPos) with
    availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
    slots := (stMid.groups[gPos]'hgPos).slots.set
      (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }
  have hstOut_grps : stOut.groups = stMid.groups.set gPos gNew := by
    rw [hstOut]; unfold commitUserAllocState; rfl
  have hstOut_ma : stOut.metaAreas = stMid.metaAreas := by
    rw [hstOut]; unfold commitUserAllocState; rfl
  have hstOut_phys_eq : heapPhysUsed stOut = heapPhysUsed stMid := by
    unfold heapPhysUsed; rw [hstOut_ma, hstOut_grps]
    have hset := list_map_sum_set GroupDesc.physBytes stMid.groups hgPos gNew
    have hpb : gNew.physBytes = (stMid.groups[gPos]'hgPos).physBytes := rfl
    omega
  have hstOut_slots_eq : heapSlotsUsed stOut = heapSlotsUsed stMid := by
    unfold heapSlotsUsed mappedGroupCount
    rw [hstOut_ma, hstOut_grps, list_filter_set_len_eq _ stMid.groups hgPos gNew rfl]
  have hmin_req : minSlottedReq sc ≤ req := (SlottedChoice_bounds hpos hlt_thr hchoice).2.2.2.2
  have hroot_mid : ∀ g ∈ stMid.groups, RootGroupPhysBounded g := by
    have hinv_mid_fit : ∀ g ∈ stMid.groups, g.sc < 48 → 0 < g.mapPages →
        (g.lastIdx + 1) * g.stride ≤ 0xfffff ∨ g.lastIdx = 0 := by
      intro g hg h48 hmp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      have hgw_out := inv_group_wf hinvOut _ (List.getElem_mem (l := stOut.groups) (n := i)
        (by rw [hstOut_grps]; simp [hi]))
      by_cases hij : i = gPos
      · subst hij
        have hget : stOut.groups[i]'(by rw [hstOut_grps]; simp [hi]) = gNew := by simp [hstOut_grps]
        rw [hget] at hgw_out
        simpa [gNew, GroupDesc.stride] using hgw_out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · have hget : stOut.groups[i]'(by rw [hstOut_grps]; simp [hi]) = stMid.groups[i]'hi := by
          simp [hstOut_grps, List.getElem_set_ne (Ne.symm hij)]
        rw [hget] at hgw_out
        exact hgw_out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact rootGroupPhysBounded_of_trace_fit htr h.root_phys_ok hinv_mid_fit
  have hroot_out : ∀ g ∈ stOut.groups, RootGroupPhysBounded g := fun g hg => by
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · intro h48 hmp; simpa [gNew, GroupDesc.physBytes] using hroot_mid _ (List.getElem_mem hgPos) h48 hmp
    · exact hroot_mid g hg0
  have hsl_mid : ∀ g ∈ stMid.groups, SlottedMinReqOk g := fun g hg h48 r hr => by
    rcases hreqs_mid g hg with hemp | ⟨g0, hg0, hg0_sc, hg0_eq⟩
    · rw [hemp] at hr; cases hr
    · rw [hg0_sc]; exact h.slotted_req_ok g0 hg0 (hg0_sc ▸ h48) r (hg0_eq ▸ hr)
  have hsl_out : ∀ g ∈ stOut.groups, SlottedMinReqOk g := fun g hg => by
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · intro h48 r hr
      dsimp only [gNew, groupUserAllocReqs] at hr
      obtain ⟨pre, post, hpre, hpost⟩ :=
        filterMap_set_split slotUserAllocReq (stMid.groups[gPos]'hgPos).slots hidx
          (.userAlloc stMid.nextAllocId req off)
      rw [hfree] at hpre; dsimp only [slotUserAllocReq, Option.toList] at hpre hpost
      rw [hpost, List.mem_append, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr_pre | rfl) | hr_post
      · exact hsl_mid _ (List.getElem_mem hgPos) h48 r (by unfold groupUserAllocReqs; rw [hpre]; simp [hr_pre])
      · exact ⟨hg_sc ▸ hmin_req, hlt_thr⟩
      · exact hsl_mid _ (List.getElem_mem hgPos) h48 r (by unfold groupUserAllocReqs; rw [hpre]; simp [hr_post])
    · exact hsl_mid g hg0
  have hmm_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · dsimp only [gNew] at h63; rw [hg_sc] at h63; unfold MMAP_SC at h63; omega
    · rcases hreqs_mid g hg0 with hemp | ⟨g0, hg0', hg0_sc, hg0_eq⟩
      · rw [hemp] at hr; cases hr
      · exact h.mmap63_req_ge g0 hg0' (hg0_sc.symm.trans h63) r (hg0_eq ▸ hr)
  have hblocks_out : (allUserAllocIds stOut).length ≤ lk + 1 := by
    have hndOut := inv_allUserAllocIds_nodup hinvOut
    obtain ⟨hnot_in, hiff, _⟩ := commitUserAlloc_ids_iff (g' := gNew) hgPos hidx hfree rfl rfl hstOut_grps hndOut
    have hnd_mid : (allUserAllocIds stMid).Nodup := hids_mid ▸ inv_allUserAllocIds_nodup h.state_inv
    have hlen := nodup_len_insert_all hnd_mid hndOut hnot_in hiff
    rw [hids_mid] at hlen
    have := h.live_blocks_le; omega
  have hbytes_out : liveUserAllocByteSum stOut ≤ lb + req := by
    obtain ⟨pre, post, hpre, hpost⟩ :=
      filterMap_set_split slotUserAllocReq (stMid.groups[gPos]'hgPos).slots hidx
        (.userAlloc stMid.nextAllocId req off)
    rw [hfree] at hpre; dsimp only [slotUserAllocReq, Option.toList] at hpre hpost
    have hsum_g : (groupUserAllocReqs gNew).sum = (groupUserAllocReqs (stMid.groups[gPos]'hgPos)).sum + req := by
      unfold groupUserAllocReqs; dsimp only [gNew]; rw [hpre, hpost]
      simp only [List.append_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega
    have hsum_st : liveUserAllocByteSum stOut = liveUserAllocByteSum stMid + req := by
      unfold liveUserAllocByteSum; rw [hstOut_grps]
      have := list_map_sum_set (fun g => (groupUserAllocReqs g).sum) stMid.groups hgPos gNew
      omega
    rw [hsum_st, hbytes_mid]
    have := h.live_bytes_le; omega
  have hma_out : stOut.metaAreas.length ≤ cfg.maxMetaAreas := by
    rcases hma_step 0 (h.pool_inv.toInFlight 0) with hsame | ⟨hinc, h101⟩
    · rw [hstOut_ma, hsame]; exact h.meta_areas_le
    · obtain ⟨_, _, hglen_out, _, _, _⟩ :=
        live_groups_resource_bounds hinvOut hpoolOut hroot_out hsl_out hmm_out
      have hglen_mid : stMid.groups.length = stOut.groups.length := by rw [hstOut_grps]; simp
      have hmax_g : stMid.groups.length ≤ livePoolMaxGroups (cfg.maxLiveBlocks + 1) := by
        unfold livePoolMaxGroups at hglen_out ⊢; omega
      rw [hstOut_ma, hinc]
      exact metaAreas_succ_le_of_101 (by omega) hmax_g hvalid.2.2.1
  exact {
    state_inv := hinvOut
    pool_inv := hpoolOut
    phys_conserved := by have := h.phys_conserved; omega
    slots_conserved := by have := h.slots_conserved; omega
    meta_areas_le := hma_out
    root_phys_ok := hroot_out
    slotted_req_ok := hsl_out
    mmap63_req_ge := hmm_out
    live_blocks_le := hblocks_out
    live_bytes_le := hbytes_out
  }

private theorem phys_conserved_mmap63 {physInit pa pe ma0 ma1 g0 g1 pb physRem : Nat}
    (hpc : physInit ≤ pa + pe + (4096 * ma0 + g0))
    (hpa_ge : pb + 4096 ≤ pa + pe)
    (hg1 : g1 = g0 + pb)
    (hcases : (ma1 = ma0 ∧ physRem = pa + pe - pb) ∨
      (ma1 = ma0 + 1 ∧ pa + pe - pb - 4096 ≤ physRem)) :
    physInit ≤ 0 + physRem + (4096 * ma1 + g1) := by
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hpr⟩ <;> omega

private theorem slots_conserved_mmap63 {slotsInit sa se ma0 ma1 mc0 mc1 slotsRem : Nat}
    (hsc : slotsInit ≤ sa + se + (2 * ma0 + 2 * mc0))
    (hsa_ge : 4 ≤ sa + se)
    (hmc1 : mc1 = mc0 + 1)
    (hcases : (ma1 = ma0 ∧ slotsRem = sa + se - 2) ∨
      (ma1 = ma0 + 1 ∧ sa + se - 4 ≤ slotsRem)) :
    slotsInit ≤ 0 + slotsRem + (2 * ma1 + 2 * mc1) := by
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hsr⟩ <;> omega

/-- Pure individual-`mmap` (`MMAP_THRESHOLD ≤ req`, `sc = 63`) allocation transition for
    `LivePoolStateInv cfg` (standard `2`-slot VMA accounting). -/
theorem LivePoolStateInv_alloc_mmap63
    {cfg : LivePoolBounds} {lb lk : Nat} {st stOut : MallocngState} {newG : GroupDesc}
    {req off pb pa pe sa se physRem slotsRem : Nat}
    (h : LivePoolStateInv cfg lb lk st pa pe sa se)
    (hvalid : cfg.Valid)
    (hlk_cap : lk + 1 ≤ cfg.maxLiveBlocks + 1)
    (hge_thr : MMAP_THRESHOLD ≤ req)
    (hpa_ge : pb + 4096 ≤ pa + pe)
    (hsa_ge : 4 ≤ sa + se)
    (hinvOut : MallocngStateInv stOut) (hpoolOut : PoolStructInv stOut)
    (hsc63 : newG.sc = MMAP_SC) (hmp_pos : 0 < newG.mapPages)
    (hpb_eq : newG.physBytes = pb)
    (hsl : newG.slots = [.userAlloc st.nextAllocId req off])
    (hgrps : stOut.groups = st.groups ++ [newG])
    (hma_cases :
      (stOut.metaAreas.length = st.metaAreas.length ∧
        physRem = (pa + pe) - pb ∧ slotsRem = (sa + se) - 2) ∨
      (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
        stOut.metaAreas.length = st.metaAreas.length + 1 ∧
        (pa + pe) - pb - 4096 ≤ physRem ∧
        (sa + se) - 4 ≤ slotsRem)) :
    LivePoolStateInv cfg (lb + req) (lk + 1) stOut 0 physRem 0 slotsRem := by
  have hne48 : ¬ newG.sc < 48 := by rw [hsc63]; decide
  have hroot_out : ∀ g ∈ stOut.groups, RootGroupPhysBounded g := fun g hg => by
    rw [hgrps, List.mem_append, List.mem_singleton] at hg
    exact hg.elim (h.root_phys_ok g) fun heq => fun hlt => absurd (heq ▸ hlt) hne48
  have hsl_out : ∀ g ∈ stOut.groups, SlottedMinReqOk g := fun g hg => by
    rw [hgrps, List.mem_append, List.mem_singleton] at hg
    exact hg.elim (h.slotted_req_ok g) fun heq => fun hlt => absurd (heq ▸ hlt) hne48
  have hmm_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr
    rw [hgrps, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg0 | rfl
    · exact h.mmap63_req_ge g hg0 h63 r hr
    · unfold groupUserAllocReqs at hr; rw [hsl] at hr
      simp [slotUserAllocReq] at hr; rw [hr]; exact hge_thr
  have hblocks_out : (allUserAllocIds stOut).length ≤ lk + 1 := by
    have hndOut := inv_allUserAllocIds_nodup hinvOut
    obtain ⟨hnot_in, hiff, _⟩ := insertMmap63_ids_iff hsc63 hsl hgrps hndOut
    have hlen := nodup_len_insert_all (inv_allUserAllocIds_nodup h.state_inv) hndOut hnot_in hiff
    rw [hlen]; exact Nat.add_le_add_right h.live_blocks_le 1
  have hbytes_out : liveUserAllocByteSum stOut ≤ lb + req := by
    unfold liveUserAllocByteSum
    rw [hgrps, List.map_append, List.sum_append]
    have hnew : ([newG].map (fun g => (groupUserAllocReqs g).sum)).sum = req := by
      simp [groupUserAllocReqs, hsl, slotUserAllocReq]
    rw [hnew]
    exact Nat.add_le_add_right h.live_bytes_le req
  have hmapped_inc : mappedGroupCount stOut = mappedGroupCount st + 1 := by
    unfold mappedGroupCount
    rw [hgrps, List.filter_append, List.length_append]
    simp [hmp_pos]
  have hphys_grp_inc : (stOut.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + pb := by
    rw [hgrps, List.map_append, List.sum_append]
    simp [hpb_eq]
  have hma_out : stOut.metaAreas.length ≤ cfg.maxMetaAreas := by
    rcases hma_cases with ⟨hma_eq, _, _⟩ | ⟨hf0, ha0, hma_inc, _, _⟩
    · rw [hma_eq]; exact h.meta_areas_le
    · have hms := h.pool_inv.meta_supply
      rw [hf0, ha0, List.length_nil] at hms
      have h101 : 101 * st.metaAreas.length ≤ st.groups.length := by
        simpa only [Nat.add_zero] using hms
      obtain ⟨_, _, hglen, _, _, _⟩ :=
        live_groups_resource_bounds h.state_inv h.pool_inv h.root_phys_ok h.slotted_req_ok h.mmap63_req_ge
      have hmax_g : st.groups.length ≤ livePoolMaxGroups (cfg.maxLiveBlocks + 1) := by
        unfold livePoolMaxGroups at hglen ⊢
        exact Nat.le_trans hglen (Nat.add_le_add_right (Nat.mul_le_mul_left 7
          (Nat.le_trans h.live_blocks_le (Nat.le_trans (Nat.le_succ lk) hlk_cap))) 32)
      rw [hma_inc]
      exact metaAreas_succ_le_of_101 h101 hmax_g hvalid.2.2.1
  have hpc_out : cfg.physInit ≤ 0 + physRem + heapPhysUsed stOut :=
    phys_conserved_mmap63 h.phys_conserved hpa_ge hphys_grp_inc
      (hma_cases.elim (fun ⟨hm, hp, _⟩ => Or.inl ⟨hm, hp⟩) (fun ⟨_, _, hm, hp, _⟩ => Or.inr ⟨hm, hp⟩))
  have hsc_out : cfg.slotsInit ≤ 0 + slotsRem + heapSlotsUsed stOut :=
    slots_conserved_mmap63 h.slots_conserved hsa_ge hmapped_inc
      (hma_cases.elim (fun ⟨hm, _, hs⟩ => Or.inl ⟨hm, hs⟩) (fun ⟨_, _, hm, _, hs⟩ => Or.inr ⟨hm, hs⟩))
  exact {
    state_inv := hinvOut
    pool_inv := hpoolOut
    phys_conserved := hpc_out
    slots_conserved := hsc_out
    meta_areas_le := hma_out
    root_phys_ok := hroot_out
    slotted_req_ok := hsl_out
    mmap63_req_ge := hmm_out
    live_blocks_le := hblocks_out
    live_bytes_le := hbytes_out
  }

/-- Pure `free` transition for `LivePoolStateInv cfg`: automatically proves `req ≤ lb ∧ 1 ≤ lk`
    from the live block's presence in `st`, and restores `(lb - req, lk - 1)` with full physical
    and VA-slot conservation! -/
theorem LivePoolStateInv_free
    {cfg : LivePoolBounds} {lb lk : Nat} {st stOut : MallocngState}
    {gPos idx allocId req off unmapPages pa pe sa se slotRefund : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (h : LivePoolStateInv cfg lb lk st pa pe sa se)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hinvOut : MallocngStateInv stOut) (hpoolOut : PoolStructInv stOut)
    (htbl : stOut.allocTable = fun k' => if k' = allocId then some [] else st.allocTable k')
    (hma_eq : stOut.metaAreas.length = st.metaAreas.length)
    (hphys_sum : (stOut.groups.map GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum)
    (hmc_eq : (stOut.groups.filter (fun g => decide (0 < g.mapPages))).length +
      (if 0 < unmapPages then 1 else 0) =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length)
    (href_le : freePhysRefund req ≤ unmapPages * 4096)
    (hslot_ref : (if 0 < unmapPages then 2 else 0) ≤ slotRefund)
    (hsub_vac : PureGroupsSubPreserved stOut.groups (vacateSlotState st gPos idx hdr3).groups) :
    req ≤ lb ∧ 1 ≤ lk ∧
    LivePoolStateInv cfg (lb - req) (lk - 1) stOut
      (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + slotRefund) := by
  let stVac := vacateSlotState st gPos idx hdr3
  let g0 := st.groups[gPos]'hgPos
  let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
  have hvac_grps : stVac.groups = st.groups.set gPos g1 := by
    dsimp only [stVac, vacateSlotState, g0, g1]; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨preR, postR, hg0_reqs, hg1_reqs⟩ :=
    filterMap_set_split slotUserAllocReq g0.slots hidx (.free (some hdr3))
  rw [hsl] at hg0_reqs; dsimp only [slotUserAllocReq, Option.toList] at hg0_reqs hg1_reqs
  rw [List.append_assoc, List.singleton_append] at hg0_reqs; rw [List.append_nil] at hg1_reqs
  have hsub_orig : ∀ gOut ∈ stOut.groups, ∃ g ∈ st.groups,
      gOut.groupId = g.groupId ∧ gOut.sc = g.sc ∧ gOut.lastIdx = g.lastIdx ∧
      gOut.mapPages = g.mapPages ∧ gOut.stride = g.stride ∧ gOut.parentSlot = g.parentSlot ∧
      (∀ r ∈ groupUserAllocReqs gOut, r ∈ groupUserAllocReqs g) := by
    intro gOut hgOut
    obtain ⟨gV, hgV_mem, hpres⟩ := hsub_vac gOut hgOut
    rw [hvac_grps] at hgV_mem
    rcases mem_set_cases hgV_mem with rfl | hg0
    · refine ⟨g0, List.getElem_mem hgPos, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1,
        hpres.2.2.2.2.1, hpres.2.2.2.2.2.1, fun r hr => ?_⟩
      rw [hpres.2.2.2.2.2.2] at hr
      unfold groupUserAllocReqs at hr ⊢; dsimp only [g1] at hr
      rw [hg1_reqs, List.mem_append] at hr; rw [hg0_reqs]
      rcases hr with hr1 | hr2
      · simp [hr1]
      · simp [hr2]
    · exact ⟨gV, hg0, hpres.1, hpres.2.1, hpres.2.2.1,
        hpres.2.2.2.1, hpres.2.2.2.2.1, hpres.2.2.2.2.2.1, fun r hr => hpres.2.2.2.2.2.2 ▸ hr⟩
  have haid_in : allocId ∈ allUserAllocIds st := by
    unfold allUserAllocIds
    refine List.mem_flatMap.mpr ⟨g0, List.getElem_mem hgPos, ?_⟩
    unfold userAllocIds
    refine List.mem_filterMap.mpr ⟨g0.slots[idx]'hidx, List.getElem_mem hidx, ?_⟩
    rw [hsl]
  have hlen_pos : 1 ≤ (allUserAllocIds st).length := by
    cases hall : allUserAllocIds st with
    | nil => rw [hall] at haid_in; cases haid_in
    | cons _ _ => simp
  have hlk1 : 1 ≤ lk := Nat.le_trans hlen_pos h.live_blocks_le
  have hreq_in_g0 : req ≤ (groupUserAllocReqs g0).sum := by
    unfold groupUserAllocReqs; rw [hg0_reqs]
    simp only [List.sum_append, List.sum_cons]; omega
  have hreq_le_sum : req ≤ liveUserAllocByteSum st := by
    unfold liveUserAllocByteSum
    exact Nat.le_trans hreq_in_g0 (list_le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hgPos)))
  have hreq_lb : req ≤ lb := Nat.le_trans hreq_le_sum h.live_bytes_le
  have hblocks_out : (allUserAllocIds stOut).length ≤ lk - 1 := by
    obtain ⟨hiff, _⟩ := tombstone_ids_iff h.state_inv hinvOut htbl
    have hlen_er := nodup_len_erase_all (inv_allUserAllocIds_nodup h.state_inv)
      (inv_allUserAllocIds_nodup hinvOut) haid_in hiff
    have := h.live_blocks_le; omega
  have hbytes_out : liveUserAllocByteSum stOut ≤ lb - req := by
    have hsum_vac : liveUserAllocByteSum stVac + req = liveUserAllocByteSum st := by
      unfold liveUserAllocByteSum
      rw [hvac_grps]
      have hset := list_map_sum_set (fun g => (groupUserAllocReqs g).sum) st.groups hgPos g1
      have hg1_sum : (groupUserAllocReqs g1).sum + req = (groupUserAllocReqs g0).sum := by
        unfold groupUserAllocReqs; dsimp only [g1]
        rw [hg1_reqs, hg0_reqs]; simp only [List.sum_append, List.sum_cons]; omega
      dsimp only [g0] at hg1_sum; omega
    have hnd_out := inv_group_nodup hinvOut
    have hnd_vac : (stVac.groups.map GroupDesc.groupId).Nodup := by
      have hmap : stVac.groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
        rw [hvac_grps, List.map_set]
        have : g1.groupId = (st.groups.map GroupDesc.groupId)[gPos]'(by simp [hgPos]) := by simp [g1, g0]
        rw [this, List.set_getElem_self]
      rw [hmap]; exact inv_group_nodup h.state_inv
    have hsum_le : liveUserAllocByteSum stOut ≤ liveUserAllocByteSum stVac := by
      unfold liveUserAllocByteSum
      have hsub := nodup_sub_filter_sum_le hnd_out hnd_vac (fun _ => true)
        (fun g => (groupUserAllocReqs g).sum) fun g' hg' => by
          obtain ⟨gV, hgV, hp⟩ := hsub_vac g' hg'
          exact ⟨gV, hgV, hp.1, fun _ => ⟨rfl, by rw [hp.2.2.2.2.2.2]; exact Nat.le_refl _⟩⟩
      rw [list_filter_true, list_filter_true] at hsub
      exact hsub
    have := h.live_bytes_le; omega
  have hroot_out : ∀ g ∈ stOut.groups, RootGroupPhysBounded g := fun gOut hgOut => by
    obtain ⟨g, hg, _, hsc, _, hmp, _, _, _⟩ := hsub_orig gOut hgOut
    intro h48 hmp'
    have hpb : gOut.physBytes = g.physBytes := by unfold GroupDesc.physBytes; rw [hmp]
    rw [hsc, hpb]
    exact h.root_phys_ok g hg (hsc ▸ h48) (hmp ▸ hmp')
  have hsl_out : ∀ g ∈ stOut.groups, SlottedMinReqOk g := fun gOut hgOut => by
    obtain ⟨g, hg, _, hsc, _, _, _, _, hreqs⟩ := hsub_orig gOut hgOut
    intro h48 r hr
    rw [hsc]; exact h.slotted_req_ok g hg (hsc ▸ h48) r (hreqs r hr)
  have hmm_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro gOut hgOut h63 r hr
    obtain ⟨g, hg, _, hsc, _, _, _, _, hreqs⟩ := hsub_orig gOut hgOut
    exact h.mmap63_req_ge g hg (hsc.symm.trans h63) r (hreqs r hr)
  refine ⟨hreq_lb, hlk1, {
    state_inv := hinvOut
    pool_inv := hpoolOut
    phys_conserved := by have hpc := h.phys_conserved; unfold heapPhysUsed at hpc ⊢; omega
    slots_conserved := by
      have hsc := h.slots_conserved; have hsr := hslot_ref
      unfold heapSlotsUsed mappedGroupCount at hsc ⊢
      split at hmc_eq <;> split at hsr <;> omega
    meta_areas_le := by rw [hma_eq]; exact h.meta_areas_le
    root_phys_ok := hroot_out
    slotted_req_ok := hsl_out
    mmap63_req_ge := hmm_out
    live_blocks_le := hblocks_out
    live_bytes_le := hbytes_out
  }⟩

/-- Pure in-place slotted `realloc` transition (`oldReq ≤ newReq < MMAP_THRESHOLD`) for
    `LivePoolStateInv cfg`. -/
theorem LivePoolStateInv_realloc_in_place
    {cfg : LivePoolBounds} {lb lk : Nat} {st : MallocngState}
    {gPos idx allocId oldReq newReq off pa pe sa se : Nat}
    (h : LivePoolStateInv cfg lb lk st pa pe sa se)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq)
    (hfit : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_lt : newReq < MMAP_THRESHOLD) :
    oldReq ≤ lb ∧
    LivePoolStateInv cfg (lb - oldReq + newReq) lk
      (inPlaceResizeState st gPos idx allocId newReq off)
      (pa - reallocPhysCost newReq + freePhysRefund oldReq)
      (pa - (pa - reallocPhysCost newReq + freePhysRefund oldReq) + pe)
      (sa - reallocSlotsCost newReq)
      (sa - (sa - reallocSlotsCost newReq) + se) := by
  let stOut := inPlaceResizeState st gPos idx allocId newReq off
  let g0 := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hstOut_grps : stOut.groups = st.groups.set gPos g' := by
    dsimp only [stOut, inPlaceResizeState, g0, g']; rw [List.getElem?_eq_getElem hgPos]
  have hstOut_ma : stOut.metaAreas = st.metaAreas := by
    dsimp only [stOut, inPlaceResizeState]; rw [List.getElem?_eq_getElem hgPos]
  have hinvOut : MallocngStateInv stOut :=
    (inPlaceResize_inv h.state_inv hgPos hidx hsl hsc48 hnew_lt (by
      have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
      have hw := groupWf_slot hgw0 idx hidx
      rw [hsl] at hw; dsimp only [g0] at hw; omega)).1
  have hpoolOut : PoolStructInv stOut :=
    (PoolStructInv_inPlaceResize h.pool_inv hgPos hidx hsl).1
  have hused := heapUsed_inPlaceResize (idx := idx) (allocId := allocId) (newReq := newReq) (off := off) hgPos
  obtain ⟨preR, postR, hg0_reqs, hg'_reqs⟩ :=
    filterMap_set_split slotUserAllocReq g0.slots hidx (.userAlloc allocId newReq off)
  rw [hsl] at hg0_reqs; dsimp only [slotUserAllocReq, Option.toList] at hg0_reqs hg'_reqs
  have hold_in_g0 : oldReq ≤ (groupUserAllocReqs g0).sum := by
    unfold groupUserAllocReqs; rw [hg0_reqs]
    simp only [List.sum_append, List.sum_cons]; omega
  have hold_le_sum : oldReq ≤ liveUserAllocByteSum st := by
    unfold liveUserAllocByteSum
    exact Nat.le_trans hold_in_g0 (list_le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hgPos)))
  have hold_lb : oldReq ≤ lb := Nat.le_trans hold_le_sum h.live_bytes_le
  have hbytes_out : liveUserAllocByteSum stOut ≤ lb - oldReq + newReq := by
    unfold liveUserAllocByteSum; rw [hstOut_grps]
    have hset := list_map_sum_set (fun g => (groupUserAllocReqs g).sum) st.groups hgPos g'
    have hg'_sum : (groupUserAllocReqs g').sum + oldReq = (groupUserAllocReqs g0).sum + newReq := by
      unfold groupUserAllocReqs; dsimp only [g']
      rw [hg'_reqs, hg0_reqs]; simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega
    have := h.live_bytes_le; unfold liveUserAllocByteSum at this; dsimp only [g0] at hg'_sum; omega
  have hids_eq := (inPlaceResize_ids_eq (newReq := newReq) hgPos hidx hsl).1
  have hroot_out : ∀ g ∈ stOut.groups, RootGroupPhysBounded g := fun g hg => by
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · intro h48 hmp; simpa [g', GroupDesc.physBytes] using h.root_phys_ok g0 (List.getElem_mem hgPos) h48 hmp
    · exact h.root_phys_ok g hg0
  have hsl_out : ∀ g ∈ stOut.groups, SlottedMinReqOk g := fun g hg => by
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · intro h48 r hr
      unfold groupUserAllocReqs at hr; dsimp only [g'] at hr
      rw [hg'_reqs, List.mem_append, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr1 | rfl) | hr2
      · exact h.slotted_req_ok g0 (List.getElem_mem hgPos) h48 r (by unfold groupUserAllocReqs; rw [hg0_reqs]; simp [hr1])
      · have hold_ok := h.slotted_req_ok g0 (List.getElem_mem hgPos) h48 oldReq (by unfold groupUserAllocReqs; rw [hg0_reqs]; simp)
        exact ⟨Nat.le_trans hold_ok.1 hle, hnew_lt⟩
      · exact h.slotted_req_ok g0 (List.getElem_mem hgPos) h48 r (by unfold groupUserAllocReqs; rw [hg0_reqs]; simp [hr2])
    · exact h.slotted_req_ok g hg0
  have hmm_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · have : g0.sc < 48 := hsc48; dsimp only [g'] at h63; unfold MMAP_SC at h63; omega
    · exact h.mmap63_req_ge g hg0 h63 r hr
  refine ⟨hold_lb, {
    state_inv := hinvOut
    pool_inv := hpoolOut
    phys_conserved := by have := h.phys_conserved; have := hused.1; omega
    slots_conserved := by have := h.slots_conserved; have := hused.2; omega
    meta_areas_le := by rw [hstOut_ma]; exact h.meta_areas_le
    root_phys_ok := hroot_out
    slotted_req_ok := hsl_out
    mmap63_req_ge := hmm_out
    live_blocks_le := by rw [hids_eq]; exact h.live_blocks_le
    live_bytes_le := hbytes_out
  }⟩

/-- Pure `sc = 63` `mremap` resize transition (`oldReq ≤ newReq`, `MMAP_THRESHOLD ≤ newReq`) for
    `LivePoolStateInv cfg` (standard `2`-slot VMA accounting where `slotDelta = 0`). -/
theorem LivePoolStateInv_realloc_mremap
    {cfg : LivePoolBounds} {lb lk : Nat} {st : MallocngState}
    {newBase : BitVec 64} {gPos allocId oldReq newReq off newPages pa pe sa se : Nat}
    (h : LivePoolStateInv cfg lb lk st pa pe sa se)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤ MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hmp_le : (st.groups[gPos]'hgPos).mapPages ≤ newPages)
    (hnew_pg : newPages * 4096 = mmapAllocPageBytes newReq (16 * off))
    (hnew_thr : MMAP_THRESHOLD ≤ newReq)
    (hpa_ge : reallocPhysCost newReq ≤ pa)
    (hnb_min : PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (hnb_pg : newBase.toNat % 4096 = 0)
    (hnb_va : newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT) :
    oldReq ≤ lb ∧
    LivePoolStateInv cfg (lb - oldReq + newReq) lk
      (mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096)) pe sa se := by
  let stOut := mremapResizeState st gPos newBase newPages allocId newReq off
  let g0 := st.groups[gPos]'hgPos
  have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
  have hmp0 : 0 < g0.mapPages := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hlen1 : g0.slots.length = 1 := by
    have := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).1
    have := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hoff255 : off ≤ 255 := by
    have hw := groupWf_slot hgw0 0 hidx0
    rw [hsl0] at hw; exact hw.2.2.1.1 hsc63
  have hnew_pos : 0 < newPages := Nat.lt_of_lt_of_le hmp0 hmp_le
  have hdelta_le : newPages * 4096 - g0.mapPages * 4096 ≤ pa := by
    have hle_rc : mmapAllocPageBytes newReq (16 * off) ≤ reallocPhysCost newReq := by
      have hslack := mmapAllocPageBytes_slack_lt_page newReq (16 * off)
      have hge := AtomSep.Pure.le_pageAlignUp (newReq + 20)
      unfold reallocPhysCost mallocPhysCost
      simp only [Nat.not_lt.mpr hnew_thr, ↓reduceIte]
      generalize Arm64.Process.pageAlignUp (newReq + 20) = pa_up at hge ⊢
      omega
    omega
  have hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g0.mapPages * 4096) ≤
      MAX_HEAP_PHYS_INIT := by
    have hmem : g0.physBytes ≤ (st.groups.map GroupDesc.physBytes).sum :=
      list_le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hgPos))
    have hmul : g0.mapPages * 4096 ≤ newPages * 4096 := Nat.mul_le_mul_right 4096 hmp_le
    unfold GroupDesc.physBytes at hmem; omega
  have hinvOut : MallocngStateInv stOut :=
    (mremapResize_inv h.state_inv hgPos hidx0 hsl0 hsc63 hnew_pg
      hnb_min hnb_pg hnb_va hcap_new).1
  have hpoolOut : PoolStructInv stOut :=
    (PoolStructInv_mremapResize h.state_inv h.pool_inv hgPos hsc63 hidx0 hsl0 hnew_pos).1
  have hused := heapUsed_mremapResize newBase hgPos hmp0 hnew_pos (allocId := allocId) (newReq := newReq) (off := off)
  have hg0_slots : g0.slots = [.userAlloc allocId oldReq off] := by
    cases hs : g0.slots with
    | nil => rw [hs] at hlen1; simp at hlen1
    | cons s tl =>
      cases tl with
      | nil =>
        have h0 : s = g0.slots[0]'hidx0 := by simp [hs]
        rw [h0, hsl0]
      | cons _ _ => rw [hs] at hlen1; simp at hlen1
  have hold_in_g0 : oldReq ≤ (groupUserAllocReqs g0).sum := by
    unfold groupUserAllocReqs; rw [hg0_slots]; simp [slotUserAllocReq]
  have hold_le_sum : oldReq ≤ liveUserAllocByteSum st := by
    unfold liveUserAllocByteSum
    exact Nat.le_trans hold_in_g0 (list_le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hgPos)))
  have hold_lb : oldReq ≤ lb := Nat.le_trans hold_le_sum h.live_bytes_le
  let g' : GroupDesc := mremapResizeGroup g0 newBase newPages allocId newReq off
  have hstOut_grps : stOut.groups = st.groups.set gPos g' := by
    dsimp only [stOut, mremapResizeState, g0, g']; rw [List.getElem?_eq_getElem hgPos]
  have hstOut_ma : stOut.metaAreas = st.metaAreas := by
    dsimp only [stOut, mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]
  have hbytes_out : liveUserAllocByteSum stOut ≤ lb - oldReq + newReq := by
    unfold liveUserAllocByteSum; rw [hstOut_grps]
    have hset := list_map_sum_set (fun g => (groupUserAllocReqs g).sum) st.groups hgPos g'
    have hg0_s : (groupUserAllocReqs g0).sum = oldReq := by
      unfold groupUserAllocReqs; rw [hg0_slots]; simp [slotUserAllocReq]
    have hg'_s : (groupUserAllocReqs g').sum = newReq := by
      unfold groupUserAllocReqs; dsimp only [g', mremapResizeGroup]; simp [slotUserAllocReq]
    have := h.live_bytes_le; unfold liveUserAllocByteSum at this; dsimp only [g0] at hg0_s; omega
  have hids_eq := (mremapResize_ids_eq (newGroupAddr := newBase) (newPages := newPages) (newReq := newReq)
    hgPos hlen1 hidx0 hsl0).1
  have hne48 : ¬ g'.sc < 48 := by dsimp only [g', mremapResizeGroup]; rw [hsc63]; unfold MMAP_SC; omega
  have hroot_out : ∀ g ∈ stOut.groups, RootGroupPhysBounded g := fun g hg => by
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · exact fun h48 => absurd h48 hne48
    · exact h.root_phys_ok g hg0
  have hsl_out : ∀ g ∈ stOut.groups, SlottedMinReqOk g := fun g hg => by
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · exact fun h48 => absurd h48 hne48
    · exact h.slotted_req_ok g hg0
  have hmm_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr
    rw [hstOut_grps] at hg
    rcases mem_set_cases hg with rfl | hg0
    · unfold groupUserAllocReqs at hr; dsimp only [g', mremapResizeGroup] at hr
      simp [slotUserAllocReq] at hr; rw [hr]; exact hnew_thr
    · exact h.mmap63_req_ge g hg0 h63 r hr
  refine ⟨hold_lb, {
    state_inv := hinvOut
    pool_inv := hpoolOut
    phys_conserved := by
      have hpc := h.phys_conserved; have hu1 := hused.1
      have hmul : g0.mapPages * 4096 ≤ newPages * 4096 := Nat.mul_le_mul_right 4096 hmp_le
      omega
    slots_conserved := by have hsc := h.slots_conserved; have hu2 := hused.2; omega
    meta_areas_le := by rw [hstOut_ma]; exact h.meta_areas_le
    root_phys_ok := hroot_out
    slotted_req_ok := hsl_out
    mmap63_req_ge := hmm_out
    live_blocks_le := by rw [hids_eq]; exact h.live_blocks_le
    live_bytes_le := hbytes_out
  }⟩

end VerifiedLibraries.Mallocng.Pure
