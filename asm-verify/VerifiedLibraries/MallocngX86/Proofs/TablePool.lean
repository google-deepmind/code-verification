/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.TablePoolStep

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.MallocImpl
import VerifiedLibraries.MallocngX86.Proofs.FreeImpl
import VerifiedLibraries.MallocngX86.Proofs.ReallocImpl

/-!
# Multi-Resize SSE2 `SwissTable` Allocator Pool & Staged Startup (`VerifiedLibraries.MallocngX86.Proofs.TablePool`)

Assembles the x86-64 allocator-side staged-startup (`PoolInitHeap`, `PoolInitHeapCore`),
multi-resize SSE2 `+16` `SwissTable` pool (`TablePool`, `TablePoolCore`, supporting requests
`17 * 2^k + 16` via `IsSwissTableReq16` / `tableAllocCost16`), one-shot `Stdout` borrow
(`TableStdoutBorrow`), and mode-indexed `MallocngX86Iface` (`mkPoolMallocngX86Iface`) over
`TablePoolBase`, `TablePoolStep`, and the ghost mode token in `HeapP`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity vmaTokenSlotCost)
open ProofLib.V4 (Val)
open ProofLib.X86.V4 (ccSysv6)
open ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

private theorem inv_groups_wf {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ∀ g ∈ st.groups, Pure.GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## 1. Ghost Mode Tag & Encoding -/

/-- Ghost mode tag coordinating `PoolModeHeapCore` with `PoolInitHeapCore`, `TablePoolCore`,
    and `TableStdoutBorrow`. -/
public inductive ModeTag where
  | plain
  | borrow (e0 gidLo bStart nb lu lt : Nat)
  deriving DecidableEq, Repr

/-- Prefix-free unary byte encoding of `n : Nat` (`n` copies of `1#8` terminated by `0#8`). -/
@[expose] public def encNat (n : Nat) : List (BitVec 8) :=
  List.replicate n 1#8 ++ [0#8]

public theorem encNat_append_inj :
    ∀ {m n : Nat} {xs ys : List (BitVec 8)},
      encNat m ++ xs = encNat n ++ ys → m = n ∧ xs = ys
  | 0, 0, xs, ys, h => by
    simp only [encNat, List.replicate_zero, List.nil_append, List.singleton_append,
      List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | 0, n + 1, xs, ys, h => by
    simp only [encNat, List.replicate_zero, List.replicate_succ, List.nil_append,
      List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | m + 1, 0, xs, ys, h => by
    simp only [encNat, List.replicate_zero, List.replicate_succ, List.nil_append,
      List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | m + 1, n + 1, xs, ys, h => by
    simp only [encNat, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨hm, hxs⟩ := encNat_append_inj h.2
    exact ⟨congrArg Nat.succ hm, hxs⟩

/-- Injective `List (BitVec 8)` encoding of `ModeTag` for `modeTokAuth` / `modeTokFrag`. -/
@[expose] public def ModeTag.encode : ModeTag → List (BitVec 8)
  | .plain => [0#8]
  | .borrow e0 gidLo bStart nb lu lt =>
    1#8 :: (encNat e0 ++ (encNat gidLo ++ (encNat bStart ++ (encNat nb ++ (encNat lu ++ (encNat lt ++ []))))))

public theorem ModeTag.encode_injective {t1 t2 : ModeTag} (h : t1.encode = t2.encode) : t1 = t2 := by
  cases t1 with
  | plain =>
    cases t2 with
    | plain => rfl
    | borrow _ _ _ _ _ _ =>
      simp only [ModeTag.encode, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | borrow e0 g0 b0 n0 u0 l0 =>
    cases t2 with
    | plain =>
      simp only [ModeTag.encode, List.cons.injEq] at h
      exact absurd h.1 (by decide)
    | borrow e1 g1 b1 n1 u1 l1 =>
      injection h with _ h
      obtain ⟨he, h⟩ := encNat_append_inj h
      obtain ⟨hg, h⟩ := encNat_append_inj h
      obtain ⟨hb, h⟩ := encNat_append_inj h
      obtain ⟨hn, h⟩ := encNat_append_inj h
      obtain ⟨hu, h⟩ := encNat_append_inj h
      obtain ⟨hl, _⟩ := encNat_append_inj h
      subst he hg hb hn hu hl
      rfl

/-! ## 2. Pure State Predicates (`InitHeapPred`, `PoolStatePred`, `BorrowPred`) & Transitions -/

/-- Startup physical-extra surplus accumulated per live allocation (`344,064 + initSurplus e = poolReserve e`). -/
@[expose] public def initSurplus (n : Nat) : Nat :=
  if n == 0 then 0 else 12288 + 16384 * (n - 1)

public theorem poolReserve_eq_add_initSurplus (e : Nat) :
    344064 + initSurplus e = poolReserve e := by
  unfold initSurplus poolReserve
  cases e <;> simp <;> omega

private theorem mallocPhysCost_ge_131120 {req : Nat} (h1 : 1 ≤ req) :
    131120 ≤ Pure.mallocPhysCost req := by
  unfold Pure.mallocPhysCost
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_min.mpr ⟨by decide, by omega⟩
  · simp only [hlt, ↓reduceIte]
    unfold Pure.MMAP_THRESHOLD at hlt
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

private theorem mallocSlotsCost_ge_12 (req : Nat) :
    12 ≤ Pure.mallocSlotsCost req := by
  unfold Pure.mallocSlotsCost
  split <;> omega

private theorem isPoolSmall_at_bEnd_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart bEnd : Nat}
    (hb : st.nextGroupId ≤ bEnd) {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    isPoolSmall gidLo bStart bEnd g =
      (decide (0 < g.mapPages ∧ g.sc ≤ 36) && decide (gidLo ≤ g.groupId ∧ g.groupId < bStart)) := by
  have hlt : g.groupId < st.nextGroupId := (inv_groups_wf hinv g hg).1
  unfold isPoolSmall isPoolGid
  have hfalse : ¬ bEnd ≤ g.groupId := by omega
  simp [hfalse]

private theorem smallSpent_self_nextGroupId {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    smallSpent st.nextGroupId st.nextGroupId st.nextGroupId st = 0 := by
  unfold smallSpent
  have hnil : st.groups.filter (isPoolSmall st.nextGroupId st.nextGroupId st.nextGroupId) = [] := by
    refine List.filter_eq_nil_iff.mpr fun g hg => ?_
    rw [isPoolSmall_at_bEnd_ge_next hinv (Nat.le_refl _) hg]
    simp
  rw [hnil]; rfl

private theorem poolCountsOk_self_nextGroupId {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    PoolCountsOk st.nextGroupId st.nextGroupId st.nextGroupId st := by
  intro r _hr
  have hnil : st.groups.filter
      (fun g => isPoolSmall st.nextGroupId st.nextGroupId st.nextGroupId g && (g.sc == r)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun g hg => ?_
    rw [Bool.and_eq_true]
    rintro ⟨hps, _⟩
    rw [isPoolSmall_at_bEnd_ge_next hinv (Nat.le_refl _) hg] at hps
    simp at hps; omega
  rw [hnil]; simp

private theorem metaSupply_nonempty_of_counts {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hma1 : 1 ≤ st.metaAreas.length)
    (hsl5 : Pure.slottedUserAllocCount st ≤ 5)
    (hmm26 : Pure.mmap63UserAllocCount st ≤ 26) :
    st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount := by
  have h7 := (Pure.groups_length_and_meta_supply_of_small_counts hinv hcw.1 hsl5 hmm26).2.2.2 hma1
  cases hf : st.freeMetaRing with
  | nil =>
    rw [hf] at h7; simp at h7; exact Or.inr (by omega)
  | cons _ _ => exact Or.inl (by simp)

private theorem slot_req_lt_mmap_of_sc48 {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gPos idx allocId req off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48) :
    req < Pure.MMAP_THRESHOLD := by
  apply Classical.byContradiction
  intro hge
  have hgw := inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hw := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hw
  have h63 := hw.2.2.2.2.1 (Nat.le_of_not_lt hge)
  unfold Pure.MMAP_SC at h63; omega

private theorem inPlaceResizeState_zero_eq {st : Pure.MallocngState}
    {gPos idx allocId off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId 0 off) :
    Pure.inPlaceResizeState st gPos idx allocId 0 off = st := by
  unfold Pure.inPlaceResizeState
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only
  have hset_sl : (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId 0 off) =
      (st.groups[gPos]'hgPos).slots := by
    rw [← hsl, List.set_getElem_self]
  have hset_g : { (st.groups[gPos]'hgPos) with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId 0 off) } =
      st.groups[gPos]'hgPos := by
    rw [hset_sl]
  rw [hset_g, List.set_getElem_self]

/-! ### `InitHeapPred` & Transitions -/

/-- Pure state predicate for startup stage `k` (`PoolInitHeap k pa sa`). -/
@[expose] public def InitHeapPred (k : Nat) : HeapStatePred :=
  fun st _pa pe _sa _se =>
    CommonStructWf st ∧
    Pure.totalUserAllocCount st ≤ k ∧
    (1 ≤ k → 1 ≤ st.metaAreas.length) ∧
    initSurplus (Pure.totalUserAllocCount st) + swissSurplus st ≤ pe

public theorem initHeapPred_shiftMono (k : Nat) : (InitHeapPred k).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun _ _ ⟨hcw, htot, hma, hsurp⟩ =>
    ⟨hcw, htot, hma, by omega⟩

public theorem initHeapPred_zero_empty (brk0 : BitVec 64) (pa sa : Nat) :
    InitHeapPred 0 (Pure.MallocngState.empty brk0) pa 0 sa 0 := by
  refine ⟨commonStructWf_empty brk0, ?_, fun h => by omega, ?_⟩
  · simp [Pure.totalUserAllocCount, Pure.slottedUserAllocCount, Pure.mmap63UserAllocCount,
      Pure.MallocngState.empty]
  · simp [Pure.totalUserAllocCount, Pure.slottedUserAllocCount, Pure.mmap63UserAllocCount,
      swissSurplus, initSurplus, Pure.MallocngState.empty]

public theorem initHeapPred_step_slotted {k pa pe sa se req physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hk5 : k ≤ 5) (_hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpcost : Pure.mallocPhysCost req ≤ pa)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred k st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    InitHeapPred (k + 1) st'' (pa - Pure.mallocPhysCost req)
      (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req)
      (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨hcw, htot, _, hsurp⟩ := hP
  obtain ⟨hcw'', hma1, hsl'', hmm'', _, sc, gPos, st', hgPos, hsc48, hch, hg_sc, hextra,
    hsurp'', _, _, _, _, _, _, _⟩ := SlottedOpenStep.common_and_surplus hinv hcw hstep
  have htot'' : Pure.totalUserAllocCount st'' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have husage : ∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (st.usageByClass.getD c 0#64).toNat < 8 :=
    fun c hc hall0 => usage_lt_eight_of_masks_zero hinv hcw.1
      (by unfold Pure.totalUserAllocCount at htot; omega) hc hall0
  have hstd : (pa + pe) - smallUsagePhysCap sc req ≤ physRem :=
    hextra.2.2.2.2.2.2.2.2.1 husage
  have hcap_le := smallUsagePhysCap_add_surplus_le_mallocPhysCost hlt hsc48 hch
  have hrmax : reqSwissSurplus (st'.groups[gPos]'hgPos) req ≤ maxReqSwissSurplus sc req := by
    simpa [hg_sc] using reqSwissSurplus_le_max (st'.groups[gPos]'hgPos) req
  have his_step : initSurplus (Pure.totalUserAllocCount st + 1) ≤
      initSurplus (Pure.totalUserAllocCount st) + 16384 := by
    have hn : ∀ n : Nat, initSurplus (n + 1) ≤ initSurplus n + 16384 := by
      intro n
      cases n with
      | zero => decide
      | succ m =>
        have hne1 : (m + 2 == 0) = false := rfl
        have hne2 : (m + 1 == 0) = false := rfl
        simp only [initSurplus, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        omega
    exact hn _
  refine ⟨hcw'', by omega, fun _ => hma1, ?_⟩
  rw [htot'']; omega

public theorem initHeapPred_step_mmap {k pa pe sa se req physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hk5 : k ≤ 5) (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hpcost : Pure.mallocPhysCost req ≤ pa)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred k st pa pe sa se)
    (hstep : Mmap63OpenStep false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    InitHeapPred (k + 1) st' (pa - Pure.mallocPhysCost req)
      (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req)
      (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨hcw, htot, hma_k, hsurp⟩ := hP
  obtain ⟨hcw', hma1, hsl', hmm', _, hsurp', _, _, _, _⟩ :=
    Mmap63OpenStep.common_and_surplus hge hcw hstep
  have htot' : Pure.totalUserAllocCount st' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hcost_eq : Pure.mallocPhysCost req = AsmCore.pageAlignUp (req + 20) + 16384 := by
    unfold Pure.mallocPhysCost AsmCore.pageAlignUp AsmCore.PAGE_SIZE
    simp only [Nat.not_lt.mpr hge, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]
  refine ⟨hcw', by omega, fun _ => hma1, ?_⟩
  rw [htot', hsurp']
  by_cases ht0 : Pure.totalUserAllocCount st = 0
  · rw [ht0] at hsurp ⊢
    change initSurplus 1 + swissSurplus st ≤ _
    have hi1 : initSurplus 1 = 12288 := rfl
    have hi0 : initSurplus 0 = 0 := rfl
    rw [hi0] at hsurp; rw [hi1]
    rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hlo, _⟩ <;> omega
  · have hk1 : 1 ≤ k := by omega
    have hsupply := metaSupply_nonempty_of_counts hinv hcw (hma_k hk1)
      (by unfold Pure.totalUserAllocCount at htot; omega)
      (by unfold Pure.totalUserAllocCount at htot; omega)
    rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, _⟩ | ⟨_, hfr0, hav0, _⟩
    · have his_step : initSurplus (Pure.totalUserAllocCount st + 1) =
          initSurplus (Pure.totalUserAllocCount st) + 16384 := by
        unfold initSurplus; cases h : Pure.totalUserAllocCount st <;> simp_all <;> omega
      omega
    · exfalso; rcases hsupply with hne | hpos
      · exact hne hfr0
      · omega

public theorem initHeapPred_free_3_to_2 {pa pe sa se gPos idx allocId req off unmapPages slotRef : Nat}
    {st st' : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 3 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    InitHeapPred 2 st' (pa + Pure.freePhysRefund req)
      (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + slotRef) := by
  obtain ⟨hcw, htot, hma, hsurp⟩ := hP
  have hcs := FreeBlockOpenPost.common_and_surplus hinv hcw hgPos hidx hsl hpost
  obtain ⟨hcw', hma_eq, hng_eq, _, _, _, htot_dec, _, _, _, hsp_ref⟩ := hcs
  have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
  have hb := (hsp_ref st.nextGroupId st.nextGroupId st.nextGroupId).2.1
  rw [smallSpent_self_nextGroupId hinv, ← hng_eq, smallSpent_self_nextGroupId hpost.inv] at hb
  have his_mono : initSurplus (Pure.totalUserAllocCount st') ≤
      initSurplus (Pure.totalUserAllocCount st) := by
    have hn : ∀ n : Nat, initSurplus n ≤ initSurplus (n + 1) := by
      intro n; unfold initSurplus; cases n <;> simp <;> omega
    simpa [← htot_dec] using hn (Pure.totalUserAllocCount st')
  exact ⟨hcw', by omega, fun _ => by have := hma (by decide); omega, by omega⟩

public theorem initHeapPred_inplace {pa pe sa se allocId oldReq newReq gPos idx off : Nat}
    {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 2 st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq) (hnew_thr : newReq ≤ 131051)
    (hphys : Pure.reallocPhysCost newReq ≤ pa) :
    InitHeapPred 2 (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se) := by
  by_cases hnew1 : 1 ≤ newReq
  · obtain ⟨hcw, htot, hma, hsurp⟩ := hP
    have hnew_lt : newReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
    obtain ⟨hcw', hma_eq, _, hsl_eq, hmm_eq, _, _, _, _, hsurp_le⟩ :=
      inPlaceResizeState_common_and_surplus hinv hcw hgPos hidx hsl hsc48 hle hnew1 hnew_lt
    have hold_lt := slot_req_lt_mmap_of_sc48 hinv hgPos hidx hsl hsc48
    have href0 : Pure.freePhysRefund oldReq = 0 := by simp [Pure.freePhysRefund, hold_lt]
    have hrc : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
    have htot_eq : Pure.totalUserAllocCount (Pure.inPlaceResizeState st gPos idx allocId newReq off) =
        Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
    refine ⟨hcw', by omega, fun h => by have := hma h; omega, ?_⟩
    rw [htot_eq, href0, Nat.add_zero, Nat.sub_sub_self hphys, hrc] at *; omega
  · have hz_new : newReq = 0 := by omega
    have hz_old : oldReq = 0 := by omega
    subst hz_new; subst hz_old
    rw [inPlaceResizeState_zero_eq hgPos hidx hsl]
    obtain ⟨hcw, htot, hma, hsurp⟩ := hP
    exact ⟨hcw, htot, hma, by omega⟩

public theorem initHeapPred_mremap {pa pe sa se allocId oldReq newReq gPos off newPages slotDiff : Nat}
    {newBase : BitVec 64} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 2 st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hnp_eq : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    InitHeapPred 2 (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      pe (sa - slotDiff) se := by
  obtain ⟨hcw, htot, hma, hsurp⟩ := hP
  have hmp_pos : 0 < newPages := by
    unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize Pure.MMAP_THRESHOLD at *
    omega
  obtain ⟨hcw', hma_eq, _, hsl_eq, hmm_eq, _, hsurp_eq, _, _, _⟩ :=
    mremapResizeState_common_and_surplus (newBase := newBase) (off := off)
      hinv hcw hgPos hidx0 hsl0 hsc63 hmp_pos hthr
  have htot_eq : Pure.totalUserAllocCount
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off) =
      Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
  exact ⟨hcw', by omega, fun h => by have := hma h; omega, by rw [htot_eq, hsurp_eq]; exact hsurp⟩

/-! ### `PoolStatePred` & Transitions -/

/-- Pure state predicate for `TablePoolCore nb lu lt sc`. -/
@[expose] public def PoolStatePred (nb lu lt : Nat) (sc : Bool) : HeapStatePred :=
  fun st pa pe sa se =>
    pa = 0 ∧ sa = 0 ∧
    CommonStructWf st ∧
    1 ≤ st.metaAreas.length ∧
    lt ≤ 2 ∧
    ∃ (e gidLo bStart bEnd : Nat),
      e ≤ 3 ∧
      (sc = true → e ≤ 2 ∧ bStart = gidLo ∧ bEnd = gidLo) ∧
      gidLo ≤ bStart ∧ bStart ≤ bEnd ∧ bEnd ≤ st.nextGroupId ∧
      Pure.totalUserAllocCount st ≤ e + lt ∧
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) ∧
      PoolCountsOk gidLo bStart bEnd st ∧
      (if sc then 1000 else 500) ≤ 2 * mappedGroupCount st + se ∧
      180224 * sc.toNat + (nb - lu) + poolReserve e + swissSurplus st ≤
        pe + smallSpent gidLo bStart bEnd st

public theorem poolStatePred_mono {nb nb' lu lt : Nat} {sc : Bool} (hle : nb' ≤ nb)
    {st : Pure.MallocngState} {pa pe sa se : Nat}
    (h : PoolStatePred nb lu lt sc st pa pe sa se) :
    PoolStatePred nb' lu lt sc st pa pe sa se := by
  obtain ⟨rfl, rfl, hcw, hma, hlt2, e, gidLo, bStart, bEnd, he3, hsc, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := h
  exact ⟨rfl, rfl, hcw, hma, hlt2, e, gidLo, bStart, bEnd, he3, hsc, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, by omega⟩

public theorem poolStatePred_of_initHeap2 {nb pe se : Nat} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hP : InitHeapPred 2 st (Pure.HASHBROWN_POOL_OVERHEAD + nb) pe 2048 se) :
    PoolStatePred nb 0 0 true st 0 (Pure.HASHBROWN_POOL_OVERHEAD + nb + pe) 0 (2048 + se) := by
  obtain ⟨hcw, htot2, hma, hsurp⟩ := hP
  have hma1 : 1 ≤ st.metaAreas.length := hma (by decide)
  let e := Pure.totalUserAllocCount st
  let gid := st.nextGroupId
  have hres := poolReserve_eq_add_initSurplus e
  have hovh : Pure.HASHBROWN_POOL_OVERHEAD = 524288 := rfl
  refine ⟨rfl, rfl, hcw, hma1, by decide, e, gid, gid, gid, by omega,
    fun _ => ⟨htot2, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    by omega, ?_, poolCountsOk_self_nextGroupId hinv, by simp; omega, ?_⟩
  · intro g hg hps
    rw [isPoolSmall_at_bEnd_ge_next hinv (Nat.le_refl _) hg] at hps
    simp at hps; omega
  · rw [smallSpent_self_nextGroupId hinv]
    simp only [Bool.toNat_true, Nat.mul_one, Nat.sub_zero, Nat.add_zero]
    dsimp only [e] at hres ⊢; omega

public theorem poolStatePred_to_plain_budgets {nb pe se : Nat} {sc : Bool} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb 0 0 sc st 0 pe 0 se) :
    nb ≤ pe ∧ 64 ≤ se := by
  obtain ⟨_, _, hcw, _, _, e, gidLo, bStart, bEnd, he3, _, _, _, _, htot, hwf, hcnt, hse, hbud⟩ := hP
  have hsl : Pure.slottedUserAllocCount st ≤ e + 1 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hsp := (smallSpent_le_poolReserve_add_surplus hinv hcw he3 hsl hwf hcnt).1
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by unfold Pure.totalUserAllocCount at htot; omega)
    (by unfold Pure.totalUserAllocCount at htot; omega)
  have h500 : 500 ≤ 2 * mappedGroupCount st + se := by cases sc <;> simp at hse <;> omega
  exact ⟨by omega, by omega⟩

private theorem swissSlotted16_stride_vs_page {req sc : Nat}
    (hswiss : IsSwissTableReq16 req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hch : SlottedSizeClassChoice req sc) :
    (39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
      AsmCore.pageAlignUp (req + 20) ≤ tableAllocCost16 req) ∨
    (((Pure.isSwissSmallChainSc sc = true ∧ (24 ≤ sc → Pure.isSwissRetainedRootSc sc = true ∧ sc ≤ 36)) ∨
        (sc = 32 ∨ sc = 36)) ∧
      Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20)) := by
  rcases isSwissTableReq16_lt_mmap_cases hswiss hlt with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hch with rfl | ⟨_, hev, _, _⟩
    · right; decide
    · exfalso; revert hev; decide
  · rcases hch with rfl | ⟨_, hev, _, _⟩
    · right; decide
    · exfalso; revert hev; decide
  · rcases hch with rfl | ⟨_, hev, _, _⟩
    · right; decide
    · exfalso; revert hev; decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> right <;> decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · right; decide
    · exfalso; revert h32; decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · right; decide
    · exfalso; revert h32; decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · left; decide
    · exfalso; revert h32; decide
  · rcases hch with rfl | ⟨h32, _, _, _⟩
    · left; decide
    · exfalso; revert h32; decide

public theorem poolStatePred_malloc_slotted_pre {nb lu lt : Nat} {scFlag : Bool}
    {st : Pure.MallocngState} {pe se req sc : Nat}
    (hpre_req : IsSwissTableReq16 req ∧ lt < 2 ∧ lu + tableAllocCost16 req ≤ nb)
    (hlt : req < Pure.MMAP_THRESHOLD)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hch : SlottedSizeClassChoice req sc) :
    AllocSlotFastSmallPre sc req st pe se := by
  obtain ⟨hswiss, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, hma1, _, e, gidLo, bStart, bEnd, he3, _, _, _, _, htot, hwf, hcnt, hse, hbud⟩ := hP
  have hsl_e1 : Pure.slottedUserAllocCount st ≤ e + 1 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)
  have h500 : 500 ≤ 2 * mappedGroupCount st + se := by cases scFlag <;> simp at hse <;> omega
  have hse2 : 2 ≤ se := by omega
  have h7 := (Pure.groups_length_and_meta_supply_of_small_counts hinv hcw.1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)).2.2.2 hma1
  have hdepth7 : Pure.allocSlotMaxDepth sc + 1 ≤ 7 := by
    have hsc48 : sc < 48 := by
      have hs := Pure.sizeToClass_lt_48 hlt
      rcases hch with rfl | ⟨h32, _, _, rfl⟩ <;> omega
    exact (by decide : ∀ s : Fin 48, Pure.allocSlotMaxDepth s.val + 1 ≤ 7) ⟨sc, hsc48⟩
  have ⟨hsp_base, hsp_tight⟩ := smallSpent_le_poolReserve_add_surplus hinv hcw he3 hsl_e1 hwf hcnt
  refine ⟨fun c hc hall0 => usage_lt_eight_of_masks_zero hinv hcw.1 (by omega) hc hall0,
    by omega, ?_⟩
  rcases swissSlotted16_stride_vs_page hswiss hlt hch with
    ⟨h39, h1, hpg_lt, hpg_cost⟩ | ⟨hcls, hstr_le⟩
  · exact Or.inl ⟨h39, h1, hpg_lt, by omega, hse2⟩
  · refine Or.inr (Or.inl ⟨?_, hstr_le, hse2⟩)
    rcases hcls with ⟨hchain, hge24⟩ | h32_36
    · refine Or.inl ⟨hchain, fun hall0 => ?_⟩
      by_cases h23 : sc ≤ 23
      · simp only [h23, ↓reduceIte]; omega
      · simp only [h23, ↓reduceIte]
        obtain ⟨hret, hle36⟩ := hge24 (by omega)
        have ht := hsp_tight sc hle36 hret hall0
        omega
    · refine Or.inr ⟨h32_36, fun hall0 => ?_⟩
      rcases h32_36 with rfl | rfl
      · have ht := hsp_tight 32 (by decide) (by decide) hall0; omega
      · have ht := hsp_tight 36 (by decide) (by decide) hall0; omega

private theorem mapped_and_small_eq_of_zero_new_mmap
    {st st' : Pure.MallocngState} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st')
    (hzero : ∀ g' ∈ st'.groups, 0 < g'.mapPages → ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) :
    mappedGroupCount st' = mappedGroupCount st ∧
    smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st ∧
    ((∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      ∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g') ∧
    (PoolCountsOk gidLo bStart bEnd st → PoolCountsOk gidLo bStart bEnd st') := by
  have hmatch_bwd : ∀ g' ∈ st'.groups, 0 < g'.mapPages →
      ∃ g0 ∈ st.groups, g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧
        g'.lastIdx = g0.lastIdx ∧ g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g' hg' hmp
    rcases hrel.1 g' hg' with ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr, _⟩ | ⟨hge_ng, _⟩
    · exact ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr⟩
    · obtain ⟨g0, hg0, hid⟩ := hzero g' hg' hmp
      have hlt_ng := (inv_groups_wf hinv g0 hg0).1
      omega
  have hmc_le1 : mappedGroupCount st' ≤ mappedGroupCount st :=
    nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd' fun g' hg' hp => by
      obtain ⟨g0, hg0, hid, _, _, hmp, _⟩ := hmatch_bwd g' hg' (by simpa using hp)
      exact ⟨g0, hg0, hid, by simpa [← hmp] using hp⟩
  have hmc_le2 : mappedGroupCount st ≤ mappedGroupCount st' :=
    nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ (inv_groupId_nodup hinv)
      fun g0 hg0 hp => by
        obtain ⟨g', hg', hid, _, _, hmp, _⟩ := hrel.2 g0 hg0
        exact ⟨g', hg', hid.symm, by simpa [hmp] using hp⟩
  have hsp_le1 : smallSpent gidLo bStart bEnd st' ≤ smallSpent gidLo bStart bEnd st :=
    nodup_filter_sum_le _ _ _ _ hnd' fun g' hg' hps _ => by
      have hmp : 0 < g'.mapPages := by
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps; exact hps.1.1
      obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_bwd g' hg' hmp
      have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
        unfold isPoolSmall isPoolGid at hps ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps
      exact ⟨g0, hg0, hid, hps0, by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
  have hsp_le2 : smallSpent gidLo bStart bEnd st ≤ smallSpent gidLo bStart bEnd st' :=
    nodup_filter_sum_le _ _ _ _ (inv_groupId_nodup hinv) fun g0 hg0 hps0 _ => by
      obtain ⟨g', hg', hid, hsc, _, hmp_eq, _⟩ := hrel.2 g0 hg0
      have hps' : isPoolSmall gidLo bStart bEnd g' = true := by
        unfold isPoolSmall isPoolGid at hps0 ⊢; rw [hid, hsc, hmp_eq]; exact hps0
      exact ⟨g', hg', hid.symm, hps', by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
  refine ⟨Nat.le_antisymm hmc_le1 hmc_le2, Nat.le_antisymm hsp_le1 hsp_le2, ?_, ?_⟩
  · intro hwf g' hg' hps'
    have hmp : 0 < g'.mapPages := by
      simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps'; exact hps'.1.1
    obtain ⟨g0, hg0, hid, hsc, hli, hmp_eq, _⟩ := hmatch_bwd g' hg' hmp
    have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
      unfold isPoolSmall isPoolGid at hps' ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps'
    obtain ⟨h1, h2, h3, h4⟩ := hwf g0 hg0 hps0
    unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *
    rw [hsc, hli, hmp_eq]
    exact ⟨h1, h2, h3, h4⟩
  · intro hcnt r hr32
    refine Nat.le_trans
      (nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd' fun g' hg' hp => ?_)
      (hcnt r hr32)
    rw [Bool.and_eq_true, beq_iff_eq] at hp
    have hmp : 0 < g'.mapPages := by
      simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
    obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_bwd g' hg' hmp
    have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
      unfold isPoolSmall isPoolGid at hp ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hp.1
    exact ⟨g0, hg0, hid, by simp [hps0, ← hsc, hp.2]⟩

private theorem swissSlotted16_maxSurplus_le_cost {req sc : Nat}
    (hswiss : IsSwissTableReq16 req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hch : SlottedSizeClassChoice req sc) :
    maxReqSwissSurplus sc req ≤ tableAllocCost16 req := by
  rcases swissSlotted16_sizeClass_props hswiss hlt hch with
    ⟨hlt8, hchain⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · have hlt32 : sc < 32 := by
      revert hchain; unfold Pure.isSwissSmallChainSc
      by_cases h : sc < 32
      · intro _; exact h
      · simp only [Bool.or_eq_true, beq_iff_eq]; omega
    unfold maxReqSwissSurplus tableAllocCost16
    simp [show sc < 48 by omega, show ¬ sc = 36 by omega, show ¬ sc = 32 by omega,
      beq_false_of_ne (by omega : req ≠ 69648), beq_false_of_ne (by omega : req ≠ 34832),
      beq_false_of_ne (by omega : req ≠ 17424), beq_false_of_ne (by omega : req ≠ 8720), hlt8]
  all_goals decide

private theorem nodup_key_eq_of_mem {α : Type} {key : α → Nat} {xs : List α} {a b : α}
    (hnd : (xs.map key).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hk : key a = key b) : a = b := by
  induction xs with
  | nil => nomatch ha
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hta
    · rcases List.mem_cons.mp hb with rfl | htb
      · rfl
      · exact absurd (hk ▸ List.mem_map_of_mem htb) hnd.1
    · rcases List.mem_cons.mp hb with rfl | htb
      · exact absurd (hk.symm ▸ List.mem_map_of_mem hta) hnd.1
      · exact ih hnd.2 hta htb

private theorem nodup_filter_beq_eq_singleton {α : Type} (key : α → Nat) {xs : List α} {a : α}
    (hnd : (xs.map key).Nodup) (ha : a ∈ xs) :
    xs.filter (fun x => key x == key a) = [a] := by
  induction xs with
  | nil => nomatch ha
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with hxa | htl
    · subst hxa
      have hnone : tl.filter (fun y => key y == key a) = [] := by
        refine List.filter_eq_nil_iff.mpr fun y hy => ?_
        simp only [beq_iff_eq]
        intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hy)
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, hnone]
    · have hne : (key x == key a) = false :=
        beq_false_of_ne fun heq => hnd.1 (heq.symm ▸ List.mem_map_of_mem htl)
      simp [hne, ih hnd.2 htl]

private theorem mapped_and_small_of_one_new_mmap
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st')
    (hnewG : newG ∈ st'.groups) (hmp_new : 0 < newG.mapPages) (hng_new : st.nextGroupId ≤ newG.groupId)
    (honly1 : ∀ g' ∈ st'.groups, 0 < g'.mapPages →
      g'.groupId = newG.groupId ∨ ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) :
    mappedGroupCount st' = mappedGroupCount st + 1 ∧
    smallSpent gidLo bStart bEnd st' =
      smallSpent gidLo bStart bEnd st +
        (if isPoolSmall gidLo bStart bEnd newG then newG.physBytes else 0) ∧
    (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true →
      g' = newG ∨ ∃ g0 ∈ st.groups, isPoolSmall gidLo bStart bEnd g0 = true ∧
        g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
        g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride) ∧
    (∀ r < 32,
      (st'.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length ≤
        (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length +
          (if isPoolSmall gidLo bStart bEnd newG && (newG.sc == r) then 1 else 0)) := by
  have hmatch_old : ∀ g' ∈ st'.groups, 0 < g'.mapPages → g'.groupId ≠ newG.groupId →
      ∃ g0 ∈ st.groups, g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧
        g'.lastIdx = g0.lastIdx ∧ g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g' hg' hmp hne
    rcases hrel.1 g' hg' with ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr, _⟩ | ⟨hge_ng, _⟩
    · exact ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr⟩
    · rcases honly1 g' hg' hmp with hid_eq | ⟨g0, hg0, hid⟩
      · exact absurd hid_eq hne
      · have := (inv_groups_wf hinv g0 hg0).1; omega
  have hlen_part : ∀ (p : Pure.GroupDesc → Bool),
      (∀ g, p g = true → 0 < g.mapPages) →
      (∀ g1 g2 : Pure.GroupDesc, g1.groupId = g2.groupId → g1.sc = g2.sc →
        g1.mapPages = g2.mapPages → p g1 = p g2) →
      (st'.groups.filter p).length =
        (st.groups.filter p).length + (if p newG then 1 else 0) := by
    intro p hp_mp hp_congr
    let q : Pure.GroupDesc → Bool := fun g => g.groupId == newG.groupId
    have hsplit : (st'.groups.filter p).length =
        ((st'.groups.filter p).filter q).length +
          ((st'.groups.filter p).filter (fun g => !q g)).length := by
      have hp0 := sum_filter_partition (st'.groups.filter p) q (fun _ => 1)
      have hones : ∀ xs : List Pure.GroupDesc, (xs.map fun _ => 1).sum = xs.length := by
        intro xs; induction xs with | nil => rfl | cons _ tl ih => simp [ih]; omega
      rw [hones, hones, hones] at hp0; exact hp0
    have hq_eq : (st'.groups.filter p).filter q = [newG].filter p := by
      have hc : (st'.groups.filter p).filter q = (st'.groups.filter q).filter p := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      rw [hc, nodup_filter_beq_eq_singleton Pure.GroupDesc.groupId hnd' hnewG]
    have hnq_eq : ((st'.groups.filter p).filter (fun g => !q g)).length =
        (st.groups.filter p).length := by
      rw [List.filter_filter]
      apply Nat.le_antisymm
      · refine nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd'
          fun g' hg' hpg => ?_
        rw [Bool.and_eq_true] at hpg
        have hne : g'.groupId ≠ newG.groupId := by simpa [q] using hpg.1
        obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_old g' hg' (hp_mp g' hpg.2) hne
        exact ⟨g0, hg0, hid, hp_congr g' g0 hid hsc hmp_eq ▸ hpg.2⟩
      · refine nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _
          (inv_groupId_nodup hinv) fun g0 hg0 hp0 => ?_
        obtain ⟨g', hg', hid, hsc, _, hmp_eq, _⟩ := hrel.2 g0 hg0
        have hlt_ng := (inv_groups_wf hinv g0 hg0).1
        have hne : (!q g') = true := by simp [q, show g'.groupId ≠ newG.groupId by omega]
        have hp' : p g' = true := hp_congr g0 g' hid.symm hsc.symm hmp_eq.symm ▸ hp0
        exact ⟨g', hg', hid.symm, by simp [hne, hp']⟩
    rw [hsplit, hq_eq, hnq_eq]
    by_cases hp_new : p newG = true <;> simp [hp_new] <;> omega
  have hmc : mappedGroupCount st' = mappedGroupCount st + 1 := by
    unfold mappedGroupCount
    have h := hlen_part (fun g => decide (0 < g.mapPages)) (fun _ hg => by simpa using hg)
      (fun _ _ _ _ hmp => by simp [hmp])
    simpa [hmp_new] using h
  have hsp : smallSpent gidLo bStart bEnd st' =
      smallSpent gidLo bStart bEnd st +
        (if isPoolSmall gidLo bStart bEnd newG then newG.physBytes else 0) := by
    unfold smallSpent
    let q : Pure.GroupDesc → Bool := fun g => g.groupId == newG.groupId
    have hp0 := sum_filter_partition (st'.groups.filter (isPoolSmall gidLo bStart bEnd))
      q Pure.GroupDesc.physBytes
    have hq_eq : (st'.groups.filter (isPoolSmall gidLo bStart bEnd)).filter q =
        [newG].filter (isPoolSmall gidLo bStart bEnd) := by
      have hc : (st'.groups.filter (isPoolSmall gidLo bStart bEnd)).filter q =
          (st'.groups.filter q).filter (isPoolSmall gidLo bStart bEnd) := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      rw [hc, nodup_filter_beq_eq_singleton Pure.GroupDesc.groupId hnd' hnewG]
    have hnq_eq : (((st'.groups.filter (isPoolSmall gidLo bStart bEnd)).filter (fun g => !q g)).map
        Pure.GroupDesc.physBytes).sum =
        ((st.groups.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum := by
      rw [List.filter_filter]
      apply Nat.le_antisymm
      · refine nodup_filter_sum_le _ _ _ _ hnd' fun g' hg' hpg _ => ?_
        rw [Bool.and_eq_true] at hpg
        have hps' : isPoolSmall gidLo bStart bEnd g' = true := hpg.2
        have hmp : 0 < g'.mapPages := by
          simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps'; exact hps'.1.1
        have hne : g'.groupId ≠ newG.groupId := by simpa [q] using hpg.1
        obtain ⟨g0, hg0, hid, hsc, _, hmp_eq, _⟩ := hmatch_old g' hg' hmp hne
        have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
          unfold isPoolSmall isPoolGid at hps' ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps'
        exact ⟨g0, hg0, hid, hps0, by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
      · refine nodup_filter_sum_le _ _ _ _ (inv_groupId_nodup hinv) fun g0 hg0 hps0 _ => ?_
        obtain ⟨g', hg', hid, hsc, _, hmp_eq, _⟩ := hrel.2 g0 hg0
        have hlt_ng := (inv_groups_wf hinv g0 hg0).1
        have hps' : isPoolSmall gidLo bStart bEnd g' = true := by
          unfold isPoolSmall isPoolGid at hps0 ⊢; rw [hid, hsc, hmp_eq]; exact hps0
        have hne : (!q g') = true := by simp [q, show g'.groupId ≠ newG.groupId by omega]
        exact ⟨g', hg', hid.symm, by simp [hne, hps'],
          by simp [Pure.GroupDesc.physBytes, hmp_eq]⟩
    rw [hp0, hq_eq, hnq_eq]
    by_cases hps_new : isPoolSmall gidLo bStart bEnd newG = true <;>
      simp [hps_new] <;> omega
  refine ⟨hmc, hsp, ?_, ?_⟩
  · intro g' hg' hps'
    by_cases hid_eq : g'.groupId = newG.groupId
    · exact Or.inl (nodup_key_eq_of_mem hnd' hg' hnewG hid_eq)
    · have hmp : 0 < g'.mapPages := by
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps'; exact hps'.1.1
      obtain ⟨g0, hg0, hid, hsc, hli, hmp_eq, hstr⟩ := hmatch_old g' hg' hmp hid_eq
      have hps0 : isPoolSmall gidLo bStart bEnd g0 = true := by
        unfold isPoolSmall isPoolGid at hps' ⊢; rw [← hid, ← hsc, ← hmp_eq]; exact hps'
      exact Or.inr ⟨g0, hg0, hps0, hid, hsc, hli, hmp_eq, hstr⟩
  · intro r _
    refine Nat.le_of_eq (hlen_part (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
      (fun g hg => by
        rw [Bool.and_eq_true] at hg
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.1.1)
      (fun g1 g2 hid hsc hmp => by unfold isPoolSmall isPoolGid; simp [hid, hsc, hmp]))

public theorem poolStatePred_malloc_slotted_post {nb lu lt : Nat} {scFlag : Bool}
    {st st'' : Pure.MallocngState} {pe se req physRem slotsRem : Nat}
    (hpre_req : IsSwissTableReq16 req ∧ lt < 2 ∧ lu + tableAllocCost16 req ≤ nb)
    (hlt : req < Pure.MMAP_THRESHOLD)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hstep : SlottedOpenStep true req pe se st st'' physRem slotsRem) :
    PoolStatePred nb (lu + tableAllocCost16 req) (lt + 1) scFlag st'' 0 physRem 0 slotsRem := by
  obtain ⟨hswiss, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, _, _, e, gidLo, bStart, bEnd, he3, hsc_fn, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨hcw'', hma1'', hsl'', hmm'', hng_le, sc, gPos, st', hgPos, hsc48, hch, hg_sc, hextra,
    hsurp'', _, hmc'', hsp'', _, hnd', hflen'', hprop''⟩ :=
    SlottedOpenStep.common_and_surplus hinv hcw hstep
  have htot'' : Pure.totalUserAllocCount st'' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hsl4 : Pure.slottedUserAllocCount st ≤ poolTierPreTableSlottedMax 2 := by
    change Pure.slottedUserAllocCount st ≤ 4
    unfold Pure.totalUserAllocCount at htot; omega
  have hrmax : reqSwissSurplus (st'.groups[gPos]'hgPos) req ≤ tableAllocCost16 req :=
    Nat.le_trans (hg_sc ▸ reqSwissSurplus_le_max (st'.groups[gPos]'hgPos) req)
      (swissSlotted16_maxSurplus_le_cost hswiss hlt hch)
  have hlift_wf : (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g') →
      (∀ g'' ∈ st''.groups, isPoolSmall gidLo bStart bEnd g'' = true → PoolSmallGroupWf g'') := by
    intro hwf'
    refine hprop'' (fun g => isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) ?_ hwf'
    intro g1 g2 hid hsc hli hmp _ h1 hps2
    have hps1 : isPoolSmall gidLo bStart bEnd g1 = true := by
      unfold isPoolSmall isPoolGid at hps2 ⊢; rwa [hid, hsc, hmp]
    obtain ⟨a, b, c, d⟩ := h1 hps1
    unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [← hsc, ← hli, ← hmp]
    exact ⟨a, b, c, d⟩
  have hlift_cnt : PoolCountsOk gidLo bStart bEnd st' → PoolCountsOk gidLo bStart bEnd st'' := by
    intro hcnt' r hr32
    rw [hflen'' (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
      (fun _ _ hid hsc _ hmp _ => by unfold isPoolSmall isPoolGid; simp [hid, hsc, hmp])]
    exact hcnt' r hr32
  obtain ⟨_, _, hcases⟩ := hextra.2.2.2.2.2.2
  rcases hcases with ⟨hzero, _, rfl, rfl⟩ |
    ⟨newG, hnewG_mem, hnewG_mp, hnewG_gid, hall0, honly1, _, hphys_eq, hslots_eq,
      h39_fn, hch32_fn, h36_fn⟩
  · obtain ⟨hmc', hsp', hwf_imp, hcnt_imp⟩ :=
      mapped_and_small_eq_of_zero_new_mmap hinv hnd' hextra.2.2.2.2.2.1 hzero
    refine ⟨rfl, rfl, hcw'', hma1'', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
      hg1, hg2, Nat.le_trans hg3 hng_le, by omega,
      hlift_wf (hwf_imp hwf), hlift_cnt (hcnt_imp hcnt),
      by rw [hmc'', hmc']; exact hse, ?_⟩
    rw [hsp'', hsp', hsurp'']; omega
  · obtain ⟨hmc', hsp', hor_wf, hcnt_bound⟩ :=
      mapped_and_small_of_one_new_mmap (gidLo := gidLo) (bStart := bStart) (bEnd := bEnd)
        hinv hnd' hextra.2.2.2.2.2.1 hnewG_mem hnewG_mp hnewG_gid honly1
    have hse'' : (if scFlag then 1000 else 500) ≤ 2 * mappedGroupCount st'' + slotsRem := by
      rw [hmc'', hmc']; omega
    rcases swissSlotted16_stride_vs_page hswiss hlt hch with
      ⟨h39, h1, hpg_lt, _⟩ | ⟨hcls, hstr_le⟩
    · obtain ⟨_, hget_some, hng_sc, hng_li, hng_pb, hng_str⟩ := h39_fn ⟨h39, h1, hpg_lt⟩
      have hg_eq : st'.groups[gPos]'hgPos = newG := by
        rw [List.getElem?_eq_getElem hgPos] at hget_some; exact Option.some.inj hget_some
      have hps_new : isPoolSmall gidLo bStart bEnd newG = false := by
        unfold isPoolSmall; simp [show ¬ newG.sc ≤ 36 by omega]
      have hsurp_new : reqSwissSurplus newG req + newG.physBytes = tableAllocCost16 req := by
        rcases swissSlotted16_sizeClass_props hswiss hlt hch with
          ⟨_, hchain⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exfalso; revert hchain; unfold Pure.isSwissSmallChainSc
          simp only [Bool.or_eq_true, beq_iff_eq]; omega
        · omega
        · omega
        · have hpbv : AsmCore.pageAlignUp (34832 + 20) = 36864 := by decide
          rw [hpbv] at hng_pb
          unfold reqSwissSurplus
          simp [hng_sc, hng_li, hng_pb, hng_str]; decide
        · have hpbv : AsmCore.pageAlignUp (69648 + 20) = 73728 := by decide
          rw [hpbv] at hng_pb
          unfold reqSwissSurplus
          simp [hng_sc, hng_li, hng_pb, hng_str]; decide
      refine ⟨rfl, rfl, hcw'', hma1'', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
        hg1, hg2, Nat.le_trans hg3 hng_le, by omega,
        hlift_wf fun g' hg' hps' => ?_,
        hlift_cnt fun r hr32 => ?_, hse'', ?_⟩
      · rcases hor_wf g' hg' hps' with rfl | ⟨g0, hg0, hps0, _, hsc0, hli0, hmp0, _⟩
        · rw [hps_new] at hps'; nomatch hps'
        · obtain ⟨a, b, c, d⟩ := hwf g0 hg0 hps0
          unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [hsc0, hli0, hmp0]
          exact ⟨a, b, c, d⟩
      · have hb := hcnt_bound r hr32; rw [hps_new] at hb; simp at hb
        exact Nat.le_trans hb (hcnt r hr32)
      · rw [hsp'', hsp', hsurp'', hg_eq]; simp only [hps_new, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hnew_wf_and_36 : newG.sc ≤ 36 ∧ PoolSmallGroupWf newG := by
        rcases hcls with ⟨hchain, _⟩ | (rfl | rfl)
        · obtain ⟨hret, hle32, _, hli1, hmod2, _, hpb⟩ := hch32_fn ⟨Or.inl hchain, hstr_le⟩
          exact ⟨by omega, hret, hpb, fun _ => ⟨hli1, hmod2⟩, fun h36 => by omega⟩
        · obtain ⟨hret, hle32, _, hli1, hmod2, _, hpb⟩ := hch32_fn ⟨Or.inr rfl, hstr_le⟩
          exact ⟨by omega, hret, hpb, fun _ => ⟨hli1, hmod2⟩, fun h36 => by omega⟩
        · obtain ⟨hret, hsc36, _, hpb, hli_or⟩ := h36_fn ⟨rfl, hstr_le⟩
          have hreq17 : req = 17424 := by
            rcases swissSlotted16_sizeClass_props hswiss hlt hch with
              ⟨_, hc⟩ | ⟨_, hs, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hs, _⟩ | ⟨_, hs, _⟩
            · exfalso; revert hc; decide
            · omega
            · rfl
            · omega
            · omega
          refine ⟨by omega, hret, hsc36 ▸ hpb, fun hlt32 => by omega, fun _ => ?_⟩
          rcases hli_or with h2 | ⟨_, _, _, hpb_eq⟩
          · exact Or.inl h2
          · right; rw [hpb_eq, hreq17]; decide
      have hps_new : isPoolSmall gidLo bStart bEnd newG = true := by
        unfold isPoolSmall isPoolGid
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hnewG_mp, hnew_wf_and_36.1⟩, by omega, Or.inr (by omega)⟩
      refine ⟨rfl, rfl, hcw'', hma1'', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
        hg1, hg2, Nat.le_trans hg3 hng_le, by omega,
        hlift_wf fun g' hg' hps' => ?_,
        hlift_cnt fun r hr32 => ?_, hse'', ?_⟩
      · rcases hor_wf g' hg' hps' with rfl | ⟨g0, hg0, hps0, _, hsc0, hli0, hmp0, _⟩
        · exact hnew_wf_and_36.2
        · obtain ⟨a, b, c, d⟩ := hwf g0 hg0 hps0
          unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [hsc0, hli0, hmp0]
          exact ⟨a, b, c, d⟩
      · have hb := hcnt_bound r hr32
        by_cases hr_eq : newG.sc = r
        · subst hr_eq
          have ht := (poolSmall_lt32_tight_of_masks_zero (tier := 2) hinv hcw.1 (by decide)
            hr32 hnew_wf_and_36.2.1 hwf hsl4 hall0).1
          simp only [hps_new, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hb
          omega
        · simp only [hps_new, beq_false_of_ne hr_eq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hb
          exact Nat.le_trans hb (hcnt r hr32)
      · rw [hsp'', hsp', hsurp'']; simp only [hps_new, ↓reduceIte]
        omega

public theorem poolStatePred_malloc_mmap_pre {nb lu lt : Nat} {scFlag : Bool}
    {st : Pure.MallocngState} {pe se req : Nat}
    (hpre_req : IsSwissTableReq16 req ∧ lt < 2 ∧ lu + tableAllocCost16 req ≤ nb)
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se) :
    (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
      AsmCore.pageAlignUp (req + 20) ≤ pe ∧ 2 ≤ se := by
  obtain ⟨_, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, hma1, _, e, gidLo, bStart, bEnd, he3, _, _, _, _, htot, hwf, hcnt, hse, hbud⟩ := hP
  have hsl : Pure.slottedUserAllocCount st ≤ e + 1 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hsupply := metaSupply_nonempty_of_counts hinv hcw hma1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by omega) (by unfold Pure.totalUserAllocCount at htot; omega)
  have h500 : 500 ≤ 2 * mappedGroupCount st + se := by cases scFlag <;> simp at hse <;> omega
  have hsp := (smallSpent_le_poolReserve_add_surplus hinv hcw he3 hsl hwf hcnt).1
  have hcost : tableAllocCost16 req = AsmCore.pageAlignUp (req + 20) :=
    tableAllocCost16_of_ge_mmap hge
  exact ⟨hsupply, by omega, by omega⟩

public theorem poolStatePred_malloc_mmap_post {nb lu lt : Nat} {scFlag : Bool}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc} {pe se req physRem slotsRem : Nat}
    (hpre_req : IsSwissTableReq16 req ∧ lt < 2 ∧ lu + tableAllocCost16 req ≤ nb)
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hstep : Mmap63OpenStep true req pe se st st' newG physRem slotsRem) :
    PoolStatePred nb (lu + tableAllocCost16 req) (lt + 1) scFlag st' 0 physRem 0 slotsRem := by
  obtain ⟨_, hp_ge, hse2⟩ := poolStatePred_malloc_mmap_pre hpre_req hge hinv hP
  obtain ⟨_, hlt_lt2, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, _, _, e, gidLo, bStart, bEnd, he3, hsc_fn, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨hcw', hma1', hsl', hmm', hng', hsurp', hmc', hsp', hwf', hcnt'⟩ :=
    Mmap63OpenStep.common_and_surplus hge hcw hstep
  have htot' : Pure.totalUserAllocCount st' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hcost : tableAllocCost16 req = AsmCore.pageAlignUp (req + 20) :=
    tableAllocCost16_of_ge_mmap hge
  have hvma2 : vmaTokenSlotCost .gib64 (AsmCore.pageAlignUp (req + 20)) = 2 := by
    simp only [vmaTokenSlotCost]
  rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, rfl⟩ | ⟨hfalse, _⟩
  · refine ⟨rfl, rfl, hcw', hma1', by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
      hg1, hg2, by omega, by omega,
      hwf' gidLo bStart bEnd hwf, hcnt' 2 gidLo bStart bEnd hcnt,
      by rw [hmc', hvma2]; omega, ?_⟩
    rw [hsp', hsurp', hcost]; omega
  · simp at hfalse

public theorem poolStatePred_free_post {nb lu lt : Nat} {scFlag : Bool}
    {st st' : Pure.MallocngState} {pe se gPos idx allocId req off unmapPages slotRef : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hpre_req : IsSwissTableReq16 req ∧ 1 ≤ lt ∧ tableAllocCost16 req ≤ lu ∧ lu ≤ nb)
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt scFlag st 0 pe 0 se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages)
    (hsr : (if 0 < unmapPages then 2 else 0) ≤ slotRef) :
    PoolStatePred nb (lu - tableAllocCost16 req) (lt - 1) scFlag st'
      0 (pe + unmapPages * 4096) 0 (se + slotRef) := by
  obtain ⟨hswiss, hlt1, hcost_lu, hlu_nb⟩ := hpre_req
  obtain ⟨_, _, hcw, hma1, hlt2, e, gidLo, bStart, bEnd, he3, hsc_fn, hg1, hg2, hg3,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨hcw', hma_eq, hng_eq, hmc_eq, _, _, htot_dec, hwf', hcnt', _, hsp_ref⟩ :=
    FreeBlockOpenPost.common_and_surplus hinv hcw hgPos hidx hsl hpost
  have href_swiss := (hsp_ref gidLo bStart bEnd).2.2 hswiss
  refine ⟨rfl, rfl, hcw', by omega, by omega, e, gidLo, bStart, bEnd, he3, hsc_fn,
    hg1, hg2, hng_eq ▸ hg3, by omega,
    hwf' gidLo bStart bEnd hwf, hcnt' 2 gidLo bStart bEnd hcnt,
    by by_cases hu : 0 < unmapPages <;> simp [hu] at hmc_eq hsr ⊢ <;> omega, by omega⟩

/-! ### `BorrowPred` & Transitions -/

private theorem isPoolSmall_bEnd_congr_of_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart b1 b2 : Nat}
    (hb1 : st.nextGroupId ≤ b1) (hb2 : st.nextGroupId ≤ b2)
    {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    isPoolSmall gidLo bStart b1 g = isPoolSmall gidLo bStart b2 g := by
  rw [isPoolSmall_at_bEnd_ge_next hinv hb1 hg, isPoolSmall_at_bEnd_ge_next hinv hb2 hg]

private theorem smallSpent_bEnd_congr_of_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart b1 b2 : Nat}
    (hb1 : st.nextGroupId ≤ b1) (hb2 : st.nextGroupId ≤ b2) :
    smallSpent gidLo bStart b1 st = smallSpent gidLo bStart b2 st := by
  unfold smallSpent
  congr 2
  exact List.filter_congr fun g hg => isPoolSmall_bEnd_congr_of_ge_next hinv hb1 hb2 hg

private theorem poolCountsOk_bEnd_congr_of_ge_next {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {gidLo bStart b1 b2 : Nat}
    (hb1 : st.nextGroupId ≤ b1) (hb2 : st.nextGroupId ≤ b2)
    (hcnt : PoolCountsOk gidLo bStart b1 st) :
    PoolCountsOk gidLo bStart b2 st := by
  intro r hr32
  have heq : st.groups.filter (fun g => isPoolSmall gidLo bStart b2 g && (g.sc == r)) =
      st.groups.filter (fun g => isPoolSmall gidLo bStart b1 g && (g.sc == r)) :=
    List.filter_congr fun g hg => by
      rw [isPoolSmall_bEnd_congr_of_ge_next hinv hb2 hb1 hg]
  rw [heq]; exact hcnt r hr32

/-- Self-invariant pure state predicate for one-shot `Stdout` `LineWriter` borrow (`PoolModeHeap`
    under `ModeTag.borrow e0 gidLo bStart nb lu lt`), preserving the `TablePoolCore` reserve
    across standard `malloc` / `realloc` / `free` calls (`pa ≤ 180,224`, `sa ≤ 32`). -/
@[expose] public def BorrowPred (e0 gidLo bStart nb lu lt : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    CommonStructWf st ∧
    1 ≤ st.metaAreas.length ∧
    e0 ≤ 2 ∧ lt ≤ 2 ∧
    gidLo ≤ bStart ∧ bStart ≤ st.nextGroupId ∧
    500 ≤ se ∧
    (∀ g ∈ st.groups, isPoolSmall gidLo bStart st.nextGroupId g = true → PoolSmallGroupWf g) ∧
    PoolCountsOk gidLo bStart st.nextGroupId st ∧
    ∃ (mCalls eCur : Nat) (freedAny : Bool),
      12 * mCalls + sa ≤ 32 ∧
      (freedAny = false →
        pa + 131072 * mCalls ≤ 180224 ∧ Pure.totalUserAllocCount st ≤ e0 + mCalls + lt) ∧
      (freedAny = true →
        Pure.totalUserAllocCount st + 1 ≤ e0 + mCalls + lt) ∧
      e0 ≤ eCur ∧ eCur ≤ e0 + 1 ∧
      Pure.totalUserAllocCount st ≤ eCur + lt ∧
      (nb - lu) + poolReserve eCur + swissSurplus st ≤
        pe + smallSpent gidLo bStart st.nextGroupId st

public theorem borrowPred_shift {e0 gidLo bStart nb lu lt : Nat}
    {st : Pure.MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st phys1 physExtra slots1 slotsExtra) :
    BorrowPred e0 gidLo bStart nb lu lt st phys2 (phys1 - phys2 + physExtra) slots2 (slots1 - slots2 + slotsExtra) := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
  exact ⟨hcw, hma1, he0, hlt2, hg1, hg2, (by omega), hwf, hcnt,
    mCalls, eCur, freedAny, (by omega),
    fun hf => ⟨by have := (hfa_f hf).1; omega, (hfa_f hf).2⟩,
    hfa_t, he_lo, he_hi, htot, (by omega)⟩

public theorem borrowPred_shiftMono (e0 gidLo bStart nb lu lt : Nat) :
    (BorrowPred e0 gidLo bStart nb lu lt).ShiftMono :=
  HeapStatePred.ShiftMono.mk borrowPred_shift

private theorem borrow_counts_step {e0 lt pa sa costP costS tot mCalls eCur : Nat} {freedAny : Bool}
    (he0 : e0 ≤ 2) (hlt2 : lt ≤ 2)
    (hcP_lo : 131120 ≤ costP) (hcP_pa : costP ≤ pa)
    (hcS_lo : 12 ≤ costS) (hcS_sa : costS ≤ sa)
    (hm_sa : 12 * mCalls + sa ≤ 32)
    (hfa_f : freedAny = false → pa + 131072 * mCalls ≤ 180224 ∧ tot ≤ e0 + mCalls + lt)
    (hfa_t : freedAny = true → tot + 1 ≤ e0 + mCalls + lt)
    (he_lo : e0 ≤ eCur) :
    tot ≤ 4 ∧
    poolReserve (e0 + 1) ≤ poolReserve eCur + 16384 ∧
    12 * (mCalls + 1) + (sa - costS) ≤ 32 ∧
    (freedAny = false → (pa - costP) + 131072 * (mCalls + 1) ≤ 180224 ∧ tot + 1 ≤ e0 + (mCalls + 1) + lt) ∧
    (freedAny = true → (tot + 1) + 1 ≤ e0 + (mCalls + 1) + lt) ∧
    e0 ≤ e0 + 1 ∧ e0 + 1 ≤ e0 + 1 ∧ tot + 1 ≤ (e0 + 1) + lt := by
  have hres : poolReserve (e0 + 1) ≤ poolReserve eCur + 16384 := by
    have hval : ∀ x : Nat, poolReserve x = (if x == 0 then 344064 else 344064 + 12288 + 16384 * (x - 1)) :=
      fun _ => rfl
    rw [hval, hval]
    rcases (by omega : e0 = 0 ∨ e0 = 1 ∨ e0 = 2) with rfl | rfl | rfl
    · by_cases hc0 : eCur = 0 <;> simp [hc0] <;> omega
    · have hc0 : (eCur == 0) = false := beq_false_of_ne (by omega)
      simp [hc0]
    · have hc0 : (eCur == 0) = false := beq_false_of_ne (by omega)
      simp [hc0]; omega
  cases freedAny with
  | false =>
    obtain ⟨hpa_m, htot_m⟩ := hfa_f rfl
    have hm0 : mCalls = 0 := by omega
    subst hm0
    exact ⟨(by omega), hres, (by omega), fun _ => ⟨(by omega), (by omega)⟩, (fun h => nomatch h),
      (by omega), Nat.le_refl _, (by omega)⟩
  | true =>
    have htot_m := hfa_t rfl
    have hm1 : mCalls ≤ 1 := by omega
    exact ⟨(by omega), hres, (by omega), (fun h => nomatch h), fun _ => (by omega),
      (by omega), Nat.le_refl _, (by omega)⟩

private theorem borrowPred_malloc_slotted_core
    {e0 gidLo bStart nb lu lt pa pe sa se req costP costS physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hlt : req < Pure.MMAP_THRESHOLD)
    (hcP_lo : 131120 ≤ costP) (hcP_req : Pure.mallocPhysCost req ≤ costP) (hpcost : costP ≤ pa)
    (hcS_lo : 12 ≤ costS) (hcS_req : Pure.mallocSlotsCost req ≤ costS) (hscost : costS ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    BorrowPred e0 gidLo bStart nb lu lt st''
      (pa - costP) (physRem - (pa - costP))
      (sa - costS) (slotsRem - (sa - costS)) := by
  obtain ⟨hcw, _, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, _, _, hbud⟩ := hP
  obtain ⟨htot4, hres_step, hm_sa', hfa_f', hfa_t', he_lo', he_hi', htot_e'⟩ :=
    borrow_counts_step he0 hlt2 hcP_lo hpcost hcS_lo hscost hm_sa hfa_f hfa_t he_lo
  obtain ⟨hcw'', hma1'', hsl'', hmm'', hng_le, sc, gPos, st', hgPos, hsc48, hch, hg_sc, hextra,
    hsurp'', _, _, hsp'', _, hnd', hflen'', hprop''⟩ :=
    SlottedOpenStep.common_and_surplus hinv hcw hstep
  have htot'' : Pure.totalUserAllocCount st'' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have husage : ∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (st.usageByClass.getD c 0#64).toNat < 8 :=
    fun c hc hall0 => usage_lt_eight_of_masks_zero hinv hcw.1
      (by unfold Pure.totalUserAllocCount at htot4; omega) hc hall0
  have hstd_p : (pa + pe) - smallUsagePhysCap sc req ≤ physRem := hextra.2.2.2.2.2.2.2.2.1 husage
  have hstd_s : (sa + se) - Pure.allocSlotSlotsNeed sc ≤ slotsRem := hextra.2.2.2.2.2.2.2.1
  have hsneed_le := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hlt
  have hcap_le := smallUsagePhysCap_add_surplus_le_mallocPhysCost hlt hsc48 hch
  have hrmax : reqSwissSurplus (st'.groups[gPos]'hgPos) req ≤ maxReqSwissSurplus sc req := by
    simpa [hg_sc] using reqSwissSurplus_le_max (st'.groups[gPos]'hgPos) req
  have hg'_lt_ng'' : ∀ g' ∈ st'.groups, g'.groupId < st''.nextGroupId := by
    have hnil'' : st''.groups.filter (fun g => decide (st''.nextGroupId ≤ g.groupId)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun g'' hg'' => ?_
      have := (inv_groups_wf hstep.1 g'' hg'').1; simp; omega
    have hlen0 : (st'.groups.filter (fun g => decide (st''.nextGroupId ≤ g.groupId))).length = 0 := by
      rw [← hflen'' _ (fun _ _ hid _ _ _ _ => by simp [hid]), hnil'']; rfl
    have hnil' : st'.groups.filter (fun g => decide (st''.nextGroupId ≤ g.groupId)) = [] :=
      List.eq_nil_of_length_eq_zero hlen0
    intro g' hg'
    have hf := List.filter_eq_nil_iff.mp hnil' g' hg'
    simp at hf; exact hf
  have hrel := hextra.2.2.2.2.2.1
  have hmatch_ps : ∀ g' ∈ st'.groups, isPoolSmall gidLo bStart st''.nextGroupId g' = true →
      ∃ g0 ∈ st.groups, isPoolSmall gidLo bStart st''.nextGroupId g0 = true ∧
        g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
        g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g' hg' hps'
    have hlt_ng'' := hg'_lt_ng'' g' hg'
    have hlt_bs : g'.groupId < bStart := by
      unfold isPoolSmall isPoolGid at hps'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hps'
      omega
    rcases hrel.1 g' hg' with ⟨g0, hg0, hid, hsc, hli, hmp, hstr, _⟩ | ⟨hge_ng, _⟩
    · have hps0 : isPoolSmall gidLo bStart st''.nextGroupId g0 = true := by
        unfold isPoolSmall isPoolGid at hps' ⊢; rwa [← hid, ← hsc, ← hmp]
      exact ⟨g0, hg0, hps0, hid, hsc, hli, hmp, hstr⟩
    · omega
  have hsp_eq : smallSpent gidLo bStart st''.nextGroupId st'' =
      smallSpent gidLo bStart st.nextGroupId st := by
    rw [hsp'', smallSpent_bEnd_congr_of_ge_next (gidLo := gidLo) (bStart := bStart) hinv (Nat.le_refl _) hng_le]
    apply Nat.le_antisymm
    · refine nodup_filter_sum_le _ _ _ _ hnd' fun g' hg' hps' _ => ?_
      obtain ⟨g0, hg0, hps0, hid, _, _, hmp, _⟩ := hmatch_ps g' hg' hps'
      exact ⟨g0, hg0, hid, isPoolSmall_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _) hg0 ▸ hps0,
        by simp [Pure.GroupDesc.physBytes, hmp]⟩
    · refine nodup_filter_sum_le _ _ _ _ (inv_groupId_nodup hinv) fun g0 hg0 hps0 _ => ?_
      obtain ⟨g', hg', hid, hsc, _, hmp, _⟩ := hrel.2 g0 hg0
      have hps0' := isPoolSmall_bEnd_congr_of_ge_next hinv (Nat.le_refl _) hng_le hg0 ▸ hps0
      have hps' : isPoolSmall gidLo bStart st''.nextGroupId g' = true := by
        unfold isPoolSmall isPoolGid at hps0' ⊢; rwa [hid, hsc, hmp]
      exact ⟨g', hg', hid.symm, hps', by simp [Pure.GroupDesc.physBytes, hmp]⟩
  refine ⟨hcw'', hma1'', he0, hlt2, hg1, Nat.le_trans hg2 hng_le, by omega, ?_, ?_,
    mCalls + 1, e0 + 1, freedAny, hm_sa',
    fun hf => ⟨(hfa_f' hf).1, htot'' ▸ (hfa_f' hf).2⟩,
    fun ht => htot'' ▸ hfa_t' ht,
    he_lo', he_hi', htot'' ▸ htot_e', ?_⟩
  · refine hprop'' (fun g => isPoolSmall gidLo bStart st''.nextGroupId g = true → PoolSmallGroupWf g)
      (fun g1 g2 hid hsc hli hmp _ h1 hps2 => ?_) fun g' hg' hps' => ?_
    · have hps1 : isPoolSmall gidLo bStart st''.nextGroupId g1 = true := by
        unfold isPoolSmall isPoolGid at hps2 ⊢; rwa [hid, hsc, hmp]
      obtain ⟨a, b, c, d⟩ := h1 hps1
      unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [← hsc, ← hli, ← hmp]
      exact ⟨a, b, c, d⟩
    · obtain ⟨g0, hg0, hps0, _, hsc, hli, hmp, _⟩ := hmatch_ps g' hg' hps'
      obtain ⟨a, b, c, d⟩ := hwf g0 hg0
        (isPoolSmall_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _) hg0 ▸ hps0)
      unfold PoolSmallGroupWf Pure.GroupDesc.physBytes at *; rw [hsc, hli, hmp]
      exact ⟨a, b, c, d⟩
  · intro r hr32
    rw [hflen'' _ (fun _ _ hid hsc _ hmp _ => by unfold isPoolSmall isPoolGid; simp [hid, hsc, hmp])]
    refine Nat.le_trans
      (nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd' fun g' hg' hpg => ?_)
      (poolCountsOk_bEnd_congr_of_ge_next hinv (Nat.le_refl _) hng_le hcnt r hr32)
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    obtain ⟨g0, hg0, hps0, hid, hsc, _, _, _⟩ := hmatch_ps g' hg' hpg.1
    exact ⟨g0, hg0, hid, by simp [hps0, ← hsc, hpg.2]⟩
  · rw [hsp_eq, hsurp'']; omega

public theorem borrowPred_malloc_slotted {e0 gidLo bStart nb lu lt pa pe sa se req physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    BorrowPred e0 gidLo bStart nb lu lt st''
      (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) :=
  borrowPred_malloc_slotted_core hlt (mallocPhysCost_ge_131120 hreq1) (Nat.le_refl _) hpcost
    (mallocSlotsCost_ge_12 req) (Nat.le_refl _) hscost hinv hP hstep

public theorem borrowPred_malloc_zero {e0 gidLo bStart nb lu lt pa pe sa se physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hpcost : Pure.mallocPhysCost 1 ≤ pa) (hscost : Pure.mallocSlotsCost 1 ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hstep : SlottedOpenStep false 0 (pa + pe) (sa + se) st st'' physRem slotsRem) :
    BorrowPred e0 gidLo bStart nb lu lt st''
      (pa - Pure.mallocPhysCost 1) (physRem - (pa - Pure.mallocPhysCost 1))
      (sa - Pure.mallocSlotsCost 1) (slotsRem - (sa - Pure.mallocSlotsCost 1)) :=
  borrowPred_malloc_slotted_core (by decide) (by decide) (by decide) hpcost
    (by decide) (by decide) hscost hinv hP hstep

public theorem borrowPred_malloc_mmap {e0 gidLo bStart nb lu lt pa pe sa se req physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hstep : Mmap63OpenStep false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    BorrowPred e0 gidLo bStart nb lu lt st'
      (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  have hreq1 : 1 ≤ req := by unfold Pure.MMAP_THRESHOLD at hge; omega
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, _, _, hbud⟩ := hP
  obtain ⟨htot4, hres_step, hm_sa', hfa_f', hfa_t', he_lo', he_hi', htot_e'⟩ :=
    borrow_counts_step he0 hlt2 (mallocPhysCost_ge_131120 hreq1) hpcost
      (mallocSlotsCost_ge_12 req) hscost hm_sa hfa_f hfa_t he_lo
  obtain ⟨hcw', hma1', hsl', hmm', hng', hsurp', _, hsp', hwf', hcnt'⟩ :=
    Mmap63OpenStep.common_and_surplus hge hcw hstep
  have htot' : Pure.totalUserAllocCount st' = Pure.totalUserAllocCount st + 1 := by
    unfold Pure.totalUserAllocCount; omega
  have hng_le : st.nextGroupId ≤ st'.nextGroupId := by omega
  have hsupply := metaSupply_nonempty_of_counts hinv hcw hma1
    (by unfold Pure.totalUserAllocCount at htot4; omega)
    (by unfold Pure.totalUserAllocCount at htot4; omega)
  have hcost_p : Pure.mallocPhysCost req = AsmCore.pageAlignUp (req + 20) + 16384 := by
    unfold Pure.mallocPhysCost AsmCore.pageAlignUp AsmCore.PAGE_SIZE
    simp only [Nat.not_lt.mpr hge, ↓reduceIte, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]
  have hcost_s : Pure.mallocSlotsCost req = 12 := by
    unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
  have hvma2 : vmaTokenSlotCost .gib64 (AsmCore.pageAlignUp (req + 20)) = 2 := by
    simp only [vmaTokenSlotCost]
  rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, rfl, rfl⟩ | ⟨_, hfr0, hav0, _⟩
  · refine ⟨hcw', hma1', he0, hlt2, hg1, by omega, by rw [hvma2]; omega,
      hwf' gidLo bStart st'.nextGroupId fun g hg hps =>
        hwf g hg (isPoolSmall_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _) hg ▸ hps),
      hcnt' 2 gidLo bStart st'.nextGroupId
        (poolCountsOk_bEnd_congr_of_ge_next hinv (Nat.le_refl _) hng_le hcnt),
      mCalls + 1, e0 + 1, freedAny, hm_sa',
      fun hf => ⟨(hfa_f' hf).1, htot' ▸ (hfa_f' hf).2⟩,
      fun ht => htot' ▸ hfa_t' ht,
      he_lo', he_hi', htot' ▸ htot_e', ?_⟩
    rw [hsp', smallSpent_bEnd_congr_of_ge_next hinv hng_le (Nat.le_refl _), hsurp']
    omega
  · exfalso; rcases hsupply with hne | hpos
    · exact hne hfr0
    · omega

public theorem borrowPred_free {e0 gidLo bStart nb lu lt pa pe sa se gPos idx allocId req off unmapPages slotRef : Nat}
    {st st' : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    BorrowPred e0 gidLo bStart nb lu lt st'
      (pa + Pure.freePhysRefund req) (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + slotRef) := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
  obtain ⟨hcw', hma_eq, hng_eq, _, _, _, htot_dec, hwf', hcnt', _, hsp_ref⟩ :=
    FreeBlockOpenPost.common_and_surplus hinv hcw hgPos hidx hsl hpost
  have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
  have href_sp := (hsp_ref gidLo bStart st.nextGroupId).2.1
  have htot_m : Pure.totalUserAllocCount st ≤ e0 + mCalls + lt := by
    cases freedAny
    · exact (hfa_f rfl).2
    · have := hfa_t rfl; omega
  refine ⟨hcw', (by omega), he0, hlt2, hg1, hng_eq ▸ hg2, (by omega),
    hng_eq ▸ hwf' gidLo bStart st.nextGroupId hwf,
    hng_eq ▸ hcnt' 2 gidLo bStart st.nextGroupId hcnt,
    mCalls, eCur, true, hm_sa, (fun h => nomatch h), fun _ => (by omega),
    he_lo, he_hi, (by omega), ?_⟩
  rw [hng_eq]; omega

public theorem borrowPred_inplace {e0 gidLo bStart nb lu lt pa pe sa se allocId oldReq newReq gPos idx off : Nat}
    {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq) (hnew_thr : newReq ≤ 131051)
    (hphys : Pure.reallocPhysCost newReq ≤ pa) :
    BorrowPred e0 gidLo bStart nb lu lt (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se) := by
  by_cases hnew1 : 1 ≤ newReq
  · obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
      mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
    have hnew_lt : newReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
    obtain ⟨hcw', hma_eq, hng_eq, hsl_eq, hmm_eq, _, hsp_eq, hwf', hcnt', hsurp_le⟩ :=
      inPlaceResizeState_common_and_surplus hinv hcw hgPos hidx hsl hsc48 hle hnew1 hnew_lt
    have hold_lt := slot_req_lt_mmap_of_sc48 hinv hgPos hidx hsl hsc48
    have href0 : Pure.freePhysRefund oldReq = 0 := by simp [Pure.freePhysRefund, hold_lt]
    have hrc : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
    have htot_eq : Pure.totalUserAllocCount (Pure.inPlaceResizeState st gPos idx allocId newReq off) =
        Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
    refine ⟨hcw', by omega, he0, hlt2, hg1, hng_eq ▸ hg2, by omega,
      hng_eq ▸ hwf' gidLo bStart st.nextGroupId hwf,
      hng_eq ▸ hcnt' 2 gidLo bStart st.nextGroupId hcnt,
      mCalls, eCur, freedAny, by omega,
      fun hf => ⟨by have := (hfa_f hf).1; omega, htot_eq ▸ (hfa_f hf).2⟩,
      fun ht => htot_eq ▸ hfa_t ht, he_lo, he_hi, htot_eq ▸ htot, ?_⟩
    rw [hng_eq, hsp_eq, href0, Nat.add_zero, Nat.sub_sub_self hphys, hrc]; omega
  · have hz_new : newReq = 0 := by omega
    have hz_old : oldReq = 0 := by omega
    subst hz_new; subst hz_old
    rw [inPlaceResizeState_zero_eq hgPos hidx hsl]
    have hp0 : Pure.reallocPhysCost 0 ≤ pa := hphys
    have href0 : Pure.freePhysRefund 0 = 0 := rfl
    rw [href0, Nat.add_zero]
    exact borrowPred_shift (by omega) (by omega) hP

public theorem borrowPred_mremap {e0 gidLo bStart nb lu lt pa pe sa se allocId oldReq newReq gPos off newPages slotDiff : Nat}
    {newBase : BitVec 64} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : BorrowPred e0 gidLo bStart nb lu lt st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hnp_eq : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    BorrowPred e0 gidLo bStart nb lu lt
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      pe (sa - slotDiff) se := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    mCalls, eCur, freedAny, hm_sa, hfa_f, hfa_t, he_lo, he_hi, htot, hbud⟩ := hP
  have hmp_pos : 0 < newPages := by
    unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize Pure.MMAP_THRESHOLD at *
    omega
  obtain ⟨hcw', hma_eq, hng_eq, hsl_eq, hmm_eq, _, hsurp_eq, hsp_eq, hwf', hcnt'⟩ :=
    mremapResizeState_common_and_surplus (newBase := newBase) (off := off)
      hinv hcw hgPos hidx0 hsl0 hsc63 hmp_pos hthr
  have htot_eq : Pure.totalUserAllocCount
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off) =
      Pure.totalUserAllocCount st := by unfold Pure.totalUserAllocCount; omega
  refine ⟨hcw', by omega, he0, hlt2, hg1, hng_eq ▸ hg2, hse,
    hng_eq ▸ hwf' gidLo bStart st.nextGroupId hwf,
    hng_eq ▸ hcnt' 2 gidLo bStart st.nextGroupId hcnt,
    mCalls, eCur, freedAny, by omega,
    fun hf => ⟨by have := (hfa_f hf).1; omega, htot_eq ▸ (hfa_f hf).2⟩,
    fun ht => htot_eq ▸ hfa_t ht, he_lo, he_hi, htot_eq ▸ htot, ?_⟩
  rw [hng_eq, hsp_eq, hsurp_eq]; exact hbud

public theorem borrowPred_of_poolStatePred {nb lu lt pe se : Nat} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hP : PoolStatePred nb lu lt true st 0 pe 0 se) :
    ∃ (e0 gidLo : Nat),
      180224 ≤ pe ∧ 32 ≤ se ∧
      BorrowPred e0 gidLo st.nextGroupId nb lu lt st 180224 (pe - 180224) 32 (se - 32) := by
  obtain ⟨_, _, hcw, hma1, hlt2, e, gidLo, bStart, bEnd, _, hsc_fn, _, _, _,
    htot, hwf, hcnt, hse, hbud⟩ := hP
  obtain ⟨he2, hbs, hbe⟩ := hsc_fn rfl
  cases hbs; cases hbe
  have hsl : Pure.slottedUserAllocCount st ≤ e + 2 := by
    unfold Pure.totalUserAllocCount at htot; omega
  have hsp_le := smallSpent_le_poolReserve_of_le_add_two hinv hcw he2 hsl hwf hcnt
  have hmc93 := mappedGroupCount_le_93_of_counts hinv hcw.1
    (by unfold Pure.totalUserAllocCount at htot; omega)
    (by unfold Pure.totalUserAllocCount at htot; omega)
  have hps_eq : ∀ g ∈ st.groups,
      isPoolSmall gidLo st.nextGroupId st.nextGroupId g = isPoolSmall gidLo gidLo gidLo g := by
    intro g hg
    have hlt_ng := (inv_groups_wf hinv g hg).1
    unfold isPoolSmall isPoolGid
    by_cases hlo : gidLo ≤ g.groupId <;> simp [hlo, hlt_ng, show ¬ st.nextGroupId ≤ g.groupId by omega]
  have hsp_eq : smallSpent gidLo st.nextGroupId st.nextGroupId st = smallSpent gidLo gidLo gidLo st := by
    unfold smallSpent; congr 2; exact List.filter_congr fun g hg => hps_eq g hg
  simp only [↓reduceIte, Bool.toNat_true, Nat.mul_one] at hse hbud
  refine ⟨e, gidLo, (by omega), (by omega),
    hcw, hma1, he2, hlt2, (by omega), Nat.le_refl _, (by omega),
    fun g hg hps => hwf g hg (hps_eq g hg ▸ hps),
    fun r hr32 => ?_,
    0, e, false, (by decide), fun _ => ⟨(by decide), (by omega)⟩, (fun h => nomatch h),
    Nat.le_refl _, (by omega), htot, ?_⟩
  · have heq : st.groups.filter (fun g => isPoolSmall gidLo st.nextGroupId st.nextGroupId g && (g.sc == r)) =
        st.groups.filter (fun g => isPoolSmall gidLo gidLo gidLo g && (g.sc == r)) :=
      List.filter_congr fun g hg => by rw [hps_eq g hg]
    rw [heq]; exact hcnt r hr32
  · rw [hsp_eq]; omega

public theorem poolStatePred_of_borrowPred {e0 gidLo bStart nb lu lt pe se : Nat}
    {st : Pure.MallocngState}
    (hB : BorrowPred e0 gidLo bStart nb lu lt st 0 pe 0 se) :
    PoolStatePred nb lu lt false st 0 pe 0 se := by
  obtain ⟨hcw, hma1, he0, hlt2, hg1, hg2, hse, hwf, hcnt,
    _, eCur, _, _, _, _, _, he_hi, htot, hbud⟩ := hB
  exact ⟨rfl, rfl, hcw, hma1, hlt2, eCur, gidLo, bStart, st.nextGroupId,
    (by omega), (fun h => nomatch h), hg1, hg2, Nat.le_refl _,
    htot, hwf, hcnt, (by dsimp; omega), (by dsimp; omega)⟩

/-! ## 3. Spatial Mode-Indexed Heap (`PoolModeHeap`) & `mkPoolMallocngX86Iface` -/

/-- State predicate selected by `ModeTag`: `.plain` imposes `True`, while `.borrow` maintains
    `BorrowPred` so a borrowed `Stdout` `LineWriter` can run arbitrary `malloc`/`realloc`/`free`
    calls without corrupting the `SwissTable` pool reserve. -/
@[expose] public def ModeTag.pred : ModeTag → HeapStatePred
  | .plain => fun _ _ _ _ _ => True
  | .borrow e0 gidLo bStart nb lu lt => BorrowPred e0 gidLo bStart nb lu lt

public theorem ModeTag.pred_shiftMono (tag : ModeTag) : tag.pred.ShiftMono := by
  cases tag with
  | plain => exact HeapStatePred.shiftMono_true
  | borrow e0 gidLo bStart nb lu lt => exact borrowPred_shiftMono e0 gidLo bStart nb lu lt

public theorem ModeTag.pred_malloc_slotted (tag : ModeTag)
    {pa pe sa se req physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hstep : SlottedOpenStep false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    tag.pred st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_malloc_slotted hreq1 hlt hpcost hscost hinv hP hstep

public theorem ModeTag.pred_malloc_zero (tag : ModeTag)
    {pa pe sa se physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hpcost : Pure.mallocPhysCost 1 ≤ pa) (hscost : Pure.mallocSlotsCost 1 ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hstep : SlottedOpenStep false 0 (pa + pe) (sa + se) st st'' physRem slotsRem) :
    tag.pred st'' (pa - Pure.mallocPhysCost 1) (physRem - (pa - Pure.mallocPhysCost 1))
      (sa - Pure.mallocSlotsCost 1) (slotsRem - (sa - Pure.mallocSlotsCost 1)) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_malloc_zero hpcost hscost hinv hP hstep

public theorem ModeTag.pred_malloc_mmap (tag : ModeTag)
    {pa pe sa se req physRem slotsRem : Nat} {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hpcost : Pure.mallocPhysCost req ≤ pa) (hscost : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hstep : Mmap63OpenStep false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    tag.pred st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_malloc_mmap hge hpcost hscost hinv hP hstep

public theorem ModeTag.pred_free (tag : ModeTag)
    {pa pe sa se gPos idx allocId req off unmapPages slotRef : Nat} {st st' : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    tag.pred st' (pa + Pure.freePhysRefund req) (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + slotRef) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_free hgPos hidx hinv hP hsl hpost

public theorem ModeTag.pred_inplace (tag : ModeTag)
    {pa pe sa se allocId oldReq newReq gPos idx off : Nat} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq) (hnew_thr : newReq ≤ 131051)
    (hphys : Pure.reallocPhysCost newReq ≤ pa) :
    tag.pred (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se) := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_inplace hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys

public theorem ModeTag.pred_mremap (tag : ModeTag)
    {pa pe sa se allocId oldReq newReq gPos off newPages slotDiff : Nat}
    {newBase : BitVec 64} {st : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : tag.pred st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hnp_eq : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    tag.pred (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      pe (sa - slotDiff) se := by
  cases tag with
  | plain => trivial
  | borrow e0 gidLo bStart nb lu lt =>
    exact borrowPred_mremap hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr

/-- `ErrnoOwn`-free mode-indexed x86-64 `mallocng` heap ownership parameterized by authoritative
    mode token `γm` and allocation-table ghost name `γh`. -/
@[expose] public def PoolModeHeapCore (γm γh : X86.GName) (pl : LinkPlacement)
    (pa sa : Nat) : X86.SepProp :=
  ∃ₛ tag : ModeTag,
    modeTokAuth γm tag.encode ∗
    MallocngX86HeapCoreP tag.pred pl γh pa sa

/-- Full mode-indexed x86-64 `mallocng` heap ownership (`ErrnoOwn tp ∗ PoolModeHeapCore`). -/
@[expose] public def PoolModeHeap (γm γh : X86.GName) (pl : LinkPlacement) (tp : BitVec 64)
    (pa sa : Nat) : X86.SepProp :=
  ErrnoOwn tp ∗ PoolModeHeapCore γm γh pl pa sa

public theorem PoolModeHeap_eq_errno_sep (γm γh : X86.GName) (pl : LinkPlacement)
    (tp : BitVec 64) (pa sa : Nat) :
    PoolModeHeap γm γh pl tp pa sa = (ErrnoOwn tp ∗ PoolModeHeapCore γm γh pl pa sa) := rfl

public theorem PoolModeHeap_eq_exists (γm γh : X86.GName) (pl : LinkPlacement)
    (tp : BitVec 64) (pa sa : Nat) :
    PoolModeHeap γm γh pl tp pa sa =
      ∃ₛ tag : ModeTag,
        modeTokAuth γm tag.encode ∗
        MallocngX86HeapP tag.pred pl tp γh pa sa := by
  unfold PoolModeHeap PoolModeHeapCore
  rw [X86.sepExists_sepConj_right]
  congr 1; funext tag
  have heq : MallocngX86HeapP tag.pred pl tp γh pa sa =
      (ErrnoOwn tp ∗ MallocngX86HeapCoreP tag.pred pl γh pa sa) :=
    MallocngX86HeapPAt_eq_errno_sep X86.ghostNatMapOps .gib64 tag.pred pl tp γh pa sa
  rw [heq]
  apply X86.Entails.antisymm <;> sep_perm

public theorem PoolModeHeapCore_mono {γm γh : X86.GName} {pl : LinkPlacement}
    {pa1 pa2 sa1 sa2 : Nat} (hp : pa2 ≤ pa1) (hs : sa2 ≤ sa1) :
    PoolModeHeapCore γm γh pl pa1 sa1 ⊢ PoolModeHeapCore γm γh pl pa2 sa2 := by
  unfold PoolModeHeapCore
  refine X86.sepExists_mono fun tag => ?_
  exact X86.sepConj_mono_right _
    (MallocngX86HeapCorePAt_mono (ghost := X86.ghostNatMapOps) (vg := .gib64)
      (ModeTag.pred_shiftMono tag) hp hs)

public theorem PoolModeHeap_mono {γm γh : X86.GName} {pl : LinkPlacement} {tp : BitVec 64}
    {pa1 pa2 sa1 sa2 : Nat} (hp : pa2 ≤ pa1) (hs : sa2 ≤ sa1) :
    PoolModeHeap γm γh pl tp pa1 sa1 ⊢ PoolModeHeap γm γh pl tp pa2 sa2 :=
  X86.sepConj_mono_right (ErrnoOwn tp) (PoolModeHeapCore_mono hp hs)

private theorem pool_mallocngX86Block_align (γh : X86.GName) (ptr : BitVec 64) (req : Nat) :
    MallocngX86Block X86.ghostNatMapOps γh ptr req ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  unfold MallocngX86Block
  refine X86.sepExists_elim fun _ => X86.sepExists_elim fun _ => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hnz, hal, hva, _, _, _⟩ => ?_
  exact X86.pure_intro ⟨hnz, hal, hva⟩

/-- Construct a mode-indexed core `MallocngX86Iface` backed by mode token `γm`, allocation table
    `γh`, and `MallocngX86CoreTurnkeyDeps .gib64` leaf contracts (`td`). -/
public def mkPoolMallocngX86Iface {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) : MallocngX86Iface (pureMemCfg onExit oom onFault) pl :=
  let cfg := pureMemCfg onExit oom onFault
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  let sn := max 912 (td.unlockStack + 832)
  haveI : X86.SepPersistent td.Ctx := td.ctx_pers
  have h_libc_malloc_tag : ∀ (tag : ModeTag) (pa sa : Nat),
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") ctx
        (mallocFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa (max 752 (td.unlockStack + 64))
          Pure.MAX_MALLOC_REQ) :=
    fun tag pa sa =>
      libc_malloc_impl_pq_fnSpecAt (P := tag.pred) (Q := tag.pred)
        (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte)
        hPl hLh hRandUnique td γh pa sa
        (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_slotted tag h1 hlt hpc hsc hinv hP hstep)
        (fun _ _ _ _ _ _ _ _ hge _ hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_mmap tag hge hpc hsc hinv hP hstep)
  have h_malloc_tag : ∀ (tag : ModeTag) (pa sa : Nat),
      FnSpecAt cfg (pl.symAddr "malloc") ctx
        (mallocFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa (max 752 (td.unlockStack + 64))
          Pure.MAX_MALLOC_REQ) :=
    fun tag pa sa =>
      malloc_pq_fnSpecAt (P := tag.pred) (Q := tag.pred)
        (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte)
        hPl hLh hRandUnique td γh pa sa
        (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_slotted tag h1 hlt hpc hsc hinv hP hstep)
        (fun _ _ _ _ _ _ _ _ hge _ hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_mmap tag hge hpc hsc hinv hP hstep)
  have h_libc_malloc_zero_tag : ∀ (tag : ModeTag) (pa sa : Nat),
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") ctx
        (mallocZeroFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa (max 752 (td.unlockStack + 64))) :=
    fun tag pa sa =>
      libc_malloc_impl_zero_pq_fnSpecAt (P := tag.pred)
        (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte)
        hPl hLh hRandUnique td γh pa sa
        (fun _ _ _ _ _ _ hpc hsc hinv _ hP hstep =>
          ModeTag.pred_malloc_zero tag hpc hsc hinv hP hstep)
  have h_malloc_zero_tag : ∀ (tag : ModeTag) (pa sa : Nat),
      FnSpecAt cfg (pl.symAddr "malloc") ctx
        (mallocZeroFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa (max 752 (td.unlockStack + 64))) :=
    fun tag pa sa => by
      rw [hPl.sym_malloc]
      exact malloc_of_libc_malloc_impl_fnSpecAt rfl hLh.ndef_implWeak
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
        (h_libc_malloc_zero_tag tag pa sa)
  have h_libc_free_tag : ∀ (tag : ModeTag) (ptr : BitVec 64) (req pa sa : Nat),
      FnSpecAt cfg (pl.symAddr "__libc_free") ctx
        (freeFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) ptr req pa sa (max 784 td.unlockStack + 48)) :=
    fun tag ptr req pa sa =>
      libc_free_block_pq_fnSpecAt (P := tag.pred) (Q := tag.pred)
        (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte)
        hPl hLh td γh ptr req pa sa
        (fun _ _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost _ =>
          ModeTag.pred_free tag hgPos hidx hinv hP hsl hpost)
  have h_free_tag : ∀ (tag : ModeTag) (ptr : BitVec 64) (req pa sa : Nat),
      FnSpecAt cfg (pl.symAddr "free") ctx
        (freeFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) ptr req pa sa (max 784 td.unlockStack + 48)) :=
    fun tag ptr req pa sa => by
      rw [hPl.sym_free]
      exact free_of_libc_free_fnSpecAt rfl
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
        (h_libc_free_tag tag ptr req pa sa)
  { Ctx := ctx
    ctx_pers := inferInstance
    Heap := PoolModeHeap γm γh pl tp
    Block := MallocngX86Block X86.ghostNatMapOps γh
    stackNeed := sn
    maxReq := Pure.MAX_MALLOC_REQ
    heap_mono := fun hp hs => PoolModeHeap_mono hp hs
    block_align := pool_mallocngX86Block_align γh
    malloc_ok := fun pa sa =>
      fnSpecAt_lift_exists
        (fun tag : ModeTag => mallocFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa (max 752 (td.unlockStack + 64))
          Pure.MAX_MALLOC_REQ)
        (fun tag => modeTokAuth γm tag.encode)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => by dsimp only [mallocFnSpec, sn]; omega)
        (fun args => by
          dsimp only [mallocFnSpec]
          split
          · rw [PoolModeHeap_eq_exists, X86.sepExists_sepConj_right]
            exact X86.sepExists_mono fun _ => by sep_perm
          · exact X86.pure_elim False.elim)
        (fun tag args rets => by
          dsimp only [mallocFnSpec]
          split
          · rw [PoolModeHeap_eq_exists]
            refine X86.Entails.trans ?_
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepExists_intro _ tag))))
            sep_perm
          · exact X86.pure_sepConj_elim_left False.elim)
        (fun tag => h_malloc_tag tag pa sa)
    malloc_zero_ok := fun pa sa =>
      fnSpecAt_lift_exists
        (fun tag : ModeTag => mallocZeroFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa (max 752 (td.unlockStack + 64)))
        (fun tag => modeTokAuth γm tag.encode)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => by dsimp only [mallocZeroFnSpec, sn]; omega)
        (fun args => by
          dsimp only [mallocZeroFnSpec]
          split
          · rw [PoolModeHeap_eq_exists, X86.sepExists_sepConj_right]
            exact X86.sepExists_mono fun _ => by sep_perm
          · exact X86.pure_elim False.elim)
        (fun tag _ rets => by
          dsimp only [mallocZeroFnSpec]
          split
          · rw [PoolModeHeap_eq_exists]
            refine X86.Entails.trans ?_
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepExists_intro _ tag)))
            sep_perm
          · exact X86.pure_sepConj_elim_left False.elim)
        (fun tag => h_malloc_zero_tag tag pa sa)
    free_null_ok := by
      rw [hPl.sym_free]
      exact FnSpecAt.mono_ctx
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
        (free_null_fnSpecAt rfl hPl.sym_libc_free sn)
    free_ok := fun ptr req pa sa =>
      fnSpecAt_lift_exists
        (fun tag : ModeTag => freeFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) ptr req pa sa (max 784 td.unlockStack + 48))
        (fun tag => modeTokAuth γm tag.encode)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => by dsimp only [freeFnSpec, sn]; omega)
        (fun args => by
          dsimp only [freeFnSpec]
          split
          · rw [PoolModeHeap_eq_exists]
            simp only [X86.sepExists_sepConj_right]
            exact X86.sepExists_mono fun _ => by sep_perm
          · exact X86.pure_elim False.elim)
        (fun tag _ _ => by
          dsimp only [freeFnSpec]
          rw [PoolModeHeap_eq_exists]
          exact X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ tag))
        (fun tag => h_free_tag tag ptr req pa sa)
    realloc_null_ok := fun pa sa =>
      fnSpecAt_lift_exists
        (fun tag : ModeTag => reallocNullFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) pa sa
          (max 752 (td.unlockStack + 64) + 80) Pure.MAX_MALLOC_REQ)
        (fun tag => modeTokAuth γm tag.encode)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => by dsimp only [reallocNullFnSpec, sn]; omega)
        (fun args => by
          dsimp only [reallocNullFnSpec]
          split
          · rw [PoolModeHeap_eq_exists, X86.sepExists_sepConj_right]
            exact X86.sepExists_mono fun _ => by sep_perm
          · exact X86.pure_elim False.elim)
        (fun tag args rets => by
          dsimp only [reallocNullFnSpec]
          split
          · rw [PoolModeHeap_eq_exists]
            refine X86.Entails.trans ?_
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepExists_intro _ tag))))
            sep_perm
          · exact X86.pure_sepConj_elim_left False.elim)
        (fun tag => by
          rw [hPl.sym_realloc]
          exact realloc_of_libc_realloc_fnSpecAt rfl
            (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
            (libc_realloc_null_pq_fnSpecAt hPl hLh td γh pa sa (max 752 (td.unlockStack + 64))
              (h_libc_malloc_tag tag pa sa)))
    realloc_grow_ok := fun ptr bs oldReq pa sa =>
      fnSpecAt_lift_exists
        (fun tag : ModeTag => reallocGrowFnSpec (MallocngX86HeapP tag.pred pl tp γh)
          (MallocngX86Block X86.ghostNatMapOps γh) ptr bs oldReq pa sa sn Pure.MAX_MALLOC_REQ)
        (fun tag => modeTokAuth γm tag.encode)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => Nat.le_refl _)
        (fun args => by
          dsimp only [reallocGrowFnSpec]
          split
          · rw [PoolModeHeap_eq_exists]
            simp only [X86.sepExists_sepConj_right]
            exact X86.sepExists_mono fun _ => by sep_perm
          · exact X86.pure_elim False.elim)
        (fun tag args rets => by
          dsimp only [reallocGrowFnSpec]
          split
          · rw [PoolModeHeap_eq_exists]
            refine X86.Entails.trans ?_
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.sepExists_intro _ tag)))))
            sep_perm
          · exact X86.pure_sepConj_elim_left False.elim)
        (fun tag =>
          realloc_grow_pqr_pool_fnSpecAt (P := tag.pred) (Q := tag.pred) (R := tag.pred)
            (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
            (rand16 := rand16) (secureByte := secureByte)
            hPl hLh td γh (ModeTag.pred_shiftMono tag) ptr bs oldReq pa sa
            (h_libc_malloc_tag tag pa sa)
            (fun pa' sa' => h_libc_free_tag tag ptr oldReq pa' sa')
            (fun _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hsc48 hle _ hnew_thr hphys _ =>
              ModeTag.pred_inplace tag hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys)
            (fun _ _ _ _ _ _ _ hgPos hidx0 _ _ hinv _ hP hsl0 hsc63 _ hnp_eq _ hthr _ _ _ _ _ _ =>
              ModeTag.pred_mremap tag hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr)) }

@[simp] public theorem mkPoolMallocngX86Iface_Ctx {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) :
    (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Ctx =
      MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx := by
  rfl

@[simp] public theorem mkPoolMallocngX86Iface_Heap {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) :
    (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Heap =
      PoolModeHeap γm γh pl tp := by
  rfl

@[simp] public theorem mkPoolMallocngX86Iface_Block {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) :
    (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Block =
      MallocngX86Block X86.ghostNatMapOps γh := by
  rfl

@[simp] public theorem mkPoolMallocngX86Iface_stackNeed {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) :
    (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).stackNeed =
      max 912 (td.unlockStack + 832) := by
  rfl

@[simp] public theorem mkPoolMallocngX86Iface_maxReq {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) :
    (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).maxReq =
      Pure.MAX_MALLOC_REQ := by
  rfl

/-! ## 4. Staged Startup (`PoolInitHeap`), Table Pool (`TablePool`), & `Stdout` Borrow -/

/-- `ErrnoOwn`-free staged startup heap (`k = 0, 1, 2, 3`). -/
@[expose] public def PoolInitHeapCore (γm γh : X86.GName) (pl : LinkPlacement)
    (k pa sa : Nat) : X86.SepProp :=
  modeTokFull γm ModeTag.plain.encode ∗
  MallocngX86HeapCoreP (InitHeapPred k) pl γh pa sa

/-- Full staged startup heap (`ErrnoOwn tp ∗ PoolInitHeapCore`). -/
@[expose] public def PoolInitHeap (γm γh : X86.GName) (pl : LinkPlacement) (tp : BitVec 64)
    (k pa sa : Nat) : X86.SepProp :=
  ErrnoOwn tp ∗ PoolInitHeapCore γm γh pl k pa sa

public theorem PoolInitHeap_eq_errno_sep (γm γh : X86.GName) (pl : LinkPlacement)
    (tp : BitVec 64) (k pa sa : Nat) :
    PoolInitHeap γm γh pl tp k pa sa = (ErrnoOwn tp ∗ PoolInitHeapCore γm γh pl k pa sa) := rfl

public theorem PoolInitHeap_eq_token_sep (γm γh : X86.GName) (pl : LinkPlacement)
    (tp : BitVec 64) (k pa sa : Nat) :
    PoolInitHeap γm γh pl tp k pa sa =
      (MallocngX86HeapP (InitHeapPred k) pl tp γh pa sa ∗
        modeTokFull γm ModeTag.plain.encode) := by
  unfold PoolInitHeap PoolInitHeapCore
  have heq : MallocngX86HeapP (InitHeapPred k) pl tp γh pa sa =
      (ErrnoOwn tp ∗ MallocngX86HeapCoreP (InitHeapPred k) pl γh pa sa) :=
    MallocngX86HeapPAt_eq_errno_sep X86.ghostNatMapOps .gib64 (InitHeapPred k) pl tp γh pa sa
  rw [heq]
  apply X86.Entails.antisymm <;> sep_perm

public theorem PoolInitHeapCore_mono {γm γh : X86.GName} {pl : LinkPlacement}
    {k pa pa' sa sa' : Nat} (hp : pa' ≤ pa) (hs : sa' ≤ sa) :
    PoolInitHeapCore γm γh pl k pa sa ⊢ PoolInitHeapCore γm γh pl k pa' sa' :=
  X86.sepConj_mono_right _
    (MallocngX86HeapCorePAt_mono (ghost := X86.ghostNatMapOps) (vg := .gib64)
      (initHeapPred_shiftMono k) hp hs)

public theorem PoolInitHeapCore_step12 (γm γh : X86.GName) (pl : LinkPlacement) (pa sa : Nat) :
    PoolInitHeapCore γm γh pl 1 pa sa ⊢ PoolInitHeapCore γm γh pl 2 pa sa :=
  X86.sepConj_mono_right _
    (MallocngX86HeapCorePAt_imp (ghost := X86.ghostNatMapOps) (vg := .gib64)
      fun _ _ _ _ ⟨hcw, htot, hma, hsurp⟩ =>
        ⟨hcw, by omega, fun _ => hma (Nat.le_refl 1), hsurp⟩)

public theorem PoolInitHeapCore_to_modeHeapCore (γm γh : X86.GName) (pl : LinkPlacement)
    (k pa sa : Nat) :
    PoolInitHeapCore γm γh pl k pa sa ⊢ PoolModeHeapCore γm γh pl pa sa := by
  unfold PoolInitHeapCore PoolModeHeapCore
  refine X86.Entails.trans ?_ (X86.sepExists_intro
    (fun tag : ModeTag => modeTokAuth γm tag.encode ∗
      MallocngX86HeapCoreP tag.pred pl γh pa sa) ModeTag.plain)
  rw [modeTokFull_eq]
  exact X86.sepConj_mono (X86.sepConj_elim_left _ _)
    (MallocngX86HeapCorePAt_imp (ghost := X86.ghostNatMapOps) (vg := .gib64)
      fun _ _ _ _ _ => trivial)

/-- Initialize `PoolInitHeapCore γm γh pl 0 physInit slotsInit` from zeroed ELF `.bss` globals
    (`__malloc_context`, `__malloc_lock`), `brkOwn brk0 brk0`, `physMemOwn`, and `vaSlotsAt .gib64`. -/
public theorem mkPoolMallocngX86Iface_init_heapCore0 (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : Pure.PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat)
    (hphys : physInit ≤ X86_MAX_HEAP_PHYS_INIT) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
     X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
     X86.brkOwn brk0 brk0 ∗
     X86.physMemOwn physInit ∗
     X86.vaSlotsAt .gib64 slotsInit) ⊢
      |==> ∃ₛ γm : X86.GName, ∃ₛ γh : X86.GName,
        PoolInitHeapCore γm γh pl 0 physInit slotsInit := by
  let R :=
    X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
    X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
    X86.brkOwn brk0 brk0 ∗
    X86.physMemOwn physInit ∗
    X86.vaSlotsAt .gib64 slotsInit
  have hpair : R ⊢ |==>
      ((∃ₛ γm : X86.GName, modeTokFull γm ModeTag.plain.encode) ∗
       (∃ₛ γh : X86.GName, MallocngX86HeapCoreP (InitHeapPred 0) pl γh physInit slotsInit)) := by
    refine X86.Entails.trans (by rw [← X86.emp_sepConj R]; exact X86.Entails.rfl) ?_
    exact X86.Entails.trans
      (X86.sepConj_mono (modeTok_alloc ModeTag.plain.encode)
        (MallocngX86HeapCorePAt_init X86.ghostNatMapOps .gib64 pl brk0 physInit slotsInit
          hmin hlim (by simpa [maxHeapPhysInit_eq] using hphys)
          (initHeapPred_zero_empty brk0 physInit slotsInit)))
      (X86.bupd_sepConj _ _)
  refine X86.Entails.trans hpair (X86.bupd_mono ?_)
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun γm => ?_
  rw [X86.sepExists_sepConj_right]
  exact X86.Entails.rfl

/-- Allocator-level `malloc(req)` startup-step `FnSpec` (`initHeap k → initHeap (k + 1)`). -/
@[expose] public def mallocInitStepFnSpec (initHeap : Nat → Nat → Nat → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp)
    (k physAvail slotsAvail : Nat) (stackNeed : Nat := 752) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜1 ≤ req ∧
            req ≤ Pure.MAX_MALLOC_REQ ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          initHeap k physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧
            ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr req ∗
          block ptr req ∗
          initHeap (k + 1) (physAvail - Pure.mallocPhysCost req)
            (slotsAvail - Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }

public theorem malloc_init_step_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) (k pa sa : Nat) (hk : k < 2) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "malloc")
      (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Ctx
      (mallocInitStepFnSpec (PoolInitHeap γm γh pl tp) (MallocngX86Block X86.ghostNatMapOps γh)
        k pa sa (max 752 (td.unlockStack + 64))) := by
  have hk5 : k ≤ 5 := by omega
  have hStep := malloc_pq_fnSpecAt (P := InitHeapPred k) (Q := InitHeapPred (k + 1))
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γh pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc _ hinv _ hP hstep =>
      initHeapPred_step_slotted hk5 h1 hlt hpc hinv hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpc _ hinv _ hP hstep =>
      initHeapPred_step_mmap hk5 hge hpc hinv hP hstep)
  rw [mkPoolMallocngX86Iface_Ctx]
  refine FnSpec.weaken (stackNeed' := max 752 (td.unlockStack + 64))
    (Nat.le_refl _) (fun args => ?_) (fun args rets => ?_)
    (FnSpec.frame (modeTokFull γm ModeTag.plain.encode) hStep)
  · dsimp only [FnSpec.withFrame, mallocInitStepFnSpec, Realloc.mallocStepFnSpec, mallocFnSpec]
    split
    · dsimp only; rw [PoolInitHeap_eq_token_sep]; sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [FnSpec.withFrame, mallocInitStepFnSpec, Realloc.mallocStepFnSpec, mallocFnSpec]
    split
    · dsimp only; rw [PoolInitHeap_eq_token_sep]; sep_perm
    · exact X86.pure_sepConj_elim_left False.elim

public theorem realloc_init2_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "realloc")
      (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Ctx
      (reallocGrowFnSpec (PoolInitHeap γm γh pl tp 2) (MallocngX86Block X86.ghostNatMapOps γh)
        ptr bs oldReq pa sa (max 912 (td.unlockStack + 832)) Pure.MAX_MALLOC_REQ) := by
  have hStep := realloc_grow_pqr_pool_fnSpecAt
    (P := InitHeapPred 2) (Q := InitHeapPred 3) (R := InitHeapPred 2)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    hPl hLh td γh (initHeapPred_shiftMono 2) ptr bs oldReq pa sa
    (libc_malloc_impl_pq_fnSpecAt (P := InitHeapPred 2) (Q := InitHeapPred 3)
      (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γh pa sa
      (fun _ _ _ _ _ _ _ h1 hlt hpc _ hinv _ hP hstep =>
        initHeapPred_step_slotted (by decide) h1 hlt hpc hinv hP hstep)
      (fun _ _ _ _ _ _ _ _ hge _ hpc _ hinv _ hP hstep =>
        initHeapPred_step_mmap (by decide) hge hpc hinv hP hstep))
    (fun pa' sa' => libc_free_block_pq_fnSpecAt (P := InitHeapPred 3) (Q := InitHeapPred 2)
      (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
      (rand16 := rand16) (secureByte := secureByte)
      hPl hLh td γh ptr oldReq pa' sa'
      (fun _ _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost _ =>
        initHeapPred_free_3_to_2 hgPos hidx hinv hP hsl hpost))
    (fun _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hsc48 hle _ hnew_thr hphys _ =>
      initHeapPred_inplace hgPos hidx hinv hP hsl hsc48 hle hnew_thr hphys)
    (fun _ _ _ _ _ _ _ hgPos hidx0 _ _ hinv _ hP hsl0 hsc63 _ hnp_eq _ hthr _ _ _ _ _ _ =>
      initHeapPred_mremap hgPos hidx0 hinv hP hsl0 hsc63 hnp_eq hthr)
  rw [mkPoolMallocngX86Iface_Ctx]
  refine fnSpecAt_frame_conseq
    (spec := Realloc.reallocGrowStepFnSpecAt .gib64
      (MallocngX86HeapP (InitHeapPred 2) pl tp γh)
      (MallocngX86HeapP (InitHeapPred 2) pl tp γh)
      (MallocngX86Block X86.ghostNatMapOps γh)
      ptr bs oldReq pa sa (max 912 (td.unlockStack + 832)))
    (modeTokFull γm ModeTag.plain.encode)
    rfl rfl rfl (Nat.le_refl _) (fun args => ?_) (fun args rets => ?_) hStep
  · dsimp only [Realloc.reallocGrowStepFnSpecAt, Realloc.reallocGrowStepFnSpec, reallocGrowFnSpec, maxMallocReqAt]
    split
    · rw [PoolInitHeap_eq_token_sep]; sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [Realloc.reallocGrowStepFnSpecAt, Realloc.reallocGrowStepFnSpec, reallocGrowFnSpec, maxMallocReqAt]
    split
    · rw [PoolInitHeap_eq_token_sep]; sep_perm
    · exact X86.pure_sepConj_elim_left False.elim

/-- `ErrnoOwn`-free SSE2 `SwissTable` allocator pool ownership (`TablePoolCore`). -/
@[expose] public def TablePoolCore (γm γh : X86.GName) (pl : LinkPlacement)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : X86.SepProp :=
  modeTokFull γm ModeTag.plain.encode ∗
  MallocngX86HeapCoreP (PoolStatePred netBudget liveUsed liveTables sc) pl γh 0 0

/-- Full SSE2 `SwissTable` allocator pool ownership (`ErrnoOwn tp ∗ TablePoolCore`),
    indexed by `(netBudget, liveUsed, liveTables, sc)` for direct composition with
    multi-resize table proofs. -/
@[expose] public def TablePool (γm γh : X86.GName) (pl : LinkPlacement) (tp : BitVec 64)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) : X86.SepProp :=
  ErrnoOwn tp ∗ TablePoolCore γm γh pl netBudget liveUsed liveTables sc

/-- One-shot `Stdout` `LineWriter` borrow token paired with `PoolModeHeapCore`. -/
@[expose] public def TableStdoutBorrow (γm : X86.GName) (nb lu lt pa sa : Nat) : X86.SepProp :=
  ⌜pa = 180224 ∧ sa = 32⌝ ∗
  ∃ₛ (e0 gidLo bStart : Nat),
    modeTokFrag γm (ModeTag.borrow e0 gidLo bStart nb lu lt).encode

public theorem TablePool_eq_errno_sep (γm γh : X86.GName) (pl : LinkPlacement) (tp : BitVec 64)
    (nb lu lt : Nat) (sc : Bool) :
    TablePool γm γh pl tp nb lu lt sc =
      (ErrnoOwn tp ∗ TablePoolCore γm γh pl nb lu lt sc) := rfl

public theorem TablePool_eq_token_sep (γm γh : X86.GName) (pl : LinkPlacement) (tp : BitVec 64)
    (nb lu lt : Nat) (sc : Bool) :
    TablePool γm γh pl tp nb lu lt sc =
      (MallocngX86HeapP (PoolStatePred nb lu lt sc) pl tp γh 0 0 ∗
        modeTokFull γm ModeTag.plain.encode) := by
  unfold TablePool TablePoolCore
  have heq : MallocngX86HeapP (PoolStatePred nb lu lt sc) pl tp γh 0 0 =
      (ErrnoOwn tp ∗ MallocngX86HeapCoreP (PoolStatePred nb lu lt sc) pl γh 0 0) :=
    MallocngX86HeapPAt_eq_errno_sep X86.ghostNatMapOps .gib64
      (PoolStatePred nb lu lt sc) pl tp γh 0 0
  rw [heq]
  apply X86.Entails.antisymm <;> sep_perm

public theorem TablePoolCore_mono {γm γh : X86.GName} {pl : LinkPlacement}
    {nb nb' lu lt : Nat} {sc : Bool} (hle : nb' ≤ nb) :
    TablePoolCore γm γh pl nb lu lt sc ⊢ TablePoolCore γm γh pl nb' lu lt sc :=
  X86.sepConj_mono_right _
    (MallocngX86HeapCorePAt_imp (ghost := X86.ghostNatMapOps) (vg := .gib64)
      fun _ _ _ _ h => poolStatePred_mono hle h)

public theorem TablePool_mono {γm γh : X86.GName} {pl : LinkPlacement} {tp : BitVec 64}
    {nb nb' lu lt : Nat} {sc : Bool} (hle : nb' ≤ nb) :
    TablePool γm γh pl tp nb lu lt sc ⊢ TablePool γm γh pl tp nb' lu lt sc :=
  X86.sepConj_mono_right (ErrnoOwn tp) (TablePoolCore_mono hle)

public theorem poolCore_of_initHeapCore (γm γh : X86.GName) (pl : LinkPlacement) (netBudget : Nat) :
    PoolInitHeapCore γm γh pl 2 (Pure.HASHBROWN_POOL_OVERHEAD + netBudget) 2048 ⊢
      |==> TablePoolCore γm γh pl netBudget 0 0 true := by
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  exact X86.sepConj_mono_right _
    (MallocngX86HeapCorePAt_rebudget (ghost := X86.ghostNatMapOps) (vg := .gib64)
      fun st pe1 se1 hinv hP =>
        ⟨Pure.HASHBROWN_POOL_OVERHEAD + netBudget + pe1, 2048 + se1,
          by omega, by omega, poolStatePred_of_initHeap2 hinv hP⟩)

public theorem modeHeapCore_of_tablePoolCore (γm γh : X86.GName) (pl : LinkPlacement)
    (netBudget : Nat) (sc : Bool) :
    TablePoolCore γm γh pl netBudget 0 0 sc ⊢
      |==> PoolModeHeapCore γm γh pl netBudget 64 := by
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  unfold TablePoolCore PoolModeHeapCore
  refine X86.Entails.trans ?_ (X86.sepExists_intro
    (fun tag : ModeTag => modeTokAuth γm tag.encode ∗
      MallocngX86HeapCoreP tag.pred pl γh netBudget 64) ModeTag.plain)
  rw [modeTokFull_eq]
  refine X86.sepConj_mono (X86.sepConj_elim_left _ _) ?_
  exact MallocngX86HeapCorePAt_rebudget (ghost := X86.ghostNatMapOps) (vg := .gib64)
    fun _ pe1 se1 hinv hP =>
      let ⟨hnb, h64⟩ := poolStatePred_to_plain_budgets hinv hP
      ⟨pe1 - netBudget, se1 - 64, by omega, by omega, trivial⟩

public theorem borrow_stdout_modeHeapCore (γm γh : X86.GName) (pl : LinkPlacement) (nb lu lt : Nat) :
    TablePoolCore γm γh pl nb lu lt true ⊢ |==> ∃ₛ pa sa,
      ⌜Pure.mallocPhysCost 1024 ≤ pa ∧ Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
      PoolModeHeapCore γm γh pl pa sa ∗
      TableStdoutBorrow γm nb lu lt pa sa := by
  unfold TablePoolCore MallocngX86HeapCoreP MallocngX86HeapCorePAt
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun st => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun pe1 => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun se1 => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun retiredIds => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜PoolStatePred nb lu lt true st 0 pe1 0 se1⌝ ∗
          (modeTokFull γm ModeTag.plain.encode ∗
            (X86.ghostNatMapOps.auth γh st.allocTable ∗
              sepList (fun aid => X86.ghostNatMapOps.frag γh aid .full []) retiredIds ∗
              MallocngHeapInv x86VmResources .gib64 pl (0 + pe1) (0 + se1) st ∗
              AllocatorExtraInv (0 + pe1) st)))) ?_
  refine X86.pure_sepConj_elim_left fun hP => ?_
  have hInvEx : MallocngHeapInv x86VmResources .gib64 pl (0 + pe1) (0 + se1) st ⊢
      (⌜Pure.MallocngStateInv st⌝ ∗
        MallocngHeapInv x86VmResources .gib64 pl (0 + pe1) (0 + se1) st) := by
    unfold MallocngHeapInv
    refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ =>
      X86.pure_sepConj_intro_left hInv (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hInvEx)))) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st⌝ ∗
          (modeTokFull γm ModeTag.plain.encode ∗
            (X86.ghostNatMapOps.auth γh st.allocTable ∗
              sepList (fun aid => X86.ghostNatMapOps.frag γh aid .full []) retiredIds ∗
              MallocngHeapInv x86VmResources .gib64 pl (0 + pe1) (0 + se1) st ∗
              AllocatorExtraInv (0 + pe1) st)))) ?_
  refine X86.pure_sepConj_elim_left fun hinv => ?_
  obtain ⟨e0, gidLo, hpe_ge, hse_ge, hB⟩ := borrowPred_of_poolStatePred hinv hP
  let tag : ModeTag := ModeTag.borrow e0 gidLo st.nextGroupId nb lu lt
  have hupd : modeTokFull γm ModeTag.plain.encode ⊢ |==> modeTokFull γm tag.encode :=
    modeTok_update γm ModeTag.plain.encode tag.encode
  refine X86.Entails.trans (X86.Entails.trans (X86.sepConj_mono_left _ hupd) (X86.bupd_frame_r _ _))
    (X86.bupd_mono ?_)
  rw [modeTokFull_eq]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 180224)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 32)
  have h1024 : Pure.mallocPhysCost 1024 ≤ 180224 ∧ Pure.mallocSlotsCost 1024 ≤ 32 := by decide
  refine X86.pure_sepConj_intro_left h1024 ?_
  have hp_eq : 180224 + (pe1 - 180224) = 0 + pe1 := by omega
  have hs_eq : 32 + (se1 - 32) = 0 + se1 := by omega
  unfold PoolModeHeapCore TableStdoutBorrow
  have hcore :
      (modeTokAuth γm tag.encode ∗
        (X86.ghostNatMapOps.auth γh st.allocTable ∗
          sepList (fun aid => X86.ghostNatMapOps.frag γh aid .full []) retiredIds ∗
          MallocngHeapInv x86VmResources .gib64 pl (0 + pe1) (0 + se1) st ∗
          AllocatorExtraInv (0 + pe1) st)) ⊢
      ∃ₛ t : ModeTag,
        modeTokAuth γm t.encode ∗
        MallocngX86HeapCoreP t.pred pl γh 180224 32 := by
    refine X86.Entails.trans ?_ (X86.sepExists_intro
      (fun t : ModeTag => modeTokAuth γm t.encode ∗
        MallocngX86HeapCoreP t.pred pl γh 180224 32) tag)
    refine X86.sepConj_mono_right _ ?_
    unfold MallocngX86HeapCoreP MallocngX86HeapCorePAt
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ st)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (pe1 - 180224))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (se1 - 32))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ retiredIds)
    rw [← hp_eq, ← hs_eq]
    exact X86.pure_sepConj_intro_left hB X86.Entails.rfl
  have hbor :
      modeTokFrag γm tag.encode ⊢
      ⌜180224 = 180224 ∧ 32 = 32⌝ ∗
      ∃ₛ (e' g' b' : Nat),
        modeTokFrag γm (ModeTag.borrow e' g' b' nb lu lt).encode := by
    refine X86.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ e0)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ gidLo)
    exact X86.sepExists_intro
      (fun b' : Nat => modeTokFrag γm (ModeTag.borrow e0 gidLo b' nb lu lt).encode)
      st.nextGroupId
  refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono hcore hbor)

public theorem return_stdout_modeHeapCore (γm γh : X86.GName) (pl : LinkPlacement)
    (nb lu lt pa sa : Nat) :
    PoolModeHeapCore γm γh pl (pa - Pure.mallocPhysCost 1024) (sa - Pure.mallocSlotsCost 1024) ∗
      TableStdoutBorrow γm nb lu lt pa sa ⊢
      |==> TablePoolCore γm γh pl nb lu lt false := by
  unfold TableStdoutBorrow
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ⌜pa = 180224 ∧ sa = 32⌝ ∗
        (PoolModeHeapCore γm γh pl (pa - Pure.mallocPhysCost 1024) (sa - Pure.mallocSlotsCost 1024) ∗
          ∃ₛ (e0 gidLo bStart : Nat),
            modeTokFrag γm (ModeTag.borrow e0 gidLo bStart nb lu lt).encode)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
  subst hpa; subst hsa
  have hc_p : 180224 - Pure.mallocPhysCost 1024 = 0 := by decide
  have hc_s : 32 - Pure.mallocSlotsCost 1024 = 0 := by decide
  rw [hc_p, hc_s]
  unfold PoolModeHeapCore
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun tag => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun e0 => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun gidLo => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun bStart => ?_
  let tagB : ModeTag := ModeTag.borrow e0 gidLo bStart nb lu lt
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((modeTokAuth γm tag.encode ∗ modeTokFrag γm tagB.encode) ∗
          MallocngX86HeapCoreP tag.pred pl γh 0 0)) ?_
  have hag := X86.assert_pure_left (modeTok_agree γm tag.encode tagB.encode)
  refine X86.Entails.trans (X86.sepConj_mono_left _ hag) ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun heq => ?_
  have htag : tag = tagB := ModeTag.encode_injective heq
  subst htag
  rw [← modeTokFull_eq]
  unfold TablePoolCore
  refine X86.Entails.trans
    (X86.sepConj_mono (modeTok_update γm tagB.encode ModeTag.plain.encode)
      (MallocngX86HeapCorePAt_imp (ghost := X86.ghostNatMapOps) (vg := .gib64)
        fun _ _ _ _ hB => poolStatePred_of_borrowPred hB))
    (X86.bupd_frame_r _ _)

/-- Allocator-level `malloc(req)` `FnSpec` over `TablePool` for SSE2 `+16` `SwissTable`
    requests (`IsSwissTableReq16 req`, `lt < 2`, `lu + tableAllocCost16 req ≤ nb`). -/
@[expose] public def mallocTableFnSpec (pool : Nat → Nat → Nat → Bool → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (stackNeed : Nat := 752) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜IsSwissTableReq16 req ∧ liveTables < 2 ∧ liveUsed + tableAllocCost16 req ≤ netBudget⌝ ∗
          pool netBudget liveUsed liveTables sc
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧
            ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr req ∗
          block ptr req ∗
          pool netBudget (liveUsed + tableAllocCost16 req) (liveTables + 1) sc
        | _, _ => ⌜False⌝ }

/-- Allocator-level `free(ptr)` `FnSpec` over `TablePool` for SSE2 `+16` `SwissTable`
    backing allocations (`IsSwissTableReq16 req`). -/
@[expose] public def freeTableFnSpec (pool : Nat → Nat → Nat → Bool → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool)
    (stackNeed : Nat := 832) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧
            ptr ≠ 0#64 ∧
            IsSwissTableReq16 req ∧
            1 ≤ liveTables ∧
            tableAllocCost16 req ≤ liveUsed ∧
            liveUsed ≤ netBudget⌝ ∗
          X86.ptsToUninit ptr req ∗
          block ptr req ∗
          pool netBudget liveUsed liveTables sc
        | _ => ⌜False⌝
      post := fun _ _ =>
        pool netBudget (liveUsed - tableAllocCost16 req) (liveTables - 1) sc }

public theorem malloc_table_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) (nb lu lt : Nat) (sc : Bool) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "malloc")
      (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Ctx
      (mallocTableFnSpec (TablePool γm γh pl tp) (MallocngX86Block X86.ghostNatMapOps γh)
        nb lu lt sc (max 752 (td.unlockStack + 64))) := by
  let reqPre := fun req : Nat => IsSwissTableReq16 req ∧ lt < 2 ∧ lu + tableAllocCost16 req ≤ nb
  have hStep := malloc_pool_step_fnSpecAt (reqPre := reqPre)
    (P := PoolStatePred nb lu lt sc)
    (Q := fun req => PoolStatePred nb (lu + tableAllocCost16 req) (lt + 1) sc)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γh
    (fun req h => ⟨Nat.le_trans (by decide) (isSwissTableReq16_bounds h.1).1,
      (isSwissTableReq16_bounds h.1).2⟩)
    (fun _ _ _ _ _ hrpre hlt hinv hP hch =>
      poolStatePred_malloc_slotted_pre hrpre hlt hinv hP hch)
    (fun _ _ _ _ _ _ _ hrpre hlt hinv _ hP hstep =>
      poolStatePred_malloc_slotted_post hrpre hlt hinv hP hstep)
    (fun _ _ _ _ hrpre hge hinv hP =>
      poolStatePred_malloc_mmap_pre hrpre hge hinv hP)
    (fun _ _ _ _ _ _ _ _ hrpre hge hinv _ hP hstep =>
      poolStatePred_malloc_mmap_post hrpre hge hinv hP hstep)
  rw [mkPoolMallocngX86Iface_Ctx]
  refine FnSpec.weaken (stackNeed' := max 752 (td.unlockStack + 64))
    (Nat.le_refl _) (fun args => ?_) (fun args rets => ?_)
    (FnSpec.frame (modeTokFull γm ModeTag.plain.encode) hStep)
  · dsimp only [FnSpec.withFrame, mallocTableFnSpec, mallocPoolStepFnSpec, reqPre]
    split
    · dsimp only; rw [TablePool_eq_token_sep]; sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [FnSpec.withFrame, mallocTableFnSpec, mallocPoolStepFnSpec]
    split
    · dsimp only; rw [TablePool_eq_token_sep]; sep_perm
    · exact X86.pure_sepConj_elim_left False.elim

public theorem free_table_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γm γh : X86.GName) (ptr : BitVec 64) (req nb lu lt : Nat) (sc : Bool) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "free")
      (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
        (rand16 := rand16) (secureByte := secureByte) hPl hLh hRandUnique td γm γh).Ctx
      (freeTableFnSpec (TablePool γm γh pl tp) (MallocngX86Block X86.ghostNatMapOps γh)
        ptr req nb lu lt sc (max 784 td.unlockStack + 48)) := by
  refine fnSpecAt_pure_pre
    (φ := fun _ => IsSwissTableReq16 req ∧ 1 ≤ lt ∧ tableAllocCost16 req ≤ lu ∧ lu ≤ nb)
    (fun args => by
      dsimp only [freeTableFnSpec]
      split
      · refine X86.pure_sepConj_elim_left fun h => ?_
        exact X86.pure_sepConj_intro_left h.2.2 (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      · exact X86.pure_elim False.elim)
    (fun _ hpre_req => ?_)
  have hStep := free_pool_step_fnSpecAt
    (P := PoolStatePred nb lu lt sc)
    (Q := PoolStatePred nb (lu - tableAllocCost16 req) (lt - 1) sc)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    hPl hLh td γh ptr req
    (fun _ _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl hpost hsr =>
      poolStatePred_free_post hgPos hidx hpre_req hinv hP hsl hpost hsr)
  rw [mkPoolMallocngX86Iface_Ctx]
  refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun _ _ => ?_)
    (FnSpec.frame (modeTokFull γm ModeTag.plain.encode) hStep)
  · dsimp only [FnSpec.withFrame, freeTableFnSpec, freePoolStepFnSpec]
    split
    · dsimp only; rw [TablePool_eq_token_sep]
      refine X86.pure_sepConj_elim_left fun h => ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := _ = ptr ∧ ptr ≠ 0#64) ⟨h.1, h.2.1⟩ X86.Entails.rfl) ?_
      sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [FnSpec.withFrame, freeTableFnSpec, freePoolStepFnSpec]
    rw [TablePool_eq_token_sep]; sep_perm

end VerifiedLibraries.MallocngX86
