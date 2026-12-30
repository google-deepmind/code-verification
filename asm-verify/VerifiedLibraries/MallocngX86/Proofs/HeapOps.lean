/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnitCore
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.Leaves

/-!
# Spatial Heap Operations & `.rodata`/`.bss` Bridges (`VerifiedLibraries.MallocngX86.Proofs.HeapOps`)

Provides reusable concrete spatial-logic lemmas over `HeapInv.lean` and `Deps.lean` connecting
compiled x86-64 `mallocng` code proofs to the ISA-agnostic pure models in
`VerifiedLibraries.Mallocng.Proofs.Pure.*`:
1. `.bss` zero-initialization of `AllocCtx` (`__malloc_context`, 928 B) and `MallocngHeapInv`
   from raw ELF `.bss` atoms (`BssDataAtomInit malloc_contextAtom pl`, `malloc_lockAtom`);
2. Index-focus and update laws for `u64ArrayAt` and `AllocCtx` (`active[sc]`, `usage_by_class[sc]`);
3. Physical-memory and `VaSlots` split/credit laws for `SlabPool`;
4. Group and `meta_area` focusing lemmas over `MallocngHeapInv`;
5. Persistent `.rodata` slice extraction for `__malloc_size_classes[sc]` (`u16`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Contiguous Zero-Byte Splitting & `.bss` Initialization of `AllocCtx` / `MallocngHeapInv` -/

private theorem list_replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ptsTo_zeros_split (addr : BitVec 64) (m n : Nat) (hbound : m + n ≤ 2 ^ 64) :
    X86.ptsTo addr .full (List.replicate (m + n) 0#8) =
    (X86.ptsTo addr .full (List.replicate m 0#8) ∗
     X86.ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  rw [list_replicate_add, X86.ptsTo_append (by simp; exact hbound), List.length_replicate]

private theorem ptsTo_zeros_8_eq_u64 (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 8 0#8) = X86.ptsToU64 addr .full 0#64 := by
  unfold X86.ptsToU64
  have h : AsmCore.leBytes64 0#64 = List.replicate 8 0#8 := by decide
  rw [h]

private theorem ptsTo_zeros_4_eq_u32 (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 4 0#8) = X86.ptsToU32 addr .full 0#32 := by
  unfold X86.ptsToU32
  have h : AsmCore.leBytes32 0#32 = List.replicate 4 0#8 := by decide
  rw [h]

private theorem ptsTo_zeros_1_eq_u8 (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 1 0#8) = X86.ptsToU8 addr .full 0#8 := rfl

private theorem sepList_zipIdx_shift {α : Type} (f : α → Nat → X86.SepProp) (xs : List α)
    (k : Nat) :
    sepList (fun p : α × Nat => f p.1 p.2) (xs.zipIdx k) =
    sepList (fun p : α × Nat => f p.1 (p.2 + k)) xs.zipIdx := by
  induction xs generalizing f k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, sepList_cons, Nat.zero_add]
    congr 1
    rw [ih f (k + 1), ih (fun a i => f a (i + k)) 1]
    have hfun : (fun p : α × Nat => f p.1 (p.2 + (k + 1))) =
        (fun p : α × Nat => f p.1 (p.2 + 1 + k)) := by
      funext p; congr 1; omega
    rw [hfun]

/-- Split `8 * n` contiguous zero bytes into a zero-filled `u64ArrayAt base (List.replicate n 0#64)`. -/
public theorem u64ArrayAt_of_zeros (base : BitVec 64) (n : Nat) (hbound : 8 * n ≤ 2 ^ 64) :
    X86.ptsTo base .full (List.replicate (8 * n) 0#8) ⊢
    u64ArrayAt base (List.replicate n 0#64) := by
  induction n generalizing base with
  | zero =>
    unfold u64ArrayAt
    simp only [Nat.mul_zero, List.replicate_zero, X86.ptsTo_nil, List.zipIdx_nil, sepList_nil]
    exact X86.Entails.rfl
  | succ n ih =>
    unfold u64ArrayAt
    have hmul : 8 * (n + 1) = 8 + 8 * n := by omega
    rw [hmul, ptsTo_zeros_split base 8 (8 * n) (by omega), ptsTo_zeros_8_eq_u64]
    simp only [List.replicate_succ, List.zipIdx_cons, sepList_cons, Nat.mul_zero]
    rw [show base + BitVec.ofNat 64 0 = base by bv_omega]
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (ih (base + 8#64) (by omega)) ?_
    unfold u64ArrayAt
    rw [sepList_zipIdx_shift (f := fun v idx =>
      X86.ptsToU64 (base + BitVec.ofNat 64 (8 * idx)) .full v) (List.replicate n 0#64) 1]
    have hfun :
        (fun p : BitVec 64 × Nat => X86.ptsToU64 (base + 8#64 + BitVec.ofNat 64 (8 * p.2)) .full p.1) =
        (fun p : BitVec 64 × Nat => X86.ptsToU64 (base + BitVec.ofNat 64 (8 * (p.2 + 1))) .full p.1) := by
      funext p
      have haddr : base + 8#64 + BitVec.ofNat 64 (8 * p.2) = base + BitVec.ofNat 64 (8 * (p.2 + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * p.2) 8, BitVec.ofNat_add, BitVec.add_assoc]
      rw [haddr]
    rw [hfun]
    exact X86.Entails.rfl

private theorem activeRingHead_empty (brk0 : BitVec 64) (sc : Nat) :
    activeRingHead (Pure.MallocngState.empty brk0) sc = 0#64 := by
  unfold activeRingHead Pure.MallocngState.empty
  by_cases h : sc < 48
  · simp only [List.getD_eq_getElem?_getD, h, List.length_replicate, getElem?_pos, Option.getD_some,
      List.getElem_replicate, List.head?_nil]
  · simp only [List.getD_eq_getElem?_getD, h, List.length_replicate, not_false_eq_true, getElem?_neg,
      Option.getD_none, List.head?_nil]

private theorem activeRingHeads_empty (brk0 : BitVec 64) :
    (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.MallocngState.empty brk0)) =
    List.replicate Pure.NUM_SIZE_CLASSES 0#64 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [activeRingHead_empty]

/-- Initialize `AllocCtx ctxAddr (Pure.MallocngState.empty brk0)` from 928 contiguous zero bytes
    (the ELF `.bss` image of `__malloc_context`). -/
public theorem allocCtx_of_bss_zeros (ctxAddr brk0 : BitVec 64) :
    X86.ptsTo ctxAddr .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ⊢
    |==> AllocCtx ctxAddr (Pure.MallocngState.empty brk0) := by
  unfold AllocCtx
  rw [activeRingHeads_empty]
  simp only [Pure.MallocngState.empty, freeMetaHead, List.headD_nil]
  have hSplit :
      X86.ptsTo ctxAddr .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) =
      (X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full 0#64 ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full 0#32 ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full 0#32 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full 0#64 ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE) .full (List.replicate 384 0#8) ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) .full (List.replicate 384 0#8) ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full (List.replicate 32 0#8) ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full (List.replicate 32 0#8) ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full 0#8 ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) .full (List.replicate 7 0#8) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full 0#64) := by
    change X86.ptsTo ctxAddr .full (List.replicate (8 + 920) 0#8) = _
    rw [ptsTo_zeros_split ctxAddr 8 920 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (920 : Nat) = 4 + 916 from rfl, ptsTo_zeros_split _ 4 916 (by decide), ptsTo_zeros_4_eq_u32]
    rw [show (916 : Nat) = 4 + 912 from rfl, ptsTo_zeros_split _ 4 912 (by decide), ptsTo_zeros_4_eq_u32]
    rw [show (912 : Nat) = 8 + 904 from rfl, ptsTo_zeros_split _ 8 904 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (904 : Nat) = 8 + 896 from rfl, ptsTo_zeros_split _ 8 896 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (896 : Nat) = 8 + 888 from rfl, ptsTo_zeros_split _ 8 888 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (888 : Nat) = 8 + 880 from rfl, ptsTo_zeros_split _ 8 880 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (880 : Nat) = 8 + 872 from rfl, ptsTo_zeros_split _ 8 872 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (872 : Nat) = 8 + 864 from rfl, ptsTo_zeros_split _ 8 864 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (864 : Nat) = 8 + 856 from rfl, ptsTo_zeros_split _ 8 856 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (856 : Nat) = 8 + 848 from rfl, ptsTo_zeros_split _ 8 848 (by decide), ptsTo_zeros_8_eq_u64]
    rw [show (848 : Nat) = 384 + 464 from rfl, ptsTo_zeros_split _ 384 464 (by decide)]
    rw [show (464 : Nat) = 384 + 80 from rfl, ptsTo_zeros_split _ 384 80 (by decide)]
    rw [show (80 : Nat) = 32 + 48 from rfl, ptsTo_zeros_split _ 32 48 (by decide)]
    rw [show (48 : Nat) = 32 + 16 from rfl, ptsTo_zeros_split _ 32 16 (by decide)]
    rw [show (16 : Nat) = 1 + 15 from rfl, ptsTo_zeros_split _ 1 15 (by decide), ptsTo_zeros_1_eq_u8]
    rw [show (15 : Nat) = 7 + 8 from rfl, ptsTo_zeros_split _ 7 8 (by decide), ptsTo_zeros_8_eq_u64]
    simp only [Pure.CTX_OFF_SECRET, Pure.CTX_OFF_INIT_DONE, Pure.CTX_OFF_MMAP_COUNTER,
      Pure.CTX_OFF_FREE_META_HEAD, Pure.CTX_OFF_AVAIL_META, Pure.CTX_OFF_AVAIL_META_COUNT,
      Pure.CTX_OFF_AVAIL_META_AREAS, Pure.CTX_OFF_META_ALLOC_SHIFT, Pure.CTX_OFF_META_AREA_HEAD,
      Pure.CTX_OFF_META_AREA_TAIL, Pure.CTX_OFF_AVAIL_META_AREA_BRK, Pure.CTX_OFF_ACTIVE,
      Pure.CTX_OFF_USAGE_BY_CLASS, Pure.CTX_OFF_UNMAP_SEQ, Pure.CTX_OFF_BOUNCES,
      Pure.CTX_OFF_SEQ, Pure.CTX_OFF_BRK, BitVec.add_assoc]
    rw [show ctxAddr + BitVec.ofNat 64 0 = ctxAddr by bv_omega]
    rfl
  rw [hSplit]
  have hUninit :
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) .full (List.replicate 7 0#8) ⊢
      |==> X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 := by
    have h := X86.ptsTo_to_uninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) (List.replicate 7 0#8)
    simpa using h
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) .full (List.replicate 7 0#8) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hUninit) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full 0#64 ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full 0#32 ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full 0#32 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full 0#64 ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE) .full (List.replicate 384 0#8) ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) .full (List.replicate 384 0#8) ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full (List.replicate 32 0#8) ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full (List.replicate 32 0#8) ∗
         X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full 0#8 ∗
         X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full 0#64)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))))))))
  refine X86.sepConj_mono (u64ArrayAt_of_zeros _ 48 (by decide)) ?_
  exact X86.sepConj_mono (u64ArrayAt_of_zeros _ 48 (by decide)) X86.Entails.rfl

/-- Initialize the complete concrete x86-64 `MallocngHeapInv` directly from ELF `.bss` zero-bytes
    for `__malloc_context` (928 B) and `__malloc_lock` (4 B), plus `brkOwn`, `physMem`, and
    `vaSlotsAt`. -/
public theorem mallocngHeapInv_init_from_bss {vg : VaGranularity} {pl : LinkPlacement}
    {brk0 : BitVec 64} {physAvail slotsAvail : Nat}
    (hmin : Pure.PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full
        (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
     X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
     X86.brkOwn brk0 brk0 ∗
     X86.physMemOwn physAvail ∗
     X86.vaSlotsAt vg slotsAvail) ⊢
    |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail (Pure.MallocngState.empty brk0) := by
  rw [ptsTo_zeros_4_eq_u32]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (allocCtx_of_bss_zeros _ brk0)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  exact X86.bupd_mono (mallocngHeapInv_empty_intro (vm := x86VmResources) (vg := vg) hmin hlim)

/-! ## 2. `u64ArrayAt` & `AllocCtx` Index Focus / Update Laws -/

/-- Focus entry `i` out of `u64ArrayAt base vals`. -/
public theorem u64ArrayAt_extract (base : BitVec 64) (vals : List (BitVec 64)) (i : Nat)
    (hi : i < vals.length) :
    u64ArrayAt base vals =
      (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (vals[i]'hi) ∗
       sepList (fun p : BitVec 64 × Nat =>
         X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1)
         (vals.zipIdx.take i ++ vals.zipIdx.drop (i + 1))) := by
  unfold u64ArrayAt
  have hlen : i < vals.zipIdx.length := by simp [hi]
  have hget : vals.zipIdx[i]'hlen = (vals[i]'hi, i) := by simp [List.getElem_zipIdx]
  rw [sepList_extract _ vals.zipIdx i hlen, hget]

/-- Update entry `i` of `u64ArrayAt base vals` from `vals[i]` to `v`. -/
public theorem u64ArrayAt_set (base : BitVec 64) (vals : List (BitVec 64)) (i : Nat)
    (hi : i < vals.length) (v : BitVec 64) :
    (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v ∗
     sepList (fun p : BitVec 64 × Nat =>
       X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1)
       (vals.zipIdx.take i ++ vals.zipIdx.drop (i + 1))) =
    u64ArrayAt base (vals.set i v) := by
  have hset : (vals.set i v).zipIdx = vals.zipIdx.set i (v, i) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_zipIdx, List.getElem_set]
      by_cases hji : i = j
      · subst hji; simp
      · simp [hji]
  have hlen : i < vals.zipIdx.length := by simp [hi]
  unfold u64ArrayAt
  rw [hset]
  exact sepList_set (fun p : BitVec 64 × Nat =>
    X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1) vals.zipIdx i hlen (v, i)

/-- Focus `ctx.active[sc]` (`sc < 48`) out of `AllocCtx ctxAddr st`. -/
public theorem allocCtx_extract_active (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < Pure.NUM_SIZE_CLASSES) :
    let actBase := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE
    let heads := (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)
    AllocCtx ctxAddr st =
      (X86.ptsToU64 (actBase + BitVec.ofNat 64 (8 * sc)) .full (activeRingHead st sc) ∗
       (X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
        X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
        X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
        sepList (fun p : BitVec 64 × Nat =>
          X86.ptsToU64 (actBase + BitVec.ofNat 64 (8 * p.2)) .full p.1)
          (heads.zipIdx.take sc ++ heads.zipIdx.drop (sc + 1)) ∗
        u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
        X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
        X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
        X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
        X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk)) := by
  intro actBase heads
  have hlen : sc < heads.length := by simp [heads, hsc]
  have hget : heads[sc]'hlen = activeRingHead st sc := by simp [heads]
  unfold AllocCtx
  rw [u64ArrayAt_extract actBase heads sc hlen, hget]
  sep_perm

/-! ## 3. `SlabPool` Physical & VA-Slot Budget Split/Credit Laws -/

/-- Withdraw `delta` physical bytes from `SlabPool vm vg (physAvail + delta) slotsAvail`. -/
public theorem slabPool_split_phys {vm : X86VmResources} {vg : VaGranularity}
    {physAvail delta slotsAvail : Nat} :
    SlabPool vm vg (physAvail + delta) slotsAvail ⊢
      (vm.physMem delta ∗ SlabPool vm vg physAvail slotsAvail) := by
  revert delta
  intro extra
  unfold SlabPool VaSlots
  refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
  have hsum : physAvail + extra + pe = extra + (physAvail + pe) := by omega
  rw [hsum, vm.physMem_add]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (vm.physMem extra ∗ (vm.physMem (physAvail + pe) ∗ vm.vaSlotsAt vg (slotsAvail + se)))) ?_
  refine X86.sepConj_mono_right _ ?_
  exact X86.Entails.trans
    (X86.sepExists_intro (fun se' => vm.physMem (physAvail + pe) ∗ vm.vaSlotsAt vg (slotsAvail + se')) se)
    (X86.sepExists_intro (fun pe' => ∃ₛ se', vm.physMem (physAvail + pe') ∗ vm.vaSlotsAt vg (slotsAvail + se')) pe)

/-- Credit `delta` physical bytes back into `SlabPool vm vg physAvail slotsAvail`. -/
public theorem slabPool_credit_phys {vm : X86VmResources} {vg : VaGranularity}
    {physAvail delta slotsAvail : Nat} :
    (vm.physMem delta ∗ SlabPool vm vg physAvail slotsAvail) ⊢
      SlabPool vm vg (physAvail + delta) slotsAvail := by
  unfold SlabPool VaSlots
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun pe => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
  have hsum : physAvail + delta + pe = delta + (physAvail + pe) := by omega
  rw [hsum, vm.physMem_add delta (physAvail + pe)]
  sep_perm

/-- Withdraw `delta` VA-slot credits from `SlabPool vm vg physAvail (slotsAvail + delta)`. -/
public theorem slabPool_split_slots {vm : X86VmResources} {vg : VaGranularity}
    {physAvail slotsAvail delta : Nat} :
    SlabPool vm vg physAvail (slotsAvail + delta) ⊢
      (VaSlots vm vg delta ∗ SlabPool vm vg physAvail slotsAvail) := by
  revert delta
  intro extra
  unfold SlabPool VaSlots
  refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
  have hsum : slotsAvail + extra + se = extra + (slotsAvail + se) := by omega
  rw [hsum, vm.vaSlotsAt_add]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (vm.vaSlotsAt vg extra ∗ (vm.physMem (physAvail + pe) ∗ vm.vaSlotsAt vg (slotsAvail + se)))) ?_
  refine X86.sepConj_mono_right _ ?_
  exact X86.Entails.trans
    (X86.sepExists_intro (fun se' => vm.physMem (physAvail + pe) ∗ vm.vaSlotsAt vg (slotsAvail + se')) se)
    (X86.sepExists_intro (fun pe' => ∃ₛ se', vm.physMem (physAvail + pe') ∗ vm.vaSlotsAt vg (slotsAvail + se')) pe)

/-- Credit `delta` VA-slot credits back into `SlabPool vm vg physAvail slotsAvail`. -/
public theorem slabPool_credit_slots {vm : X86VmResources} {vg : VaGranularity}
    {physAvail slotsAvail delta : Nat} :
    (VaSlots vm vg delta ∗ SlabPool vm vg physAvail slotsAvail) ⊢
      SlabPool vm vg physAvail (slotsAvail + delta) := by
  unfold SlabPool VaSlots
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun pe => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
  have hsum : slotsAvail + delta + se = delta + (slotsAvail + se) := by omega
  rw [hsum, vm.vaSlotsAt_add vg delta (slotsAvail + se)]
  sep_perm

/-! ## 4. Group & `meta_area` Focus Laws Over `MallocngHeapInv` -/

/-- Focus both `MetaSlot (st.groups[gi])` and `GroupAt vm vg (st.groups[gi])` out of
    `MallocngHeapInv`. -/
public theorem mallocngHeapInv_focus_group {vm : X86VmResources} {vg : VaGranularity}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gi : Nat} (hgi : gi < st.groups.length) :
    let g := st.groups[gi]'hgi
    let rest := st.groups.take gi ++ st.groups.drop (gi + 1)
    MallocngHeapInv vm vg pl physAvail slotsAvail st =
      (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
       MetaSlot g ∗
       GroupAt vm vg g ∗
       (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
        X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
        sepList MetaSlot rest ∗
        sepList (GroupAt vm vg) rest ∗
        sepList (MetaAreaAt vm vg st.secret) st.metaAreas ∗
        FreeMetaRingSep st.freeMetaRing ∗
        X86.brkOwn st.brkStart st.brkCur ∗
        SlabPool vm vg physAvail slotsAvail)) := by
  intro g rest
  unfold MallocngHeapInv
  rw [sepList_extract MetaSlot st.groups gi hgi,
    sepList_extract (GroupAt vm vg) st.groups gi hgi]
  sep_perm

/-- Focus `MetaAreaAt vm vg st.secret (st.metaAreas[ai])` out of `MallocngHeapInv`. -/
public theorem mallocngHeapInv_focus_metaArea {vm : X86VmResources} {vg : VaGranularity}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {ai : Nat} (hai : ai < st.metaAreas.length) :
    let a := st.metaAreas[ai]'hai
    let rest := st.metaAreas.take ai ++ st.metaAreas.drop (ai + 1)
    MallocngHeapInv vm vg pl physAvail slotsAvail st =
      (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
       MetaAreaAt vm vg st.secret a ∗
       (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
        X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
        sepList MetaSlot st.groups ∗
        sepList (GroupAt vm vg) st.groups ∗
        sepList (MetaAreaAt vm vg st.secret) rest ∗
        FreeMetaRingSep st.freeMetaRing ∗
        X86.brkOwn st.brkStart st.brkCur ∗
        SlabPool vm vg physAvail slotsAvail)) := by
  intro a rest
  unfold MallocngHeapInv
  rw [sepList_extract (MetaAreaAt vm vg st.secret) st.metaAreas ai hai]
  sep_perm

/-! ## 5. Persistent `.rodata` Table Extraction (`__malloc_size_classes[sc]`) -/

private theorem size_classes_meta :
    malloc_size_classesAtom.size = 96 ∧
    malloc_size_classesAtom.relocs = [] ∧
    malloc_size_classesAtom.bytes.length = 96 := by
  decide

private theorem sizeClassBytes_slice_eq_leBytes16 {sc : Nat} (hsc : sc < 48) :
    (Pure.sizeClassBytes.drop (2 * sc)).take 2 =
      AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) := by
  have hfin : sc = (⟨sc, hsc⟩ : Fin 48).val := rfl
  rw [hfin]
  generalize (⟨sc, hsc⟩ : Fin 48) = i
  revert i
  decide +kernel

/-- Extract persistent 16-bit `ptsTo` for `__malloc_size_classes[sc]` (`sc < 48`) directly from
    `RODataAtomLoaded malloc_size_classesAtom pl`. -/
public theorem rodata_size_classes_u16 (pl : LinkPlacement) {sc : Nat} (hsc : sc < 48) :
    RODataAtomLoaded malloc_size_classesAtom pl ⊢
      X86.ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
        (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) := by
  rcases size_classes_meta with ⟨hsz, hrel, hlen⟩
  have hsub : 2 * sc + 2 ≤ x86RelocArch.dataSize malloc_size_classesAtom := by
    change 2 * sc + 2 ≤ malloc_size_classesAtom.size; omega
  have hSlice :=
    AtomSep.ObjLink.roDataAtomLoadedG_extract_slice (Prop_ := X86.SepProp)
      (arch := x86RelocArch) (atom := malloc_size_classesAtom) (pl := pl)
      (off := 2 * sc) (len := 2) hsub hrel
      (by change malloc_size_classesAtom.bytes.length = malloc_size_classesAtom.size; omega)
  change RODataAtomLoaded malloc_size_classesAtom pl ⊢
    X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
      ((malloc_size_classesAtom.bytes.drop (2 * sc)).take 2) at hSlice
  rw [malloc_size_classesAtom_bytes_eq, sizeClassBytes_slice_eq_leBytes16 hsc] at hSlice
  exact hSlice

end VerifiedLibraries.MallocngX86
