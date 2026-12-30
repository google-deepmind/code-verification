/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnlinkPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedGroupsPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.HeapOps
public import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeBase

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers

/-!
# Spatial & Pure-Bridge Helpers for x86-64 `nontrivial_free` (`NontrivialFreeHelpers`)

Zero-cert helper module providing:
1. `AllocCtx` field focusing & updates (`free_meta_head`, `active[sc]`, `usage_by_class[sc]`,
   `bounces[k]`, `unmap_seq`, `seq`);
2. Multi-element `sepList` focusing & `Pure.eraseAt` spatial laws for `MetaSlot` / `GroupAt`;
3. `freeSlot_to_uninit`, `groupHdr_to_uninit12`, and `collapseAllFreeMmapGroup_sep` producing
   an `X86.MunmapRegion` + `X86.vmaTokenAt` directly for `nontrivialFreeOpenFnSpec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.NontrivialFree

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity)
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-! ## 1. `sepList` Multi-Element & `eraseAt` Spatial Laws -/

public theorem sepList_eraseAt {α : Type} (P : α → X86.SepProp) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    sepList P xs = (P (xs[i]'hi) ∗ sepList P (Pure.eraseAt xs i)) := by
  exact sepList_extract P xs i hi

public theorem sepList_extract_two {α : Type} (P : α → X86.SepProp) (xs : List α)
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    ∃ F : X86.SepProp,
      sepList P xs = (P (xs[i]'hi) ∗ P (xs[j]'hj) ∗ F) ∧
      ∀ (a b : α),
        (P a ∗ P b ∗ F) = sepList P ((xs.set i a).set j b) := by
  have hEx1 := sepList_extract P xs i hi
  by_cases hlt : j < i
  · let ys := xs.take i ++ xs.drop (i + 1)
    have hjY : j < ys.length := by
      simp only [ys, List.length_append, List.length_take, List.length_drop]; omega
    have hGetY : ys[j]'hjY = xs[j]'hj := by
      simp only [ys]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    have hEx2 := sepList_extract P ys j hjY
    rw [hGetY] at hEx2
    refine ⟨sepList P (ys.take j ++ ys.drop (j + 1)), ?_, fun a b => ?_⟩
    · rw [hEx1, hEx2]
    · have hiSet : i < ((xs.set i a).set j b).length := by simp [hi]
      have hGetI : ((xs.set i a).set j b)[i]'hiSet = a := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      have hRestI : ((xs.set i a).set j b).take i ++ ((xs.set i a).set j b).drop (i + 1) =
          ys.set j b := by
        apply List.ext_getElem
        · simp [ys]
        · intro k hk1 hk2
          by_cases hki : k < i
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            by_cases hkj : k = j
            · subst hkj; simp
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                  List.getElem_set_ne (by omega)]
              simp only [ys]
              rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            have hIdxEq : i + 1 + (k - (List.take i ((xs.set i a).set j b)).length) = k + 1 := by
              simp; omega
            have hSetStep : ((xs.set i a).set j b)[i + 1 + (k - (List.take i ((xs.set i a).set j b)).length)]'(by simp at hk1 ⊢; omega) =
                xs[k + 1]'(by simp [ys] at hk2; omega) := by
              simp only [hIdxEq, List.getElem_set_ne (by omega : j ≠ k + 1),
                List.getElem_set_ne (by omega : i ≠ k + 1)]
            rw [hSetStep, List.getElem_set_ne (by omega : j ≠ k)]
            simp only [ys]
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega
      rw [sepList_extract P ((xs.set i a).set j b) i hiSet, hGetI, hRestI,
          ← sepList_set P ys j hjY b]
  · have hgt : i < j := by omega
    let ys := xs.take i ++ xs.drop (i + 1)
    have hjY : j - 1 < ys.length := by
      simp only [ys, List.length_append, List.length_take, List.length_drop]; omega
    have hGetY : ys[j - 1]'hjY = xs[j]'hj := by
      simp only [ys]
      rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1; simp; omega
    have hEx2 := sepList_extract P ys (j - 1) hjY
    rw [hGetY] at hEx2
    refine ⟨sepList P (ys.take (j - 1) ++ ys.drop j), ?_, fun a b => ?_⟩
    · rw [hEx1, hEx2, show j - 1 + 1 = j by omega]
    · have hiSet : i < ((xs.set i a).set j b).length := by simp [hi]
      have hGetI : ((xs.set i a).set j b)[i]'hiSet = a := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      have hRestI : ((xs.set i a).set j b).take i ++ ((xs.set i a).set j b).drop (i + 1) =
          ys.set (j - 1) b := by
        apply List.ext_getElem
        · simp [ys]
        · intro k hk1 hk2
          by_cases hki : k < i
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_ne (by omega)]
            simp only [ys]
            rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            have hIdxEq : i + 1 + (k - (List.take i ((xs.set i a).set j b)).length) = k + 1 := by
              simp; omega
            by_cases hkj : k = j - 1
            · subst hkj
              have hEqJ : i + 1 + (j - 1 - (List.take i ((xs.set i a).set j b)).length) = j := by
                simp; omega
              simp only [hEqJ, List.getElem_set_self]
            · have hSetStep : ((xs.set i a).set j b)[i + 1 + (k - (List.take i ((xs.set i a).set j b)).length)]'(by simp at hk1 ⊢; omega) =
                  xs[k + 1]'(by simp [ys] at hk2; omega) := by
                simp only [hIdxEq, List.getElem_set_ne (by omega : j ≠ k + 1),
                  List.getElem_set_ne (by omega : i ≠ k + 1)]
              rw [hSetStep, List.getElem_set_ne (by omega : j - 1 ≠ k)]
              simp only [ys]
              rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              congr 1; simp; omega
      rw [sepList_extract P ((xs.set i a).set j b) i hiSet, hGetI, hRestI,
          ← sepList_set P ys (j - 1) hjY b, show j - 1 + 1 = j by omega]

/-! ## 2. `AllocCtx` Field Focus & Update Helpers -/

/-- Focus `ctx.free_meta_head` (`ctxAddr + 16`) for updating `freeMetaRing`. -/
public theorem allocCtx_focus_freeMetaHead (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 16#64) .full (AsmCore.leBytes64 (freeMetaHead st)) ∗ F) ∧
      ∀ (ring' : List (BitVec 64)),
        (X86.ptsTo (ctxAddr + 16#64) .full (AsmCore.leBytes64 (ring'.headD 0#64)) ∗ F) =
          AllocCtx ctxAddr { st with freeMetaRing := ring' } := by
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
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
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun ring' => ?_⟩
  · unfold AllocCtx X86.ptsToU64
    have h16 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD = ctxAddr + 16#64 := rfl
    rw [h16]; sep_perm
  · unfold AllocCtx X86.ptsToU64 freeMetaHead
    have h16 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD = ctxAddr + 16#64 := rfl
    have hAct : activeRingHead { st with freeMetaRing := ring' } = activeRingHead st := rfl
    rw [h16, hAct]; sep_perm

/-- Focus `ctx.usage_by_class[sc]` (`ctxAddr + 464 + 8 * sc`) for atomic subtraction. -/
public theorem allocCtx_focus_usage (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < st.usageByClass.length) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (st.usageByClass[sc]'hsc)) ∗ F) ∧
      ∀ (v' : BitVec 64),
        (X86.ptsTo (ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 v') ∗ F) =
          AllocCtx ctxAddr { st with usageByClass := st.usageByClass.set sc v' } := by
  have hBase : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS = ctxAddr + 464#64 := rfl
  have hEx := u64ArrayAt_extract (ctxAddr + 464#64) st.usageByClass sc hsc
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    sepList (fun (p : BitVec 64 × Nat) =>
      X86.ptsToU64 ((ctxAddr + 464#64) + BitVec.ofNat 64 (8 * p.2)) .full p.1)
      (st.usageByClass.zipIdx.take sc ++ st.usageByClass.zipIdx.drop (sc + 1)) ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun v' => ?_⟩
  · unfold AllocCtx; rw [hBase, hEx]; unfold X86.ptsToU64; sep_perm
  · unfold AllocCtx
    have hAct : activeRingHead { st with usageByClass := st.usageByClass.set sc v' } = activeRingHead st := rfl
    have hFm : freeMetaHead { st with usageByClass := st.usageByClass.set sc v' } = freeMetaHead st := rfl
    rw [hBase, hAct, hFm, ← u64ArrayAt_set (ctxAddr + 464#64) st.usageByClass sc hsc v']
    unfold X86.ptsToU64; sep_perm

private theorem list_split_at {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih k' (Nat.lt_of_succ_lt_succ hk)

/-- Focus `ctx.bounces[k]` (`ctxAddr + 880 + k`) for read-only bounce inspection (`k < st.bounces.length`). -/
public theorem allocCtx_focus_bounce (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {k : Nat} (hk : k < st.bounces.length) (hlen : st.bounces.length ≤ 2 ^ 64) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 880#64 + BitVec.ofNat 64 k) .full [st.bounces[k]'hk] ∗ F) := by
  have hSplit := list_split_at st.bounces k hk
  have h880 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES = ctxAddr + 880#64 := rfl
  have hPts : X86.ptsTo (ctxAddr + 880#64) .full st.bounces =
      (X86.ptsTo (ctxAddr + 880#64) .full (st.bounces.take k) ∗
       X86.ptsTo (ctxAddr + 880#64 + BitVec.ofNat 64 k) .full [st.bounces[k]'hk] ∗
       X86.ptsTo (ctxAddr + 880#64 + BitVec.ofNat 64 (k + 1)) .full (st.bounces.drop (k + 1))) := by
    conv => lhs; rw [hSplit]
    rw [X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega)]
    have hl1 : (st.bounces.take k).length = k := by simp; omega
    have hl2 : (st.bounces.take k ++ [st.bounces[k]'hk]).length = k + 1 := by simp; omega
    rw [hl1, hl2]; sep_perm
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + 880#64) .full (st.bounces.take k) ∗
    X86.ptsTo (ctxAddr + 880#64 + BitVec.ofNat 64 (k + 1)) .full (st.bounces.drop (k + 1)) ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_⟩
  unfold AllocCtx; rw [h880, hPts]; sep_perm

/-- Focus both `ctx.unmap_seq` (`ctxAddr + 848`, 32 bytes) and `ctx.seq` (`ctxAddr + 912`, 1 byte). -/
public theorem allocCtx_focus_unmapSeq_seq (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 848#64) .full st.unmapSeq ∗
         X86.ptsTo (ctxAddr + 912#64) .full [st.seq] ∗ F) ∧
      ∀ (unmapSeq' : List (BitVec 8)) (seq' : BitVec 8),
        (X86.ptsTo (ctxAddr + 848#64) .full unmapSeq' ∗
         X86.ptsTo (ctxAddr + 912#64) .full [seq'] ∗ F) =
          AllocCtx ctxAddr { st with unmapSeq := unmapSeq', seq := seq' } := by
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun u' s' => ?_⟩
  · unfold AllocCtx X86.ptsToU8
    have h848 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ = ctxAddr + 848#64 := rfl
    have h912 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ = ctxAddr + 912#64 := rfl
    rw [h848, h912]; sep_perm
  · unfold AllocCtx X86.ptsToU8
    have h848 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ = ctxAddr + 848#64 := rfl
    have h912 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ = ctxAddr + 912#64 := rfl
    have hAct : activeRingHead { st with unmapSeq := u', seq := s' } = activeRingHead st := rfl
    have hFm : freeMetaHead { st with unmapSeq := u', seq := s' } = freeMetaHead st := rfl
    rw [h848, h912, hAct, hFm]; sep_perm

/-- Focus `ctx.active[sc]` (`ctxAddr + 80 + 8 * sc`) and rebuild `AllocCtx` for any updated
    state `st'` that agrees with `st` on all fields except `groups` and `activeRings` (and
    preserves `activeRingHead` on all other classes `k ≠ sc`). -/
public theorem allocCtx_focus_active_update (ctxAddr : BitVec 64)
    (st st' : Pure.MallocngState) {sc : Nat} (hsc : sc < Pure.NUM_SIZE_CLASSES)
    (hSecret : st'.secret = st.secret) (hInit : st'.initDone = st.initDone)
    (hMmap : st'.mmapCounter = st.mmapCounter) (hFm : st'.freeMetaRing = st.freeMetaRing)
    (hAm : st'.availMeta = st.availMeta) (hAmc : st'.availMetaCount = st.availMetaCount)
    (hAma : st'.availMetaAreas = st.availMetaAreas) (hMas : st'.metaAllocShift = st.metaAllocShift)
    (hMah : st'.metaAreaHead = st.metaAreaHead) (hMat : st'.metaAreaTail = st.metaAreaTail)
    (hAmb : st'.availMetaAreaBrk = st.availMetaAreaBrk) (hUsage : st'.usageByClass = st.usageByClass)
    (hUnmap : st'.unmapSeq = st.unmapSeq) (hBounces : st'.bounces = st.bounces)
    (hSeq : st'.seq = st.seq) (hBrk : st'.ctxBrk = st.ctxBrk)
    (hOther : ∀ k, k < Pure.NUM_SIZE_CLASSES → k ≠ sc → activeRingHead st' k = activeRingHead st k) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (activeRingHead st sc)) ∗ F) ∧
      (X86.ptsTo (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (activeRingHead st' sc)) ∗ F) =
        AllocCtx ctxAddr st' := by
  let arr := (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)
  let arr' := (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st')
  have hLen : sc < arr.length := by simp [arr, hsc]
  have hArr'Eq : arr' = arr.set sc (activeRingHead st' sc) := by
    apply List.ext_getElem
    · simp [arr, arr']
    · intro k hk1 hk2
      have hk48 : k < Pure.NUM_SIZE_CLASSES := by simp [arr'] at hk1; exact hk1
      by_cases hks : k = sc
      · subst hks; simp [arr', arr]
      · simp [arr', arr, List.getElem_set_ne (Ne.symm hks), hOther k hk48 hks]
  have h80 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE = ctxAddr + 80#64 := rfl
  have hEx := u64ArrayAt_extract (ctxAddr + 80#64) arr sc hLen
  have hGetSc : arr[sc]'hLen = activeRingHead st sc := by simp [arr]
  rw [hGetSc] at hEx
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
    sepList (fun (p : BitVec 64 × Nat) =>
      X86.ptsToU64 ((ctxAddr + 80#64) + BitVec.ofNat 64 (8 * p.2)) .full p.1)
      (arr.zipIdx.take sc ++ arr.zipIdx.drop (sc + 1)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, ?_⟩
  · unfold AllocCtx; rw [h80, hEx]; unfold X86.ptsToU64; sep_perm
  · unfold AllocCtx
    have hFmEq : freeMetaHead st' = freeMetaHead st := by unfold freeMetaHead; rw [hFm]
    rw [hSecret, hInit, hMmap, hFmEq, hAm, hAmc, hAma, hMas, hMah, hMat, hAmb,
        hUsage, hUnmap, hBounces, hSeq, hBrk, h80]
    have hSet := u64ArrayAt_set (ctxAddr + 80#64) arr sc hLen (activeRingHead st' sc)
    rw [← hArr'Eq] at hSet
    rw [← hSet]; unfold X86.ptsToU64; sep_perm

/-! ## 3. Collapsing All-Free Mmap Groups to `X86.ptsToUninit` + `X86.MunmapRegion` -/

private theorem bupd_both_sep {P1 P2 Q1 Q2 : X86.SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj _ _)

public theorem freeSlot_to_uninit (g : Pure.GroupDesc) (h3 : Option (BitVec 8 × BitVec 16)) (j : Nat)
    (h4 : 4 ≤ g.stride) (h64 : g.stride ≤ 2 ^ 64) :
    SlotAt g j (.free h3) ⊢
      |==> X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (12 + j * g.stride)) g.stride := by
  have hsub4 : g.slotAddr j - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + j * g.stride) := by
    unfold Pure.GroupDesc.slotAddr
    have h16 : (16 + j * g.stride) = (12 + j * g.stride) + 4 := by omega
    rw [h16, BitVec.ofNat_add, ← BitVec.add_assoc]; bv_omega
  have h4all : (X86.ptsToUninit (g.slotAddr j - 4#64) 4 ∗ X86.ptsToUninit (g.slotAddr j) (g.stride - 4)) =
      X86.ptsToUninit (g.slotAddr j - 4#64) g.stride := by
    have hadd : g.slotAddr j = (g.slotAddr j - 4#64) + BitVec.ofNat 64 4 := by bv_omega
    conv => lhs; arg 2; rw [hadd]
    rw [← X86.ptsToUninit_add (by omega), show 4 + (g.stride - 4) = g.stride by omega]
  cases h3 with
  | some pair =>
    rcases pair with ⟨b3, off16⟩
    unfold SlotAt; dsimp only
    have hlen4 : ([0#8, b3] ++ AsmCore.leBytes16 off16).length = 4 := by simp [AsmCore.leBytes16]
    refine X86.Entails.trans (X86.sepConj_mono_left _ (by
      simpa [hlen4] using X86.ptsTo_to_uninit (g.slotAddr j - 4#64) ([0#8, b3] ++ AsmCore.leBytes16 off16))) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    rw [h4all, hsub4]; exact X86.Entails.rfl
  | none =>
    unfold SlotAt X86.ptsToU8; dsimp only
    have hlen1 : ([0#8] : List (BitVec 8)).length = 1 := rfl
    refine X86.Entails.trans (X86.sepConj_mono_left _ (by
      simpa [hlen1] using X86.ptsTo_to_uninit (g.slotAddr j - 4#64) [0#8])) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    have hsub3 : g.slotAddr j - 4#64 + BitVec.ofNat 64 1 = g.slotAddr j - 3#64 := by bv_omega
    rw [← hsub3, ← X86.ptsToUninit_add (by omega), show 1 + (g.stride - 1) = g.stride by omega, hsub4]
    exact X86.Entails.rfl

public theorem sepList_freeSlots_to_uninit (g : Pure.GroupDesc)
    (h4 : 4 ≤ g.stride) (h64 : g.stride ≤ 2 ^ 64) (xs : List Pure.SlotStatus) (k : Nat)
    (h64_tot : xs.length * g.stride ≤ 2 ^ 64)
    (hfree : ∀ (i : Nat) (hi : i < xs.length), ∃ h3, xs[i]'hi = .free h3) :
    sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) (xs.zipIdx k) ⊢
      |==> X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride)) (xs.length * g.stride) := by
  induction xs generalizing k with
  | nil =>
    simp only [List.zipIdx_nil, sepList_nil, List.length_nil, Nat.zero_mul, X86.ptsToUninit_zero]
    exact X86.bupd_intro _
  | cons x tl ih =>
    obtain ⟨h3, rfl⟩ := hfree 0 (by simp)
    simp only [List.length_cons, Nat.succ_mul] at h64_tot
    simp only [List.zipIdx_cons, sepList_cons, List.length_cons]
    refine X86.Entails.trans
      (bupd_both_sep (freeSlot_to_uninit g h3 k h4 h64)
        (ih (k + 1) (by omega) (fun i hi => hfree (i + 1) (Nat.succ_lt_succ hi)))) (X86.bupd_mono ?_)
    have hNext : (g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride)) + BitVec.ofNat 64 g.stride =
        g.groupAddr + BitVec.ofNat 64 (12 + (k + 1) * g.stride) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← hNext, ← X86.ptsToUninit_add (by omega),
        show g.stride + tl.length * g.stride = (tl.length + 1) * g.stride by rw [Nat.succ_mul]; omega]
    exact X86.Entails.rfl

public theorem groupHdr_to_uninit12 (g : Pure.GroupDesc) :
    (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
     GroupActiveIdxAt g ∗
     X86.ptsToUninit (g.groupAddr + 9#64) 3) ⊢ |==> X86.ptsToUninit g.groupAddr 12 := by
  have hl8 : (AsmCore.leBytes64 g.metaAddr).length = 8 := by simp [AsmCore.leBytes64]
  have h8 : X86.ptsToU64 g.groupAddr .full g.metaAddr ⊢ |==> X86.ptsToUninit g.groupAddr 8 := by
    unfold X86.ptsToU64; simpa [hl8] using X86.ptsTo_to_uninit g.groupAddr (AsmCore.leBytes64 g.metaAddr)
  have h1 : GroupActiveIdxAt g ⊢ |==> X86.ptsToUninit (g.groupAddr + 8#64) 1 := by
    unfold GroupActiveIdxAt
    by_cases hMp : 0 < g.mapPages
    · simp only [hMp, ↓reduceIte]
      exact X86.ptsTo_to_uninit (g.groupAddr + 8#64) [BitVec.ofNat 8 g.activeIdx]
    · simp only [hMp, ↓reduceIte]
      refine X86.sepExists_elim fun b => X86.pure_sepConj_elim_left fun _ => ?_
      exact X86.ptsTo_to_uninit (g.groupAddr + 8#64) [b]
  refine X86.Entails.trans (bupd_both_sep h8 (X86.Entails.trans (X86.sepConj_mono_left _ h1) (X86.bupd_frame_r _ _)))
    (X86.bupd_mono ?_)
  have h9 : (g.groupAddr + 8#64) + BitVec.ofNat 64 1 = g.groupAddr + 9#64 := by bv_omega
  rw [← h9, ← X86.ptsToUninit_add (by omega)]
  change (X86.ptsToUninit g.groupAddr 8 ∗ X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 8) (1 + 3)) ⊢ _
  rw [← X86.ptsToUninit_add (by omega)]
  exact X86.Entails.rfl

/-- Collapse an all-free mmap-backed `GroupAt x86VmResources vg g` (`0 < g.mapPages`) into
    contiguous `X86.ptsToUninit g.groupAddr g.physBytes ∗ X86.vmaTokenAt vg g.groupAddr g.physBytes`
    (dropping `anonRange` cleanly) ready for `X86.MunmapRegion.uninit`. -/
public theorem collapseAllFreeMmapGroup_sep {vg : VaGranularity} (g : Pure.GroupDesc)
    (hmap : 0 < g.mapPages)
    (hfit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096)
    (h4 : 4 ≤ g.stride) (h64 : g.mapPages * 4096 ≤ 2 ^ 64)
    (hsl_len : g.slots.length = g.lastIdx + 1)
    (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) :
    GroupAt x86VmResources vg g ⊢
      |==> (X86.ptsToUninit g.groupAddr g.physBytes ∗
            X86.mappedPageRange (g.groupAddr.toNat / AsmCore.PAGE_SIZE) (g.physBytes / AsmCore.PAGE_SIZE) ∗
            X86.vmaTokenAt vg g.groupAddr g.physBytes) := by
  have hPhysEq : g.physBytes = g.mapPages * 4096 := rfl
  have hstr64 : g.stride ≤ 2 ^ 64 := by
    have hm : (g.lastIdx + 1) * g.stride = g.lastIdx * g.stride + g.stride := by rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold GroupAt x86VmResources
  simp only [hmap, ↓reduceIte]
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride)
  have hEndCan : g.slotEndAddr g.lastIdx = endAll := rfl
  have hUsed : g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride) = endAll + BitVec.ofNat 64 1 := by
    dsimp only [endAll]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hHdr := groupHdr_to_uninit12 g
  have hSlots := sepList_freeSlots_to_uninit g h4 hstr64 g.slots 0 (by rw [hsl_len]; omega) hfree
  simp only [Nat.zero_mul, Nat.add_zero, hsl_len] at hSlots
  have hCan : X86.ptsToU8 endAll .full 0#8 ⊢ |==> X86.ptsToUninit endAll 1 :=
    X86.ptsTo_to_uninit endAll [0#8]
  rw [hEndCan, hUsed]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (((X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
           GroupActiveIdxAt g ∗
           X86.ptsToUninit (g.groupAddr + 9#64) 3) ∗
          sepList (fun p => SlotAt g p.2 p.1) g.slots.zipIdx) ∗
         (X86.ptsToU8 endAll .full 0#8 ∗
          X86.ptsToUninit (endAll + BitVec.ofNat 64 1) (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
          X86.mappedPageRange (g.groupAddr.toNat / AsmCore.PAGE_SIZE) (g.physBytes / AsmCore.PAGE_SIZE) ∗
          X86.vmaTokenAt vg g.groupAddr g.physBytes)) ∗
         X86.anonRange g.groupAddr g.physBytes) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans
    (bupd_both_sep (bupd_both_sep hHdr hSlots)
      (X86.Entails.trans (X86.sepConj_mono_left _ hCan) (X86.bupd_frame_r _ _)))
    (X86.bupd_mono ?_)
  have hTail : (X86.ptsToUninit endAll 1 ∗
      X86.ptsToUninit (endAll + BitVec.ofNat 64 1) (g.physBytes - (13 + (g.lastIdx + 1) * g.stride))) =
      X86.ptsToUninit endAll (g.physBytes - (12 + (g.lastIdx + 1) * g.stride)) := by
    rw [← X86.ptsToUninit_add (by omega),
        show 1 + (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) =
          g.physBytes - (12 + (g.lastIdx + 1) * g.stride) by omega]
  have hMid : (X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) ((g.lastIdx + 1) * g.stride) ∗
      X86.ptsToUninit endAll (g.physBytes - (12 + (g.lastIdx + 1) * g.stride))) =
      X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) (g.physBytes - 12) := by
    have hE : (g.groupAddr + BitVec.ofNat 64 12) + BitVec.ofNat 64 ((g.lastIdx + 1) * g.stride) = endAll := by
      dsimp only [endAll]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← hE, ← X86.ptsToUninit_add (by omega),
        show (g.lastIdx + 1) * g.stride + (g.physBytes - (12 + (g.lastIdx + 1) * g.stride)) =
          g.physBytes - 12 by omega]
  have hFull : (X86.ptsToUninit g.groupAddr 12 ∗
      X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) (g.physBytes - 12)) =
      X86.ptsToUninit g.groupAddr g.physBytes := by
    rw [← X86.ptsToUninit_add (by omega), show 12 + (g.physBytes - 12) = g.physBytes by omega]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit g.groupAddr 12 ∗
          (X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 12) ((g.lastIdx + 1) * g.stride) ∗
           (X86.ptsToUninit endAll 1 ∗
            X86.ptsToUninit (endAll + BitVec.ofNat 64 1) (g.physBytes - (13 + (g.lastIdx + 1) * g.stride))))) ∗
         X86.mappedPageRange (g.groupAddr.toNat / AsmCore.PAGE_SIZE) (g.physBytes / AsmCore.PAGE_SIZE) ∗
         X86.vmaTokenAt vg g.groupAddr g.physBytes)) ?_
  rw [hTail, hMid, hFull]
  exact X86.Entails.rfl

end VerifiedLibraries.MallocngX86.NontrivialFree
