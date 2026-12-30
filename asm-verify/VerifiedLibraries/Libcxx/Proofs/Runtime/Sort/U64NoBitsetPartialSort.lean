/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.PartialSortHelpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64PartialSortHelpers
import VerifiedLibraries.Libcxx.Generated.StdPartialSortU64NoBitsetDecomp

/-!
# LLVM 22 `libc++` `std::__1::__partial_sort_impl<u64_struct*>` (`_UseBitsetPartition = false`, ProofLib V5 Tier 1)

Proves functional correctness (`FnSpecAt` and `AbiCallOk`) of LLVM 22 `libc++`'s
`std::__1::__partial_sort_impl` instantiation for 8-byte `uint64_t`-wrapper structs
(`_UseBitsetPartition = false`, full in-place heapsort: direct `make_heap` on `[0..n)` +
Floyd bottom-up `sort_heap`) on ProofLib V5 Tier 1 (`Mem2RegPlan.empty` + `BufReaches`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Sort
  (siftDownHoleInv_step_le suffixSorted_vacuous prefixLeSuffix_vacuous
   list_drop_set_of_lt bufReaches_bind
   bv64_add_sub_cancel_left bv64_ofNat_add bv64_ofNat_sub bv64_ofNat_eq_iff
   bv64_ofNat_ult bv64_ofNat_slt bv64_ofNat_sle bv64_ofNat_shl1 bv64_ofNat_lshr1
   bv64_insertBits_1_62 bv64_insertBits_1_63)
open VerifiedLibraries.Libcxx.Generated.StdPartialSortU64NoBitsetDecomp

private abbrev psU64NbFn : PromotedFn :=
  promoteFn stdPartialSortU64NoBitset_l2 Mem2RegPlan.empty

/-! ## Phase 1: Direct `make_heap` on `[0..n)` (B2..B13 → B14) -/

/-- Inner `make_heap` `sift_down` loop (`B11, B12, B13, B10, B3 → B4`) on `[0..n)`. -/
private theorem nb_makeHeap_siftDown_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48) (hn2 : 2 ≤ orig.length)
    (start hole0 child0 : Nat)
    (xs0 : List (BitVec 64)) (v cv0 : BitVec 64)
    (hInv0 : SiftDownHoleInv u64Lt orig xs0 start orig.length hole0 v)
    (hCh0Lt : child0 < orig.length) (hCh0Rel : child0 = 2 * hole0 + 1 ∨ child0 = 2 * hole0 + 2)
    (hCv0 : xs0[child0]? = some cv0)
    (hMax0 : ∀ sib (hsib : sib < xs0.length), sib < orig.length →
      (sib = 2 * hole0 + 1 ∨ sib = 2 * hole0 + 2) → u64Lt cv0 xs0[sib] = false)
    (hGe0 : u64Lt cv0 v = false) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    let halfN := (n - 2) / 2
    let hdr8 : List Val :=
      [ .int .w64 first, .int .w64 last, .int .w64 last,
        .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 (8 * n)),
        .int .w64 (BitVec.ofNat 64 (n - 2)),
        .int .w64 (BitVec.ofNat 64 halfN), .int .w64 (BitVec.ofNat 64 start) ]
    BufReaches psU64NbFn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm orig ∧ IsMaxHeapFrom u64Lt xs1 start n ∧
          out = .jump 4 hdr8 [] ∧ m' = [.init first .full (u64ListBytes xs1)])
      11 (hdr8 ++ [ .int .w64 (BitVec.ofNat 64 child0), .int .w64 v,
        .int .w64 (BitVec.ofNat 64 hole0), .int .w64 cv0 ])
      [] [.init first .full (u64ListBytes xs0)] := by
  intro n last halfN hdr8
  let Exit : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ xs1 : List (BitVec 64),
      xs1.Perm orig ∧ IsMaxHeapFrom u64Lt xs1 start n ∧
      out = .jump 4 hdr8 [] ∧ m' = [.init first .full (u64ListBytes xs1)]
  have hB3 : ∀ (xs : List (BitVec 64)) (hole : Nat),
      SiftDownHoleInv u64Lt orig xs start n hole v →
      (∀ c (hc : c < xs.length), c < n → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
        u64Lt v xs[c] = false) →
      BufReaches psU64NbFn symAddr ab tls Exit 3
        (hdr8 ++ [ .int .w64 v, .int .w64 (BitVec.ofNat 64 hole) ])
        [] [.init first .full (u64ListBytes xs)] := by
    intro xs hole hInvD hDom
    have hLen : xs.length = n := hInvD.1
    have hHoleLt : hole < xs.length := by have := hInvD.2.2.1; omega
    buf_enter; buf_pure
    buf_store 0
    · exact bufCell_write_u64List_addr first _ xs (by rw [bv64_ofNat_shl3]) hHoleLt v (by omega)
    buf_br
    have hFin := siftDownHoleInv_finish hInvD hDom
    exact BufReaches.done 4 hdr8 [] [.init first .full (u64ListBytes (xs.set hole v))]
      ⟨xs.set hole v, hFin.1, hFin.2, rfl, rfl⟩
  let Inv11 : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs mem =>
    ∃ (xs : List (BitVec 64)) (hole child : Nat) (cv : BitVec 64),
      rem = n - hole ∧ SiftDownHoleInv u64Lt orig xs start n hole v ∧
      child < n ∧ (child = 2 * hole + 1 ∨ child = 2 * hole + 2) ∧
      xs[child]? = some cv ∧
      (∀ sib (hsib : sib < xs.length), sib < n →
        (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) → u64Lt cv xs[sib] = false) ∧
      u64Lt cv v = false ∧
      vs = hdr8 ++ [ .int .w64 (BitVec.ofNat 64 child), .int .w64 v,
        .int .w64 (BitVec.ofNat 64 hole), .int .w64 cv ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  refine BufReaches.loop_nat (pfn := psU64NbFn) 11 Inv11 Exit (fun rem vs rs mem ih hInv => by
    rcases hInv with ⟨xs, hole, child, cv, rfl, hInvD, hChLt, hChRel, hCv, hMax, hGe, rfl, rfl, rfl⟩
    have hLen : xs.length = n := hInvD.1
    have hHoleLt : hole < xs.length := by have := hInvD.2.2.1; omega
    have hChildLt : child < xs.length := by omega
    have hCvEq : cv = xs[child]'hChildLt := by
      rw [List.getElem?_eq_getElem hChildLt] at hCv; exact (Option.some.inj hCv).symm
    subst hCvEq
    buf_enter; buf_pure
    buf_store 0
    · exact bufCell_write_u64List_addr first _ xs (by rw [bv64_ofNat_shl3]) hHoleLt (xs[child]'hChildLt) (by omega)
    buf_pure
    let xs1 := xs.set hole (xs[child]'hChildLt)
    have hStep := siftDownHoleInv_step_le hInvD hChLt hChRel hMax hGe
    buf_branch
    · rename_i hLeaf
      rw [bv64_ofNat_slt (by omega) (by omega)] at hLeaf
      have hGtHalf : halfN < child := of_decide_eq_true hLeaf
      exact hB3 xs1 child hStep (fun c _ hcn hch => by omega)
    · rename_i hInt
      rw [bv64_ofNat_slt (by omega) (by omega)] at hInt
      have hLeHalf : child ≤ halfN := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hInt); omega
      have hLen1 : xs1.length = n := by simp [xs1, hLen]
      have hL : 2 * child + 1 < xs1.length := by omega
      have hB10 : ∀ (c2 : Nat) (hc2Lt : c2 < n)
          (hc2Rel : c2 = 2 * child + 1 ∨ c2 = 2 * child + 2)
          (hMax2 : ∀ sib (hsib : sib < xs1.length), sib < n →
            (sib = 2 * child + 1 ∨ sib = 2 * child + 2) →
            u64Lt (xs1[c2]'(by omega)) xs1[sib] = false),
          BufReaches psU64NbFn symAddr ab tls Exit 10
            (hdr8 ++ [ .int .w64 (BitVec.ofNat 64 c2), .int .w64 v,
              .int .w64 (BitVec.ofNat 64 child) ])
            [] [.init first .full (u64ListBytes xs1)] := by
        intro c2 hc2Lt hc2Rel hMax2
        have hc2Xs : c2 < xs1.length := by omega
        buf_enter; buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs1
            (by rw [bv64_ofNat_shl3]) hc2Xs (by omega)
        buf_pure
        buf_branch
        · rename_i hLt2
          rw [bv64_ult_eq_u64Lt] at hLt2
          exact hB3 xs1 child hStep (fun c hc hcn hch =>
            strictWeakOrder_u64.le_trans (hMax2 c hc hcn hch) (strictWeakOrder_u64.le_of_lt hLt2))
        · rename_i hGe2
          rw [bv64_ult_eq_u64Lt] at hGe2
          have hGe2' : u64Lt (xs1[c2]'hc2Xs) v = false := Bool.eq_false_iff.mpr hGe2
          exact ih (n - child) (by omega) _ [] _ ⟨xs1, child, c2, xs1[c2]'hc2Xs, rfl, hStep,
            hc2Lt, hc2Rel, List.getElem?_eq_getElem hc2Xs, hMax2, hGe2', rfl, rfl, rfl⟩
      -- B12
      have hC1 : bvInsertBits 1 62 1#64 (BitVec.ofNat 64 child) = BitVec.ofNat 64 (2 * child + 1) :=
        bv64_insertBits_1_62 (by omega)
      have hC2 : (BitVec.ofNat 64 child <<< 1) + 2#64 = BitVec.ofNat 64 (2 * child + 2) := by
        rw [bv64_ofNat_shl1]; change BitVec.ofNat 64 (2 * child) + BitVec.ofNat 64 2 = _; rw [bv64_ofNat_add]
      buf_enter; buf_pure
      rw [hC1, hC2]
      buf_branch
      · -- 2*child + 2 >= n -> only left child 2*child + 1 -> B10
        rename_i hOnlyL
        rw [bv64_ofNat_sle (by omega) (by omega)] at hOnlyL
        have hGeN : n ≤ 2 * child + 2 := of_decide_eq_true hOnlyL
        exact hB10 (2 * child + 1) (by omega) (Or.inl rfl) (fun sib hsib hsn hch => by
          have hEq : sib = 2 * child + 1 := by omega
          subst sib; exact strictWeakOrder_u64.irrefl _)
      · -- 2*child + 2 < n -> both children -> B13 -> B10
        rename_i hBoth
        rw [bv64_ofNat_sle (by omega) (by omega)] at hBoth
        have hR_n : 2 * child + 2 < n := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hBoth); omega
        have hR : 2 * child + 2 < xs1.length := by omega
        buf_enter; buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs1
            (by rw [bv64_ofNat_shl3]) hR (by omega)
        buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs1
            (by rw [bv64_ofNat_shl3]) hL (by omega)
        buf_pure
        rw [maxChildIdxU64_bv64_plain (xs1[2 * child + 1]'hL) (xs1[2 * child + 2]'hR) child]
        exact hB10 (maxChildIdxU64 (xs1[2 * child + 1]'hL) (xs1[2 * child + 2]'hR) child)
          (maxChildIdxU64_lt hR_n) (maxChildIdxU64_rel _ _ _)
          (fun sib hsib _ hch => maxChildIdxU64_dominates xs1 hL hR sib hsib hch))
    (n - hole0) _ [] _ ⟨xs0, hole0, child0, cv0, rfl, hInv0, hCh0Lt, hCh0Rel, hCv0, hMax0, hGe0, rfl, rfl, rfl⟩

/-- Complete `make_heap` (`B2..B13 → B14`) turning `orig` into a max-heap on `[0..n)`. -/
private theorem nb_makeHeap_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48) (hn2 : 2 ≤ orig.length) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    let hdr : List Val :=
      [ .int .w64 first, .int .w64 last, .int .w64 last,
        .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 (8 * n)),
        .int .w64 (BitVec.ofNat 64 (n - 2)) ]
    BufReaches psU64NbFn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm orig ∧ IsMaxHeap u64Lt xs1 n ∧
          out = .jump 14 hdr [] ∧ m' = [.init first .full (u64ListBytes xs1)])
      2 hdr [] [.init first .full (u64ListBytes orig)] := by
  intro n last hdr
  let halfN := (n - 2) / 2
  let mk8 (start : Nat) : List Val :=
    hdr ++ [ .int .w64 (BitVec.ofNat 64 halfN), .int .w64 (BitVec.ofNat 64 start) ]
  let Exit14 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ xs1 : List (BitVec 64),
      xs1.Perm orig ∧ IsMaxHeap u64Lt xs1 n ∧
      out = .jump 14 hdr [] ∧ m' = [.init first .full (u64ListBytes xs1)]
  let Inv5 : Nat → List Val → RegEnv → BufMem → Prop := fun start vs rs mem =>
    ∃ xs : List (BitVec 64),
      start ≤ halfN ∧ xs.Perm orig ∧ IsMaxHeapFrom u64Lt xs (start + 1) n ∧
      vs = mk8 start ∧ rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  -- B2 -> B5
  buf_enter; buf_pure
  rw [bv64_ofNat_lshr1 (by omega)]
  refine BufReaches.loop_nat (pfn := psU64NbFn) 5 Inv5 Exit14 (fun start vs rs mem ih hInv => by
    rcases hInv with ⟨xs, hStLe, hPerm, hHeap, rfl, rfl, rfl⟩
    have hB4 : ∀ xs1 : List (BitVec 64), xs1.Perm orig → IsMaxHeapFrom u64Lt xs1 start n →
        BufReaches psU64NbFn symAddr ab tls Exit14 4 (mk8 start) []
          [.init first .full (u64ListBytes xs1)] := by
      intro xs1 hP1 hH1
      buf_enter; buf_pure
      buf_branch
      · rename_i hLe0
        rw [bv64_ofNat_sle (by omega) (by decide)] at hLe0
        have hSt0 : start = 0 := by have := of_decide_eq_true hLe0; omega
        subst hSt0
        exact BufReaches.done 14 hdr [] [.init first .full (u64ListBytes xs1)]
          ⟨xs1, hP1, hH1, rfl, rfl⟩
      · rename_i hGt0
        rw [bv64_ofNat_sle (by omega) (by decide)] at hGt0
        have hPos : 0 < start := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hGt0); omega
        refine ih (start - 1) (by omega) _ [] _ ⟨xs1, by omega, hP1, ?_, ?_, rfl, rfl⟩
        · simpa [Nat.sub_add_cancel hPos] using hH1
        · simp only [mk8, hdr, bv64_ofNat_sub hPos (by omega : start < 2 ^ 64)]; rfl
    -- B5 -> B6
    buf_enter; buf_pure
    buf_branch
    · rename_i hGt
      rw [bv64_ofNat_ult (by omega) (by omega)] at hGt
      have := of_decide_eq_true hGt; omega
    · rename_i _
      have hLen : xs.length = n := hPerm.length_eq
      have hS : start < xs.length := by omega
      have hL : 2 * start + 1 < xs.length := by omega
      have hB8 : ∀ (c : Nat) (hcLt : c < n)
          (hcRel : c = 2 * start + 1 ∨ c = 2 * start + 2)
          (hMax : ∀ sib (hsib : sib < xs.length), sib < n →
            (sib = 2 * start + 1 ∨ sib = 2 * start + 2) →
            u64Lt (xs[c]'(by omega)) xs[sib] = false),
          BufReaches psU64NbFn symAddr ab tls Exit14 8
            (mk8 start ++ [ .int .w64 (BitVec.ofNat 64 c) ])
            [] [.init first .full (u64ListBytes xs)] := by
        intro c hcLt hcRel hMax
        have hcXs : c < xs.length := by omega
        buf_enter; buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs (by rw [bv64_ofNat_shl3]) hS (by omega)
        buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs (by rw [bv64_ofNat_shl3]) hcXs (by omega)
        buf_pure
        have hInvInit := siftDownHoleInv_init hPerm (by omega : start < n) (by omega) hHeap
        buf_branch
        · rename_i hLt
          rw [bv64_ult_eq_u64Lt] at hLt
          have hFin := siftDownHoleInv_finish hInvInit
            (fun ch hch hcn hrel =>
              strictWeakOrder_u64.le_trans (hMax ch hch hcn hrel) (strictWeakOrder_u64.le_of_lt hLt))
          rw [List.set_getElem_self] at hFin
          exact hB4 xs hFin.1 hFin.2
        · rename_i hGe
          rw [bv64_ult_eq_u64Lt] at hGe
          have hGe' : u64Lt (xs[c]'hcXs) (xs[start]'hS) = false := Bool.eq_false_iff.mpr hGe
          -- B9 -> B11..B3 -> B4
          buf_enter; buf_pure
          refine bufReaches_bind
            (nb_makeHeap_siftDown_reaches symAddr ab tls first orig hBound hn2 start start c
              xs (xs[start]'hS) (xs[c]'hcXs) hInvInit hcLt hcRel (List.getElem?_eq_getElem hcXs)
              hMax hGe')
            (fun _ _ _ h => by rcases h with ⟨_, _, _, hOut, _⟩; cases hOut)
            (fun nb nvs nrs m₁ h => by
              rcases h with ⟨xs1, hP1, hH1, hOut, rfl⟩
              injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
              exact hB4 xs1 hP1 hH1)
      -- B6
      have hC1 : bvInsertBits 1 62 1#64 (BitVec.ofNat 64 start) = BitVec.ofNat 64 (2 * start + 1) :=
        bv64_insertBits_1_62 (by omega)
      have hC2 : (BitVec.ofNat 64 start <<< 1) + 2#64 = BitVec.ofNat 64 (2 * start + 2) := by
        rw [bv64_ofNat_shl1]; change BitVec.ofNat 64 (2 * start) + BitVec.ofNat 64 2 = _; rw [bv64_ofNat_add]
      buf_enter; buf_pure
      rw [hC1, hC2]
      buf_branch
      · -- 2*start + 2 >= n -> B8 with 2*start + 1
        rename_i hOnlyL
        rw [bv64_ofNat_ule (by omega) (by omega)] at hOnlyL
        have hGeN : n ≤ 2 * start + 2 := of_decide_eq_true hOnlyL
        exact hB8 (2 * start + 1) (by omega) (Or.inl rfl) (fun sib hsib hsn hch => by
          have hEq : sib = 2 * start + 1 := by omega
          subst sib; exact strictWeakOrder_u64.irrefl _)
      · -- 2*start + 2 < n -> B7 -> B8
        rename_i hBoth
        rw [bv64_ofNat_ule (by omega) (by omega)] at hBoth
        have hR_n : 2 * start + 2 < n := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hBoth); omega
        have hR : 2 * start + 2 < xs.length := by omega
        buf_enter; buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs (by rw [bv64_ofNat_shl3]) hR (by omega)
        buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs (by rw [bv64_ofNat_shl3]) hL (by omega)
        buf_pure
        rw [maxChildIdxU64_bv64_plain (xs[2 * start + 1]'hL) (xs[2 * start + 2]'hR) start]
        exact hB8 (maxChildIdxU64 (xs[2 * start + 1]'hL) (xs[2 * start + 2]'hR) start)
          (maxChildIdxU64_lt hR_n) (maxChildIdxU64_rel _ _ _)
          (fun sib hsib _ hch => maxChildIdxU64_dominates xs hL hR sib hsib hch))
    halfN _ [] _ ⟨orig, Nat.le_refl _, List.Perm.refl orig,
      isMaxHeapFrom_vacuous u64Lt orig (by omega), rfl, rfl, rfl⟩

/-! ## Phase 2: Floyd Bottom-Up `sort_heap` (B29..B44 → ret) -/

/-- Floyd downward pass (`B37, B35, B38, B36 → B39`) pushing the root hole to a leaf `0 < hole < len`. -/
private theorem nb_floyd_down_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first retVal : BitVec 64) (xs0 : List (BitVec 64))
    (hBound : 8 * xs0.length ≤ 2 ^ 48)
    (len : Nat) (hlen2 : 2 ≤ len) (hlenLe : len ≤ xs0.length)
    (hHeap0 : IsMaxHeap u64Lt xs0 len) :
    let top := xs0[0]'(by omega)
    let endPtr := first + BitVec.ofNat 64 (8 * len)
    let halfLen := (len - 2) / 2
    BufReaches psU64NbFn symAddr ab tls
      (fun out m' =>
        ∃ (xs1 : List (BitVec 64)) (hole : Nat),
          0 < hole ∧ hole < len ∧ len ≤ 2 * hole + 1 ∧ FloydPopInvU64 xs0 xs1 len hole ∧
          out = .jump 39
            [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
              .int .w64 top, .int .w64 retVal ] [] ∧
          m' = [.init first .full (u64ListBytes xs1)])
      37
      [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 top, .int .w64 retVal,
        .int .w64 (BitVec.ofNat 64 halfLen), .int .w64 first, .int .w64 0#64 ]
      [] [.init first .full (u64ListBytes xs0)] := by
  intro top endPtr halfLen
  let Exit39 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (xs1 : List (BitVec 64)) (hole : Nat),
      0 < hole ∧ hole < len ∧ len ≤ 2 * hole + 1 ∧ FloydPopInvU64 xs0 xs1 len hole ∧
      out = .jump 39
        [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
          .int .w64 top, .int .w64 retVal ] [] ∧
      m' = [.init first .full (u64ListBytes xs1)]
  let Inv37 : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs mem =>
    ∃ (xs : List (BitVec 64)) (hole : Nat),
      rem = len - hole ∧ hole ≤ halfLen ∧ FloydPopInvU64 xs0 xs len hole ∧
      vs = [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 top, .int .w64 retVal,
        .int .w64 (BitVec.ofNat 64 halfLen),
        .int .w64 (first + BitVec.ofNat 64 (8 * hole)), .int .w64 (BitVec.ofNat 64 hole) ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  refine BufReaches.loop_nat (pfn := psU64NbFn) 37 Inv37 Exit39 (fun rem vs rs mem ih hInv => by
    rcases hInv with ⟨xs, hole, rfl, hHoleHalf, hFInv, rfl, rfl, rfl⟩
    have hLen : xs.length = xs0.length := hFInv.1
    have hHoleLt : hole < xs.length := by omega
    have hL : 2 * hole + 1 < xs.length := by omega
    have hB36 : ∀ (child : Nat) (hChLt : child < len)
        (hChRel : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
        (hMax : ∀ sib (hsib : sib < xs.length), sib < len →
          (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
          u64Lt (xs[child]'(by omega)) xs[sib] = false),
        BufReaches psU64NbFn symAddr ab tls Exit39 36
          [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
            .int .w64 (first + BitVec.ofNat 64 (8 * child)),
            .int .w64 top, .int .w64 retVal,
            .int .w64 (BitVec.ofNat 64 halfLen),
            .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
            .int .w64 (BitVec.ofNat 64 child),
            .int .w64 (xs[child]'(by omega)) ]
          [] [.init first .full (u64ListBytes xs)] := by
      intro child hChLt hChRel hMax
      have hStep := floydPopInvU64_step hFInv hChLt hChRel hMax
      buf_enter
      buf_store 0
      · exact bufCell_write_u64List_addr first _ xs rfl hHoleLt (xs[child]'(by omega)) (by omega)
      buf_pure
      buf_branch
      · rename_i hLeaf
        rw [bv64_ofNat_slt (by omega) (by omega)] at hLeaf
        have hGtHalf : halfLen < child := of_decide_eq_true hLeaf
        exact BufReaches.done 39 _ [] _
          ⟨xs.set hole (xs[child]'(by omega)), child, by omega, hChLt, by omega, hStep, rfl, rfl⟩
      · rename_i hInt
        rw [bv64_ofNat_slt (by omega) (by omega)] at hInt
        have hLeHalf : child ≤ halfLen := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hInt); omega
        exact ih (len - child) (by omega) _ [] _
          ⟨xs.set hole (xs[child]'(by omega)), child, rfl, hLeHalf, hStep, rfl, rfl, rfl⟩
    -- B37
    have hV5 : (BitVec.ofNat 64 hole <<< 1) + 2#64 = BitVec.ofNat 64 (2 * hole + 2) := by
      rw [bv64_ofNat_shl1]; change BitVec.ofNat 64 (2 * hole) + BitVec.ofNat 64 2 = _; rw [bv64_ofNat_add]
    have hV3 : bvInsertBits 1 63 1#64 (BitVec.ofNat 64 hole) = BitVec.ofNat 64 (2 * hole + 1) :=
      bv64_insertBits_1_63 (by omega)
    have hV8 : first + BitVec.ofNat 64 (8 * hole) + (BitVec.ofNat 64 hole <<< 3) + 8#64 =
        first + BitVec.ofNat 64 (8 * (2 * hole + 1)) := by
      rw [bv64_ofNat_shl3]; exact bv64_addr_add_eight_mul_add_eight first hole
    buf_enter; buf_pure
    buf_branch
    · -- 2*hole + 2 < len -> B35 (two children)
      rename_i hBoth
      rw [hV5, bv64_ofNat_slt (by omega) (by omega)] at hBoth
      have hR_len : 2 * hole + 2 < len := of_decide_eq_true hBoth
      have hR : 2 * hole + 2 < xs.length := by omega
      have hRPtr : first + BitVec.ofNat 64 (8 * hole) + (BitVec.ofNat 64 hole <<< 3) + 16#64 =
          first + BitVec.ofNat 64 (8 * (2 * hole + 2)) := by
        rw [bv64_ofNat_shl3]; exact bv64_addr_add_eight_mul_add_sixteen first hole
      buf_enter; buf_pure
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs hRPtr hR (by omega)
      buf_pure
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs hV8 hL (by omega)
      buf_pure
      rw [hV8, hRPtr, hV5, hV3,
        maxChildIdxU64_ptr_ite first (xs[2 * hole + 1]'hL) (xs[2 * hole + 2]'hR) hole,
        maxChildIdxU64_bv64_plain (xs[2 * hole + 1]'hL) (xs[2 * hole + 2]'hR) hole,
        maxChildIdxU64_getElem_ite xs hL hR]
      exact hB36 (maxChildIdxU64 (xs[2 * hole + 1]'hL) (xs[2 * hole + 2]'hR) hole)
        (maxChildIdxU64_lt hR_len) (maxChildIdxU64_rel _ _ _)
        (fun sib hsib _ hch => maxChildIdxU64_dominates xs hL hR sib hsib hch)
    · -- 2*hole + 2 >= len -> B38 (only left child 2*hole + 1 = len - 1)
      rename_i hOnlyL
      rw [hV5, bv64_ofNat_slt (by omega) (by omega)] at hOnlyL
      have hGeLen : len ≤ 2 * hole + 2 := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hOnlyL); omega
      buf_enter
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs hV8 hL (by omega)
      buf_pure
      rw [hV8, hV3]
      exact hB36 (2 * hole + 1) (by omega) (Or.inl rfl) (fun sib hsib hSlen hch => by
        have hEq : sib = 2 * hole + 1 := by omega
        subst sib; exact strictWeakOrder_u64.irrefl _))
    len _ [] _ ⟨xs0, 0, by omega, by omega, floydPopInvU64_init hlen2 hlenLe hHeap0,
      by simp only [Nat.mul_zero, BitVec.add_zero], rfl, rfl⟩

/-- `sort_heap` bottom-up sift-up loop (`B42, B43, B44, B32 → B33`) on `[0..len - 1)`. -/
private theorem nb_sortHeap_siftUp_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first retVal : BitVec 64) (xs0 ys : List (BitVec 64))
    (hBound : 8 * xs0.length ≤ 2 ^ 48)
    (len hole0 : Nat) (hlen2 : 2 ≤ len) (hlenLe : len ≤ xs0.length)
    (hHeap0 : IsMaxHeap u64Lt xs0 len) (hSuf0 : SuffixSorted u64Lt xs0 len)
    (hPl0 : PrefixLeSuffix u64Lt xs0 len)
    (hYsPerm : ys.Perm xs0) (hYsDrop : ys.drop len = xs0.drop len)
    (hYsLast : ys[len - 1]'(by have := hYsPerm.length_eq; omega) = xs0[0]'(by omega))
    (zs0 : List (BitVec 64)) (v pv0 : BitVec 64)
    (hHolePos : 0 < hole0) (hInv0 : SiftUpHoleInv u64Lt ys zs0 (len - 1) hole0 v)
    (hDrop0 : zs0.drop (len - 1) = ys.drop (len - 1))
    (hPv0 : zs0[(hole0 - 1) / 2]? = some pv0) (hLt0 : u64Lt pv0 v = true) :
    let lastHeapPtr := first + BitVec.ofNat 64 (8 * (len - 1))
    let par0 := (hole0 - 1) / 2
    BufReaches psU64NbFn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm xs0 ∧ IsMaxHeap u64Lt xs1 (len - 1) ∧
          SuffixSorted u64Lt xs1 (len - 1) ∧ PrefixLeSuffix u64Lt xs1 (len - 1) ∧
          out = .jump 33
            [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
              .int .w64 retVal ] [] ∧
          m' = [.init first .full (u64ListBytes xs1)])
      42
      [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (first + BitVec.ofNat 64 (8 * hole0)),
        .int .w64 v, .int .w64 retVal,
        .int .w64 (BitVec.ofNat 64 par0),
        .int .w64 (first + BitVec.ofNat 64 (8 * par0)),
        .int .w64 pv0 ]
      [] [.init first .full (u64ListBytes zs0)] := by
  intro lastHeapPtr par0
  let Exit33 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ xs1 : List (BitVec 64),
      xs1.Perm xs0 ∧ IsMaxHeap u64Lt xs1 (len - 1) ∧
      SuffixSorted u64Lt xs1 (len - 1) ∧ PrefixLeSuffix u64Lt xs1 (len - 1) ∧
      out = .jump 33
        [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 retVal ] [] ∧
      m' = [.init first .full (u64ListBytes xs1)]
  have hB32 : ∀ (zs : List (BitVec 64)) (hole : Nat),
      SiftUpHoleInv u64Lt ys zs (len - 1) hole v →
      zs.drop (len - 1) = ys.drop (len - 1) →
      (hole = 0 ∨ ∀ p (hp : p < zs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
        u64Lt zs[p] v = false) →
      BufReaches psU64NbFn symAddr ab tls Exit33 32
        [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
          .int .w64 v, .int .w64 retVal ]
        [] [.init first .full (u64ListBytes zs)] := by
    intro zs hole hInvU hDrop hStop
    have hLen : zs.length = xs0.length := hInvU.1.trans hYsPerm.length_eq
    have hHoleLt : hole < zs.length := by have := hInvU.2.1; omega
    buf_enter
    buf_store 0
    · exact bufCell_write_u64List_addr first _ zs rfl hHoleLt v (by omega)
    buf_br
    have hFin := siftUp_pop_finish_u64 hlen2 hHeap0 hSuf0 hPl0 hYsPerm hYsDrop hlenLe hYsLast hInvU hDrop hStop
    exact BufReaches.done 33 _ [] _ ⟨zs.set hole v, hFin.1, hFin.2.1, hFin.2.2.1, hFin.2.2.2, rfl, rfl⟩
  let Inv42 : Nat → List Val → RegEnv → BufMem → Prop := fun hole vs rs mem =>
    ∃ (zs : List (BitVec 64)) (pv : BitVec 64),
      0 < hole ∧ SiftUpHoleInv u64Lt ys zs (len - 1) hole v ∧
      zs.drop (len - 1) = ys.drop (len - 1) ∧
      zs[(hole - 1) / 2]? = some pv ∧ u64Lt pv v = true ∧
      vs = [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
        .int .w64 v, .int .w64 retVal,
        .int .w64 (BitVec.ofNat 64 ((hole - 1) / 2)),
        .int .w64 (first + BitVec.ofNat 64 (8 * ((hole - 1) / 2))),
        .int .w64 pv ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes zs)]
  refine BufReaches.loop_nat (pfn := psU64NbFn) 42 Inv42 Exit33 (fun hole vs rs mem ih hInv => by
    rcases hInv with ⟨zs, pv, hHPos, hInvU, hDrop, hPv, hLt, rfl, rfl, rfl⟩
    have hLen : zs.length = xs0.length := hInvU.1.trans hYsPerm.length_eq
    have hHoleLt : hole < zs.length := by have := hInvU.2.1; omega
    have hParLt : (hole - 1) / 2 < zs.length := by omega
    have hPvEq : pv = zs[(hole - 1) / 2]'hParLt := by
      rw [List.getElem?_eq_getElem hParLt] at hPv; exact (Option.some.inj hPv).symm
    subst hPvEq
    buf_enter; buf_pure
    buf_store 0
    · exact bufCell_write_u64List_addr first _ zs rfl hHoleLt (zs[(hole - 1) / 2]'hParLt) (by omega)
    buf_pure
    let par := (hole - 1) / 2
    let zs1 := zs.set hole (zs[par]'hParLt)
    have hStep := siftUpHoleInv_step strictWeakOrder_u64 hInvU hHPos hLt
    have hDrop1 : zs1.drop (len - 1) = ys.drop (len - 1) := by
      rw [list_drop_set_of_lt zs hInvU.2.1, hDrop]
    buf_branch
    · rename_i hPar0
      have hEq0 : par = 0 := of_decide_eq_true (by
        rw [← bv64_ofNat_eq_iff (by omega : par < 2 ^ 64) (by decide : 0 < 2 ^ 64)]; exact hPar0)
      exact hB32 zs1 par hStep hDrop1 (Or.inl hEq0)
    · rename_i hParNe
      have hParPos : 0 < par := by
        rw [bv64_ofNat_eq_iff (by omega : par < 2 ^ 64) (by decide : 0 < 2 ^ 64)] at hParNe
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hParNe); omega
      have hPar2Lt : (par - 1) / 2 < zs1.length := by simp [zs1]; omega
      -- B43
      buf_enter; buf_pure
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full zs1
          (by rw [bv64_ofNat_sub (by omega : 1 ≤ par) (by omega),
            bv64_ofNat_lshr1 (by omega), bv64_ofNat_shl3])
          hPar2Lt (by simp [zs1]; omega)
      buf_pure
      buf_branch
      · rename_i hLt2
        rw [bv64_ult_eq_u64Lt] at hLt2
        refine ih par (by omega) _ [] _ ⟨zs1, zs1[(par - 1) / 2]'hPar2Lt, hParPos, hStep, hDrop1,
          List.getElem?_eq_getElem hPar2Lt, hLt2, ?_, rfl, rfl⟩
        simp only [par, bv64_ofNat_sub (by omega : 1 ≤ par) (by omega : par < 2 ^ 64),
          bv64_ofNat_lshr1 (by omega : par - 1 < 2 ^ 64), bv64_ofNat_shl3]
      · rename_i hGe2
        rw [bv64_ult_eq_u64Lt] at hGe2
        -- B44 -> B32
        buf_enter; buf_br
        exact hB32 zs1 par hStep hDrop1 (Or.inr fun p hp hch => by
          have hpEq : p = (par - 1) / 2 := by omega
          subst p; exact Bool.eq_false_iff.mpr hGe2))
    hole0 _ [] _ ⟨zs0, pv0, hHolePos, hInv0, hDrop0, hPv0, hLt0, rfl, rfl, rfl⟩

/-- Outer `sort_heap` loop (`B34..B44, B30, B31 → ret`) sorting a max-heap in place. -/
private theorem nb_sortHeap_loop_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig xsInit : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48) (hn2 : 2 ≤ orig.length)
    (hPermInit : xsInit.Perm orig) (hHeapInit : IsMaxHeap u64Lt xsInit orig.length) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    BufReaches psU64NbFn symAddr ab tls
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 last] nrs) ∧
        m' = [.init first .full (u64ListBytes (u64CanonicalSorted orig))])
      34 [ .int .w64 first, .int .w64 last, .int .w64 (BitVec.ofNat 64 n), .int .w64 last ]
      [] [.init first .full (u64ListBytes xsInit)] := by
  intro n last
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 last] nrs) ∧
    m' = [.init first .full (u64ListBytes (u64CanonicalSorted orig))]
  let Inv34 : Nat → List Val → RegEnv → BufMem → Prop := fun len vs rs mem =>
    ∃ xs : List (BitVec 64),
      2 ≤ len ∧ len ≤ n ∧ xs.Perm orig ∧ IsMaxHeap u64Lt xs len ∧
      SuffixSorted u64Lt xs len ∧ PrefixLeSuffix u64Lt xs len ∧
      vs = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * len)),
        .int .w64 (BitVec.ofNat 64 len), .int .w64 last ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  refine BufReaches.loop_nat (pfn := psU64NbFn) 34 Inv34 Stop (fun len vs rs mem ih hInv => by
    rcases hInv with ⟨xs0, hlen2, hlenLe, hPerm0, hHeap0, hSuf0, hPl0, rfl, rfl, rfl⟩
    have hLen0 : xs0.length = n := hPerm0.length_eq
    have h0Lt : 0 < xs0.length := by omega
    have hB33 : ∀ xsNext : List (BitVec 64),
        xsNext.Perm xs0 → IsMaxHeap u64Lt xsNext (len - 1) →
        SuffixSorted u64Lt xsNext (len - 1) → PrefixLeSuffix u64Lt xsNext (len - 1) →
        BufReaches psU64NbFn symAddr ab tls Stop 33
          [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * (len - 1))),
            .int .w64 (BitVec.ofNat 64 len), .int .w64 last ]
          [] [.init first .full (u64ListBytes xsNext)] := by
      intro xsNext hPn hHn hSn hPln
      buf_enter; buf_pure
      buf_branch
      · rename_i hLe2
        rw [bv64_ofNat_sle (by omega) (by decide)] at hLe2
        have hLenEq2 : len = 2 := by have := of_decide_eq_true hLe2; omega
        have hSorted : SortedBy u64Lt xsNext :=
          sortedBy_of_suffixSorted_le_one (by omega) hSn hPln
        have hEqCanon : xsNext = u64CanonicalSorted orig :=
          u64_eq_canonicalSorted (hPn.trans hPerm0) ((sortedBy_u64_iff_pairwise_le xsNext).mp hSorted)
        -- B30 -> B31 -> ret
        buf_enter; buf_pure
        buf_enter; buf_pure
        exact ⟨⟨[], rfl⟩, by rw [hEqCanon]⟩
      · rename_i hGt2
        rw [bv64_ofNat_sle (by omega) (by decide)] at hGt2
        have hLenGt2 : 2 < len := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hGt2); omega
        refine ih (len - 1) (by omega) _ [] _ ⟨xsNext, by omega, by omega,
          hPn.trans hPerm0, hHn, hSn, hPln, ?_, rfl, rfl⟩
        simp only [bv64_ofNat_sub (by omega : 1 ≤ len) (by omega : len < 2 ^ 64)]
    -- B34 -> B37
    buf_enter; buf_pure
    buf_load 0
    · exact bufCell_read_u64List_addr first _ .full xs0
        (by simp only [Nat.mul_zero, BitVec.add_zero]) h0Lt (by omega)
    buf_pure
    rw [bv64_ofNat_sub hlen2 (by omega), bv64_ofNat_lshr1 (by omega)]
    refine bufReaches_bind
      (nb_floyd_down_reaches symAddr ab tls first last xs0 (by omega) len hlen2 (by omega) hHeap0)
      (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, hOut, _⟩; cases hOut)
      (fun nb nvs nrs m₁ h => by
        rcases h with ⟨xs1, hole, hHolePos, hHoleLt, hLeaf, hFInv, hOut, rfl⟩
        injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
        have hLen1 : xs1.length = n := hFInv.1.trans hLen0
        -- B39
        buf_enter; buf_pure
        rw [bv64_eight_mul_sub_eight first (by omega : 0 < len)]
        buf_branch
        · -- hole = len - 1 -> B32 -> B33
          rename_i hAtEnd
          rw [bv64_add_eight_mul_eq_iff first (by omega) (by omega)] at hAtEnd
          have hHoleEnd : hole = len - 1 := of_decide_eq_true hAtEnd
          subst hHoleEnd
          buf_enter
          buf_store 0
          · exact bufCell_write_u64List_addr first _ xs1 rfl (by omega) (xs0[0]'h0Lt) (by omega)
          buf_br
          have hFin := floydPopInvU64_leaf_at_end hlen2 hHeap0 hSuf0 hPl0 hFInv
          exact hB33 _ hFin.1 hFin.2.1 hFin.2.2.1 hFin.2.2.2
        · -- hole < len - 1 -> B40
          rename_i hNeEnd
          rw [bv64_add_eight_mul_eq_iff first (by omega) (by omega)] at hNeEnd
          have hHoleLtEnd : hole < len - 1 := by
            have := of_decide_eq_false (Bool.eq_false_iff.mpr hNeEnd); omega
          have hLastLt : len - 1 < xs1.length := by omega
          have hHoleXs : hole < xs1.length := by omega
          buf_enter; buf_pure
          buf_load 0
          · exact bufCell_read_u64List_addr first _ .full xs1 rfl hLastLt (by omega)
          buf_pure
          buf_store 0
          · exact bufCell_write_u64List_addr first _ xs1 rfl hHoleXs (xs1[len - 1]'hLastLt) (by omega)
          buf_store 0
          · exact bufCell_write_u64List_addr first _ (xs1.set hole (xs1[len - 1]'hLastLt))
              rfl (by simp; omega) (xs0[0]'h0Lt) (by simp; omega)
          buf_pure
          have hV5 : ((first + BitVec.ofNat 64 (8 * hole) - first) + 8#64).sshiftRight 3 =
              BitVec.ofNat 64 (hole + 1) := by
            rw [bv64_add_sub_cancel_left]
            change (BitVec.ofNat 64 (8 * hole) + BitVec.ofNat 64 8).sshiftRight 3 = _
            rw [bv64_ofNat_add, show 8 * hole + 8 = 8 * (hole + 1) by omega,
              bv64_asr3_eight_mul (hole + 1) (by omega)]
          rw [hV5]
          buf_branch
          · rename_i hSmall
            rw [bv64_ofNat_slt (by omega) (by decide)] at hSmall
            have := of_decide_eq_true hSmall; omega
          · rename_i _
            rw [bv64_ofNat_sub (by omega : 2 ≤ hole + 1) (by omega), show hole + 1 - 2 = hole - 1 by omega]
            have hLeafLt := floydPopInvU64_leaf_lt_end hlen2 hHoleLtEnd hLeaf hFInv
            let v := xs1[len - 1]'hLastLt
            let ys := (xs1.set hole v).set (len - 1) (xs0[0]'h0Lt)
            have hYsLen : ys.length = n := by simp [ys, hLen1]
            have hParLt : (hole - 1) / 2 < ys.length := by omega
            have hHoleYs : hole < ys.length := by omega
            have hYsHole : ys[hole]'hHoleYs = v := by
              simp [ys, List.getElem_set_ne (by omega : len - 1 ≠ hole)]
            -- B41
            buf_enter; buf_pure
            buf_load 0
            · exact bufCell_read_u64List_addr first _ .full ys rfl hHoleYs (by omega)
            buf_pure
            buf_load 0
            · exact bufCell_read_u64List_addr first _ .full ys
                (by rw [bv64_ofNat_lshr1 (by omega), bv64_ofNat_shl3]) hParLt (by omega)
            buf_pure
            buf_branch
            · rename_i hGe
              rw [bv64_ule_eq_not_u64Lt, Bool.not_eq_true', hYsHole] at hGe
              have hFin := siftUp_pop_finish_u64 hlen2 hHeap0 hSuf0 hPl0 hLeafLt.1 hLeafLt.2.1 (by omega)
                hLeafLt.2.2.1 hLeafLt.2.2.2 rfl (Or.inr fun p hp hch => by
                  have hpEq : p = (hole - 1) / 2 := by omega
                  subst p; exact hGe)
              have hSetSelf : ys.set hole v = ys := by rw [← hYsHole, List.set_getElem_self]
              rw [hSetSelf] at hFin
              exact hB33 ys hFin.1 hFin.2.1 hFin.2.2.1 hFin.2.2.2
            · rename_i hLt
              rw [bv64_ule_eq_not_u64Lt, hYsHole] at hLt
              have hLt' : u64Lt (ys[(hole - 1) / 2]'hParLt) v = true := by
                cases h : u64Lt (ys[(hole - 1) / 2]'hParLt) v <;> simp [h] at hLt ⊢
              rw [hYsHole, bv64_ofNat_lshr1 (by omega), bv64_ofNat_shl3]
              refine bufReaches_bind
                (nb_sortHeap_siftUp_reaches symAddr ab tls first last xs0 ys (by omega) len hole
                  hlen2 (by omega) hHeap0 hSuf0 hPl0 hLeafLt.1 hLeafLt.2.1 hLeafLt.2.2.1
                  ys v (ys[(hole - 1) / 2]'hParLt) hHolePos hLeafLt.2.2.2 rfl
                  (List.getElem?_eq_getElem hParLt) hLt')
                (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, hOut, _⟩; cases hOut)
                (fun nb nvs nrs m₂ h => by
                  rcases h with ⟨xs2, hP2, hH2, hS2, hPl2, hOut, rfl⟩
                  injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
                  exact hB33 xs2 hP2 hH2 hS2 hPl2)))
    n _ [] _ ⟨xsInit, hn2, Nat.le_refl _, hPermInit, hHeapInit,
      by simpa [hPermInit.length_eq] using suffixSorted_vacuous u64Lt xsInit,
      by simpa [hPermInit.length_eq] using prefixLeSuffix_vacuous u64Lt xsInit, rfl, rfl, rfl⟩

/-! ## Phase 3: Full Entry `BufReaches` (B0, B1, B14, B29 → ret) & Machine Exports -/

private theorem partialSortU64NoBitset_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (xs : List (BitVec 64))
    (hBound : 8 * xs.length ≤ 2 ^ 48) :
    let last := first + BitVec.ofNat 64 (8 * xs.length)
    BufReaches psU64NbFn symAddr ab tls
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 last] nrs) ∧
        m' = [.init first .full (u64ListBytes (u64CanonicalSorted xs))])
      0 [.int .w64 first, .int .w64 last, .int .w64 last]
      [] [.init first .full (u64ListBytes xs)] := by
  intro last
  let n := xs.length
  -- B0
  buf_enter; buf_pure
  buf_branch
  · -- first == last -> n = 0 -> B31 -> ret
    rename_i hEq
    rw [bv64_eq_add_eight_mul_iff first (by omega)] at hEq
    have hn0 : n = 0 := of_decide_eq_true hEq
    have hNil : xs = [] := List.eq_nil_of_length_eq_zero hn0
    subst hNil
    buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, by simp [u64CanonicalSorted]⟩
  · -- n >= 1 -> B1
    rename_i hNe
    rw [bv64_eq_add_eight_mul_iff first (by omega)] at hNe
    have hnPos : 0 < n := by have := of_decide_eq_false (Bool.eq_false_iff.mpr hNe); omega
    buf_enter; buf_pure
    rw [bv64_add_sub_cancel_left, bv64_asr3_eight_mul n (by omega)]
    buf_branch
    · -- n < 2 -> n = 1 -> B14 -> B29 -> B30 -> B31 -> ret
      rename_i hLt2
      rw [bv64_ofNat_slt (by omega) (by decide)] at hLt2
      have hn1 : n = 1 := by have := of_decide_eq_true hLt2; omega
      have hEqCanon : xs = u64CanonicalSorted xs := by
        cases xs with
        | nil => simp [n] at hn1
        | cons a tl =>
          cases tl with
          | nil => simp [u64CanonicalSorted]
          | cons _ _ => simp [n] at hn1
      buf_enter; buf_pure
      buf_branch
      · rename_i _
        buf_enter; buf_pure
        buf_branch
        · rename_i hGe2
          rw [bv64_ofNat_sle (by decide) (by omega)] at hGe2
          have := of_decide_eq_true hGe2; omega
        · rename_i _
          buf_enter; buf_pure
          buf_enter; buf_pure
          exact ⟨⟨[], rfl⟩, by rw [← hEqCanon]⟩
      · rename_i hNeLast; exact absurd (beq_self_eq_true last) hNeLast
    · -- n >= 2 -> B2 (makeHeap) -> B14 -> B29 -> B34 (sortHeap)
      rename_i hGe2
      rw [bv64_ofNat_slt (by omega) (by decide)] at hGe2
      have hn2 : 2 ≤ n := by have := of_decide_eq_false (Bool.eq_false_iff.mpr hGe2); omega
      rw [bv64_ofNat_sub hn2 (by omega)]
      refine bufReaches_bind (nb_makeHeap_reaches symAddr ab tls first xs hBound hn2)
        (fun _ _ _ h => by rcases h with ⟨_, _, _, hOut, _⟩; cases hOut)
        (fun nb nvs nrs m₁ h => by
          rcases h with ⟨xs1, hPerm1, hHeap1, hOut, rfl⟩
          injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
          -- B14 -> B29 -> B34
          buf_enter; buf_pure
          buf_branch
          · rename_i _
            buf_enter; buf_pure
            buf_branch
            · rename_i _
              exact nb_sortHeap_loop_reaches symAddr ab tls first xs xs1 hBound hn2 hPerm1 hHeap1
            · rename_i hLt2
              rw [bv64_ofNat_sle (by decide) (by omega)] at hLt2
              exact absurd (decide_eq_true hn2) hLt2
          · rename_i hNeLast; exact absurd (beq_self_eq_true last) hNeLast)

public section

/-- Functional correctness (`FnSpecAt`) of LLVM 22 `libc++`
    `std::__1::__partial_sort_impl` (`_UseBitsetPartition = false`, 8-byte `uint64_t`-struct,
    full in-place heapsort) under abstract `LinkPlacement`. -/
theorem libcxx_std_partial_sort_impl_u64_nobitset_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdPartialSortU64NoBitsetAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdPartialSortImplU64Spec xs mcs) := by
  have hM : atom.bytes = stdPartialSortU64NoBitsetCanonAtom.bytes ∧
      atom.relocs = [] ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isStdPartialSortU64NoBitsetAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortU64IdMap1 canonStdPartialSortU64NoBitsetId atom.id) id
  have hCanonId : stdPartialSortU64NoBitsetCanonAtom.id = canonStdPartialSortU64NoBitsetId := rfl
  have hCanonRel : stdPartialSortU64NoBitsetCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdPartialSortU64NoBitsetCanonAtom.id = pl.atomAddr atom.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortU64IdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdPartialSortU64NoBitsetCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_u64_leaf_match rfl hCanonRel hM.2.2 hM.1 hM.2.1)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdPartialSortU64NoBitsetCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs hCanonRel)
  let envCtx : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => 0#64) (arm64CallConvTableOf [(0, stdPartialSortU64NoBitset_cc)])
  have hLower := stdPartialSortU64NoBitset_lowerSound onExit pl' ctx envCtx hCodeCanon hVenCanon
  rw [hAddr] at hLower
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr
    (ccId := 0) (nArgs := 3) (nRets := 1) (sn := mcs) (stackNeed := 0)
    (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty stdPartialSortU64NoBitset_l2) rfl rfl (Nat.zero_le mcs) hLower ?_
  intro args ab
  dsimp only [V4CallSpec.ofCallSpecExact, stdPartialSortImplU64Spec, CallSpec.fn3, mkV4GprSpec]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact pure_elim False.elim
  · cases v0 with
    | int w0 _ => cases w0 <;> exact pure_elim False.elim
    | _ => exact pure_elim False.elim
  · cases v0 with
    | int w0 _ =>
      cases w0 <;> try exact pure_elim False.elim
      cases v1 with
      | int w1 _ => cases w1 <;> exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim
  · cases v0 with
    | int w0 first =>
      cases w0 <;> try exact pure_elim False.elim
      cases v1 with
      | int w1 middle =>
        cases w1 <;> try exact pure_elim False.elim
        cases v2 with
        | int w2 last =>
          cases w2 <;> try exact pure_elim False.elim
          dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
          refine pure_sepConj_elim_left fun ⟨hMid, hLast⟩ => ?_
          subst hMid; subst hLast
          by_cases hBound : 8 * xs.length ≤ 2 ^ 48
          · have hReach := partialSortU64NoBitset_bufReaches envCtx.symAddr ab 0#64 first xs hBound
            refine bufWitness_intro (F := emp) hReach ?_ ?_
            · change ptsTo first .full (u64ListBytes xs) ⊢ (ptsTo first .full (u64ListBytes xs) ∗ emp) ∗ emp
              sep_perm
            · dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
              change ((ptsTo first .full (u64ListBytes (u64CanonicalSorted xs)) ∗ emp) ∗ emp) ⊢ _
              refine Entails.trans ?_ (sepExists_intro _ (u64CanonicalSorted xs))
              refine pure_sepConj_intro_left ⟨u64CanonicalSorted_perm xs, u64CanonicalSorted_pairwise xs, rfl⟩ ?_
              sep_perm
          · exact Entails.trans (ptsTo_u64List_va_bound first .full xs) (pure_elim fun h => False.elim (hBound h))
        | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim
  · cases v0 with
    | int w0 _ =>
      cases w0 <;> try exact pure_elim False.elim
      cases v1 with
      | int w1 _ =>
        cases w1 <;> try exact pure_elim False.elim
        cases v2 with
        | int w2 _ => cases w2 <;> exact pure_elim False.elim
        | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

/-- ABI-level correctness (`AbiCallOk`) of LLVM 22 `libc++`
    `std::__1::__partial_sort_impl` (`_UseBitsetPartition = false`, 8-byte `uint64_t`-struct,
    full in-place heapsort) under abstract `LinkPlacement`. -/
theorem libcxx_std_partial_sort_impl_u64_nobitset_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdPartialSortU64NoBitsetAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdPartialSortImplU64Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_partial_sort_impl_u64_nobitset_fnSpecAt onExit pl ctx atom xs mcs hMatch hCode)

end

end VerifiedLibraries.Libcxx.SortU64
