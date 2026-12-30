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
import VerifiedLibraries.Libcxx.Generated.StdPartialSortU64Decomp

/-!
# LLVM 22 `libc++` `std::__1::__partial_sort_impl<uint64_t*>` (ProofLib V5 Tier 1)

Proves functional correctness (`FnSpecAt` and `AbiCallOk`) of LLVM 22 `libc++`'s
`std::__1::__partial_sort_impl<uint64_t*>(first, last, last)` (full in-place heapsort:
odd-prefix `make_heap` + `push_heap` + Floyd bottom-up `sort_heap`) on ProofLib V5 Tier 1
(`Mem2RegPlan.empty` + `BufReaches`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Sort
  (siftDownHoleInv_step_le isMaxHeap_shrink siftUpHoleInv_push_last
   suffixSorted_vacuous prefixLeSuffix_vacuous list_drop_set_of_lt bufReaches_bind
   bv64_add_sub_cancel_left bv64_ofNat_add bv64_ofNat_sub bv64_ofNat_eq_iff
   bv64_ofNat_ult bv64_ofNat_slt bv64_ofNat_sle bv64_ofNat_shl1 bv64_ofNat_lshr1
   bv64_ofNat_lshr63_zero bv64_ofNat_ashr1 bv64_ofNat_and1
   bv64_insertBits_1_62 bv64_insertBits_1_63)
open VerifiedLibraries.Libcxx.Generated.StdPartialSortU64Decomp

private abbrev psU64Fn : PromotedFn :=
  promoteFn stdPartialSortU64_l2 Mem2RegPlan.empty

/-! ## Phase 1: `make_heap` (B2..B16 → B17) -/

/-- Final element sift-up (`B13..B16 → B17`) turning a `(n - 1)`-heap into an `n`-heap. -/
private theorem makeHeap_pushLast_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48) (hn2 : 2 ≤ orig.length)
    (xs0 : List (BitVec 64))
    (hPerm0 : xs0.Perm orig) (hHeap0 : IsMaxHeap u64Lt xs0 (orig.length - 1)) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    let hdr : List Val :=
      [ .int .w64 first, .int .w64 last, .int .w64 last,
        .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 (8 * n)),
        .int .w64 (BitVec.ofNat 64 (n - 2)) ]
    BufReaches psU64Fn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm orig ∧ IsMaxHeap u64Lt xs1 n ∧
          out = .jump 17 hdr [] ∧ m' = [.init first .full (u64ListBytes xs1)])
      13 hdr [] [.init first .full (u64ListBytes xs0)] := by
  intro n last hdr
  let Exit : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ xs1 : List (BitVec 64),
      xs1.Perm orig ∧ IsMaxHeap u64Lt xs1 n ∧
      out = .jump 17 hdr [] ∧ m' = [.init first .full (u64ListBytes xs1)]
  have hB16 : ∀ (xs : List (BitVec 64)) (hole : Nat) (v : BitVec 64),
      SiftUpHoleInv u64Lt orig xs n hole v →
      (hole = 0 ∨ ∀ p (hp : p < xs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
        u64Lt xs[p] v = false) →
      BufReaches psU64Fn symAddr ab tls Exit 16
        (hdr ++ [ .int .w64 v, .int .w64 (first + BitVec.ofNat 64 (8 * hole)) ])
        [] [.init first .full (u64ListBytes xs)] := by
    intro xs hole v hInv hStop
    have hLen : xs.length = n := hInv.1
    have hHoleLt : hole < xs.length := by have := hInv.2.1; omega
    buf_enter
    buf_store 0
    · exact bufCell_write_u64List_addr first _ xs rfl hHoleLt v (by omega)
    buf_br
    have hFin := siftUpHoleInv_finish hInv hStop
    exact BufReaches.done 17 hdr [] [.init first .full (u64ListBytes (xs.set hole v))]
      ⟨xs.set hole v, hFin.1, hFin.2, rfl, rfl⟩
  let Inv14 : Nat → List Val → RegEnv → BufMem → Prop := fun hole vs rs m =>
    ∃ (xs : List (BitVec 64)) (v pv : BitVec 64),
      0 < hole ∧ SiftUpHoleInv u64Lt orig xs n hole v ∧
      xs[(hole - 1) / 2]? = some pv ∧ u64Lt pv v = true ∧
      vs = hdr ++ [ .int .w64 (BitVec.ofNat 64 ((hole - 1) / 2)), .int .w64 v,
        .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
        .int .w64 (first + BitVec.ofNat 64 (8 * ((hole - 1) / 2))),
        .int .w64 pv ] ∧
      rs = [] ∧ m = [.init first .full (u64ListBytes xs)]
  have hLoop14 := BufReaches.loop_nat (pfn := psU64Fn) (symAddr := symAddr) (ab := ab) (tls := tls)
    14 Inv14 Exit (fun hole vs rs m ih hInv => by
      rcases hInv with ⟨xs, v, pv, hHolePos, hInvUp, hPv, hLt, rfl, rfl, rfl⟩
      have hLen : xs.length = n := hInvUp.1
      have hHoleLt : hole < xs.length := by have := hInvUp.2.1; omega
      have hParLt : (hole - 1) / 2 < xs.length := by omega
      have hPvEq : pv = xs[(hole - 1) / 2]'hParLt := by
        rw [List.getElem?_eq_getElem hParLt] at hPv; exact (Option.some.inj hPv).symm
      subst hPvEq
      buf_enter; buf_pure
      buf_store 0
      · exact bufCell_write_u64List_addr first _ xs rfl hHoleLt (xs[(hole - 1) / 2]'hParLt) (by omega)
      buf_pure
      have hStep := siftUpHoleInv_step strictWeakOrder_u64 hInvUp hHolePos hLt
      let par := (hole - 1) / 2
      let xs1 := xs.set hole (xs[par]'hParLt)
      buf_branch
      · rename_i hPar0
        have hEq0 : par = 0 := of_decide_eq_true (by
          rw [← bv64_ofNat_eq_iff (by omega : par < 2 ^ 64) (by decide : 0 < 2 ^ 64)]; exact hPar0)
        exact hB16 xs1 par v hStep (Or.inl hEq0)
      · rename_i hParNe
        have hParPos : 0 < par := by
          rw [bv64_ofNat_eq_iff (by omega : par < 2 ^ 64) (by decide : 0 < 2 ^ 64)] at hParNe
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hParNe); omega
        have hPar2Lt : (par - 1) / 2 < xs1.length := by simp [xs1]; omega
        -- B15
        buf_enter; buf_pure
        buf_load 0
        · exact bufCell_read_u64List_addr first _ .full xs1
            (by rw [bv64_ofNat_sub (by omega : 1 ≤ par) (by omega),
              bv64_ofNat_lshr1 (by omega), bv64_ofNat_shl3])
            hPar2Lt (by simp [xs1]; omega)
        buf_pure
        buf_branch
        · rename_i hLt2
          rw [bv64_ult_eq_u64Lt] at hLt2
          refine ih par (by omega) _ [] _ ⟨xs1, v, xs1[(par - 1) / 2]'hPar2Lt, hParPos, hStep,
            List.getElem?_eq_getElem hPar2Lt, hLt2, ?_, rfl, rfl⟩
          simp only [hdr, par, bv64_ofNat_sub (by omega : 1 ≤ par) (by omega : par < 2 ^ 64),
            bv64_ofNat_lshr1 (by omega : par - 1 < 2 ^ 64), bv64_ofNat_shl3]; rfl
        · rename_i hGe2
          rw [bv64_ult_eq_u64Lt] at hGe2
          exact hB16 xs1 par v hStep (Or.inr fun p hp hch => by
            have hpEq : p = (par - 1) / 2 := by omega
            subst p; exact Bool.eq_false_iff.mpr hGe2))
  -- B13 entry
  have hLen0 : xs0.length = n := hPerm0.length_eq
  have hParLt : (n - 2) / 2 < xs0.length := by omega
  have hLastLt : n - 1 < xs0.length := by omega
  buf_enter; buf_pure
  buf_load 0
  · exact bufCell_read_u64List_addr first _ .full xs0 (bv64_add_neg8_of_pos first (by omega)) hLastLt (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_u64List_addr first _ .full xs0
      (by rw [bv64_ofNat_lshr1 (by omega), bv64_ofNat_shl3]) hParLt (by omega)
  buf_pure
  have hInvUp := siftUpHoleInv_push_last hPerm0 hn2 (by omega) hHeap0
  buf_branch
  · rename_i hGe
    rw [bv64_ule_eq_not_u64Lt, Bool.not_eq_true'] at hGe
    have hFin := siftUpHoleInv_finish hInvUp (Or.inr fun p hp hch => by
      have hpEq : p = (n - 2) / 2 := by omega
      subst p; exact hGe)
    rw [List.set_getElem_self] at hFin
    exact BufReaches.done 17 hdr [] [.init first .full (u64ListBytes xs0)]
      ⟨xs0, hFin.1, hFin.2, rfl, rfl⟩
  · rename_i hLt
    have hLt' : u64Lt xs0[(n - 2) / 2] xs0[n - 1] = true := by
      rw [bv64_ule_eq_not_u64Lt] at hLt
      cases h : u64Lt xs0[(n - 2) / 2] xs0[n - 1] <;> simp [h] at hLt ⊢
    refine hLoop14 (n - 1) _ [] _ ⟨xs0, xs0[n - 1], xs0[(n - 2) / 2], by omega, hInvUp,
      by simp [show ((n - 1) - 1) / 2 = (n - 2) / 2 by omega],
      hLt', ?_, rfl, rfl⟩
    simp only [hdr, last, bv64_ofNat_lshr1 (by omega : n - 2 < 2 ^ 64), bv64_ofNat_shl3,
      bv64_add_neg8_of_pos first (by omega : 0 < n), show ((n - 1) - 1) / 2 = (n - 2) / 2 by omega]
    rfl

/-- Inner `make_heap` `sift_down` loop (`B10, B11, B12, B4 → B5`) on odd prefix `[0..m)`. -/
private theorem makeHeap_siftDown_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48)
    (m start hole0 child0 : Nat) (hm3 : 3 ≤ m) (hmOdd : m % 2 = 1) (hmLe : m ≤ orig.length)
    (xs0 : List (BitVec 64)) (v cv0 : BitVec 64)
    (hInv0 : SiftDownHoleInv u64Lt orig xs0 start m hole0 v)
    (hCh0Lt : child0 < m) (hCh0Rel : child0 = 2 * hole0 + 1 ∨ child0 = 2 * hole0 + 2)
    (hCv0 : xs0[child0]? = some cv0)
    (hMax0 : ∀ sib (hsib : sib < xs0.length), sib < m →
      (sib = 2 * hole0 + 1 ∨ sib = 2 * hole0 + 2) → u64Lt cv0 xs0[sib] = false)
    (hGe0 : u64Lt cv0 v = false) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    let halfM := (m - 2) / 2
    let hdr9 : List Val :=
      [ .int .w64 first, .int .w64 last, .int .w64 last,
        .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 (8 * n)),
        .int .w64 (BitVec.ofNat 64 (n - 2)), .int .w64 (BitVec.ofNat 64 m),
        .int .w64 (BitVec.ofNat 64 start), .int .w64 (BitVec.ofNat 64 halfM) ]
    BufReaches psU64Fn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm orig ∧ IsMaxHeapFrom u64Lt xs1 start m ∧
          out = .jump 5 hdr9 [] ∧ m' = [.init first .full (u64ListBytes xs1)])
      10 (hdr9 ++ [ .int .w64 v, .int .w64 (BitVec.ofNat 64 child0),
        .int .w64 (BitVec.ofNat 64 hole0), .int .w64 cv0 ])
      [] [.init first .full (u64ListBytes xs0)] := by
  intro n last halfM hdr9
  let Exit : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ xs1 : List (BitVec 64),
      xs1.Perm orig ∧ IsMaxHeapFrom u64Lt xs1 start m ∧
      out = .jump 5 hdr9 [] ∧ m' = [.init first .full (u64ListBytes xs1)]
  have hB4 : ∀ (xs : List (BitVec 64)) (hole : Nat),
      SiftDownHoleInv u64Lt orig xs start m hole v →
      (∀ c (hc : c < xs.length), c < m → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
        u64Lt v xs[c] = false) →
      BufReaches psU64Fn symAddr ab tls Exit 4
        (hdr9 ++ [ .int .w64 v, .int .w64 (BitVec.ofNat 64 hole) ])
        [] [.init first .full (u64ListBytes xs)] := by
    intro xs hole hInvD hDom
    have hLen : xs.length = n := hInvD.1
    have hHoleLt : hole < xs.length := by have := hInvD.2.2.1; omega
    buf_enter; buf_pure
    buf_store 0
    · exact bufCell_write_u64List_addr first _ xs (by rw [bv64_ofNat_shl3]) hHoleLt v (by omega)
    buf_br
    have hFin := siftDownHoleInv_finish hInvD hDom
    exact BufReaches.done 5 hdr9 [] [.init first .full (u64ListBytes (xs.set hole v))]
      ⟨xs.set hole v, hFin.1, hFin.2, rfl, rfl⟩
  let Inv10 : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs mem =>
    ∃ (xs : List (BitVec 64)) (hole child : Nat) (cv : BitVec 64),
      rem = m - hole ∧ SiftDownHoleInv u64Lt orig xs start m hole v ∧
      child < m ∧ (child = 2 * hole + 1 ∨ child = 2 * hole + 2) ∧
      xs[child]? = some cv ∧
      (∀ sib (hsib : sib < xs.length), sib < m →
        (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) → u64Lt cv xs[sib] = false) ∧
      u64Lt cv v = false ∧
      vs = hdr9 ++ [ .int .w64 v, .int .w64 (BitVec.ofNat 64 child),
        .int .w64 (BitVec.ofNat 64 hole), .int .w64 cv ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  refine BufReaches.loop_nat (pfn := psU64Fn) 10 Inv10 Exit (fun rem vs rs mem ih hInv => by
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
      have hGtHalf : halfM < child := of_decide_eq_true hLeaf
      exact hB4 xs1 child hStep (fun c _ hcm hch => by omega)
    · rename_i hInt
      rw [bv64_ofNat_slt (by omega) (by omega)] at hInt
      have hLeHalf : child ≤ halfM := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hInt); omega
      have hLen1 : xs1.length = n := by simp [xs1, hLen]
      have hL : 2 * child + 1 < xs1.length := by omega
      have hR : 2 * child + 2 < xs1.length := by omega
      -- B11
      buf_enter; buf_pure
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs1
          (by rw [bv64_ofNat_shl4, bv64_addr_add_sixteen]) hR (by omega)
      buf_pure
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs1
          (by rw [bv64_insertBits_1_62 (by omega), bv64_ofNat_shl3]) hL (by omega)
      buf_pure
      let c2 := maxChildIdxU64 (xs1[2 * child + 1]'hL) (xs1[2 * child + 2]'hR) child
      have hIte := maxChildIdxU64_bv64_shl (xs1[2 * child + 1]'hL) (xs1[2 * child + 2]'hR) child
      have hc2Lt : c2 < xs1.length := maxChildIdxU64_lt hR
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs1
          (by rw [hIte, bv64_ofNat_shl3]) hc2Lt (by omega)
      buf_pure
      buf_branch
      · rename_i hGe2
        rw [bv64_ule_eq_not_u64Lt, Bool.not_eq_true'] at hGe2
        refine ih (m - child) (by omega) _ [] _ ⟨xs1, child, c2, xs1[c2]'hc2Lt, rfl, hStep,
          maxChildIdxU64_lt (by omega), maxChildIdxU64_rel _ _ _, List.getElem?_eq_getElem hc2Lt,
          fun sib hsib _ hch => maxChildIdxU64_dominates xs1 hL hR sib hsib hch, hGe2, ?_, rfl, rfl⟩
        simp only [hdr9, hIte]; rfl
      · rename_i hLt2
        rw [bv64_ule_eq_not_u64Lt] at hLt2
        have hLt2' : u64Lt (xs1[c2]'hc2Lt) v = true := by
          cases h : u64Lt (xs1[c2]'hc2Lt) v <;> simp [h] at hLt2 ⊢
        -- B12 -> B4
        buf_enter; buf_br
        exact hB4 xs1 child hStep (fun c hc _ hch => maxChildIdxU64_dom_of_gt xs1 hL hR hLt2' c hc hch))
    (m - hole0) _ [] _ ⟨xs0, hole0, child0, cv0, rfl, hInv0, hCh0Lt, hCh0Rel, hCv0, hMax0, hGe0, rfl, rfl, rfl⟩

/-- Complete `make_heap` (`B2..B16 → B17`) turning `orig` into a max-heap on `[0..n)`. -/
private theorem makeHeap_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48) (hn2 : 2 ≤ orig.length) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    let hdr : List Val :=
      [ .int .w64 first, .int .w64 last, .int .w64 last,
        .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 (8 * n)),
        .int .w64 (BitVec.ofNat 64 (n - 2)) ]
    BufReaches psU64Fn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm orig ∧ IsMaxHeap u64Lt xs1 n ∧
          out = .jump 17 hdr [] ∧ m' = [.init first .full (u64ListBytes xs1)])
      2 hdr [] [.init first .full (u64ListBytes orig)] := by
  intro n last hdr
  let m : Nat := n + n % 2 - 1
  have hmOdd : m % 2 = 1 := by omega
  have hmLeN : m ≤ n := by omega
  have hmGeSub : n - 1 ≤ m := by omega
  have hmExpr : BitVec.ofNat 64 n + (BitVec.ofNat 64 (8 * n) >>> 3 &&& 1#64) - 1#64 =
      BitVec.ofNat 64 m := by
    rw [bv64_ofNat_lshr3 (by omega), show 8 * n / 8 = n by omega, bv64_ofNat_and1,
      bv64_ofNat_add, bv64_ofNat_sub (by omega : 1 ≤ n + n % 2) (by omega)]
  buf_enter; buf_pure
  buf_branch
  · rename_i hLt1
    rw [hmExpr, bv64_ofNat_slt (by omega) (by decide)] at hLt1
    have := of_decide_eq_true hLt1; omega
  · rename_i _
    rw [hmExpr]
    buf_enter; buf_pure
    by_cases hm1 : m = 1
    · rw [hm1]
      have h1 : (BitVec.ofNat 64 1 - 2#64 + (BitVec.ofNat 64 1 - 2#64) >>> 63).sshiftRight 1 = 0#64 := by decide
      rw [h1]
      buf_enter; buf_pure
      buf_branch
      · rename_i _
        buf_enter; buf_pure
        buf_branch
        · rename_i _
          exact makeHeap_pushLast_reaches symAddr ab tls first orig hBound hn2 orig
            (List.Perm.refl orig) (isMaxHeapFrom_vacuous u64Lt orig (by omega))
        · rename_i hF; exact absurd (by decide : (0#64 : BitVec 64).sle 0#64 = true) hF
      · rename_i hF; exact absurd (by decide : (BitVec.ofNat 64 1 == 1#64) = true) hF
    · have hm3 : 3 ≤ m := by omega
      let halfM := (m - 2) / 2
      have hSub : BitVec.ofNat 64 m - 2#64 = BitVec.ofNat 64 (m - 2) := bv64_ofNat_sub (by omega) (by omega)
      have hV8 : (BitVec.ofNat 64 m - 2#64 + (BitVec.ofNat 64 m - 2#64) >>> 63).sshiftRight 1 =
          BitVec.ofNat 64 halfM := by
        rw [hSub, bv64_ofNat_lshr63_zero (by omega), BitVec.add_zero, bv64_ofNat_ashr1 (by omega)]
      have hV6 : (BitVec.ofNat 64 m - 2#64) >>> 1 = BitVec.ofNat 64 halfM := by
        rw [hSub, bv64_ofNat_lshr1 (by omega)]
      rw [hV8, hV6]
      let mk9 (start : Nat) : List Val :=
        hdr ++ [ .int .w64 (BitVec.ofNat 64 m), .int .w64 (BitVec.ofNat 64 start),
          .int .w64 (BitVec.ofNat 64 halfM) ]
      let Exit13 : StepOutcome → BufMem → Prop := fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm orig ∧ IsMaxHeap u64Lt xs1 (n - 1) ∧
          out = .jump 13 hdr [] ∧ m' = [.init first .full (u64ListBytes xs1)]
      let Inv6 : Nat → List Val → RegEnv → BufMem → Prop := fun start vs rs mem =>
        ∃ xs : List (BitVec 64),
          start ≤ halfM ∧ xs.Perm orig ∧ IsMaxHeapFrom u64Lt xs (start + 1) m ∧
          vs = mk9 start ∧ rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
      have hOuter : BufReaches psU64Fn symAddr ab tls Exit13 6 (mk9 halfM) []
          [.init first .full (u64ListBytes orig)] := by
        refine BufReaches.loop_nat (pfn := psU64Fn) 6 Inv6 Exit13 (fun start vs rs mem ih hInv => by
          rcases hInv with ⟨xs, hStLe, hPerm, hHeap, rfl, rfl, rfl⟩
          have hB5 : ∀ xs1 : List (BitVec 64), xs1.Perm orig → IsMaxHeapFrom u64Lt xs1 start m →
              BufReaches psU64Fn symAddr ab tls Exit13 5 (mk9 start) []
                [.init first .full (u64ListBytes xs1)] := by
            intro xs1 hP1 hH1
            buf_enter; buf_pure
            buf_branch
            · rename_i hLe0
              rw [bv64_ofNat_sle (by omega) (by decide)] at hLe0
              have hSt0 : start = 0 := by have := of_decide_eq_true hLe0; omega
              subst hSt0
              exact BufReaches.done 13 hdr [] [.init first .full (u64ListBytes xs1)]
                ⟨xs1, hP1, isMaxHeap_shrink hH1 hmGeSub, rfl, rfl⟩
            · rename_i hGt0
              rw [bv64_ofNat_sle (by omega) (by decide)] at hGt0
              have hPos : 0 < start := by
                have := of_decide_eq_false (Bool.eq_false_iff.mpr hGt0); omega
              refine ih (start - 1) (by omega) _ [] _ ⟨xs1, by omega, hP1, ?_, ?_, rfl, rfl⟩
              · simpa [Nat.sub_add_cancel hPos] using hH1
              · simp only [mk9, hdr, bv64_ofNat_sub hPos (by omega : start < 2 ^ 64)]; rfl
          -- B6 -> B7 -> B8
          buf_enter; buf_pure
          buf_branch
          · rename_i hEq1
            rw [bv64_ofNat_eq_iff (by omega) (by decide)] at hEq1
            have := of_decide_eq_true hEq1; omega
          · rename_i _
            buf_enter; buf_pure
            buf_branch
            · rename_i hGt
              rw [bv64_ofNat_ult (by omega) (by omega)] at hGt
              have := of_decide_eq_true hGt; omega
            · rename_i _
              have hLen : xs.length = n := hPerm.length_eq
              have hS : start < xs.length := by omega
              have hL : 2 * start + 1 < xs.length := by omega
              have hR : 2 * start + 2 < xs.length := by omega
              buf_enter; buf_pure
              buf_load 0
              · exact bufCell_read_u64List_addr first _ .full xs
                  (by rw [bv64_ofNat_shl4, bv64_addr_add_sixteen]) hR (by omega)
              buf_pure
              buf_load 0
              · exact bufCell_read_u64List_addr first _ .full xs
                  (by rw [bv64_insertBits_1_62 (by omega), bv64_ofNat_shl3]) hL (by omega)
              buf_pure
              buf_load 0
              · exact bufCell_read_u64List_addr first _ .full xs (by rw [bv64_ofNat_shl3]) hS (by omega)
              buf_pure
              let c := maxChildIdxU64 (xs[2 * start + 1]'hL) (xs[2 * start + 2]'hR) start
              have hIte := maxChildIdxU64_bv64_shl (xs[2 * start + 1]'hL) (xs[2 * start + 2]'hR) start
              have hcLt : c < xs.length := maxChildIdxU64_lt hR
              buf_load 0
              · exact bufCell_read_u64List_addr first _ .full xs (by rw [hIte, bv64_ofNat_shl3]) hcLt (by omega)
              buf_pure
              have hInvInit := siftDownHoleInv_init hPerm (by omega : start < m) (by omega) hHeap
              buf_branch
              · rename_i hLt
                rw [bv64_ult_eq_u64Lt] at hLt
                have hFin := siftDownHoleInv_finish hInvInit
                  (fun ch hch _ hrel => maxChildIdxU64_dom_of_gt xs hL hR hLt ch hch hrel)
                rw [List.set_getElem_self] at hFin
                exact hB5 xs hFin.1 hFin.2
              · rename_i hGe
                rw [bv64_ult_eq_u64Lt] at hGe
                have hGe' : u64Lt (xs[c]'hcLt) (xs[start]'hS) = false := Bool.eq_false_iff.mpr hGe
                -- B9 -> B10..B4 -> B5
                buf_enter; buf_pure
                rw [hIte]
                refine bufReaches_bind
                  (makeHeap_siftDown_reaches symAddr ab tls first orig hBound m start start c
                    hm3 hmOdd hmLeN xs (xs[start]'hS) (xs[c]'hcLt) hInvInit
                    (maxChildIdxU64_lt (by omega)) (maxChildIdxU64_rel _ _ _) (List.getElem?_eq_getElem hcLt)
                    (fun sib hsib _ hrel => maxChildIdxU64_dominates xs hL hR sib hsib hrel) hGe')
                  (fun _ _ _ h => by rcases h with ⟨_, _, _, hOut, _⟩; cases hOut)
                  (fun nb nvs nrs m₁ h => by
                    rcases h with ⟨xs1, hP1, hH1, hOut, rfl⟩
                    injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
                    exact hB5 xs1 hP1 hH1))
          halfM _ [] _ ⟨orig, Nat.le_refl _, List.Perm.refl orig,
            isMaxHeapFrom_vacuous u64Lt orig (by omega), rfl, rfl, rfl⟩
      refine bufReaches_bind hOuter
        (fun _ _ _ h => by rcases h with ⟨_, _, _, hOut, _⟩; cases hOut)
        (fun nb nvs nrs m₁ h => by
          rcases h with ⟨xs1, hP1, hH1, hOut, rfl⟩
          injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
          exact makeHeap_pushLast_reaches symAddr ab tls first orig hBound hn2 xs1 hP1 hH1)

/-! ## Phase 2: Floyd Bottom-Up `sort_heap` (B32..B47 → ret) -/

/-- Floyd downward pass (`B40, B38, B41, B39 → B42`) pushing the root hole to a leaf `0 < hole < len`. -/
private theorem floyd_down_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first retVal : BitVec 64) (xs0 : List (BitVec 64))
    (hBound : 8 * xs0.length ≤ 2 ^ 48)
    (len : Nat) (hlen2 : 2 ≤ len) (hlenLe : len ≤ xs0.length)
    (hHeap0 : IsMaxHeap u64Lt xs0 len) :
    let top := xs0[0]'(by omega)
    let endPtr := first + BitVec.ofNat 64 (8 * len)
    let halfLen := (len - 2) / 2
    BufReaches psU64Fn symAddr ab tls
      (fun out m' =>
        ∃ (xs1 : List (BitVec 64)) (hole : Nat),
          0 < hole ∧ hole < len ∧ len ≤ 2 * hole + 1 ∧ FloydPopInvU64 xs0 xs1 len hole ∧
          out = .jump 42
            [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
              .int .w64 top, .int .w64 retVal ] [] ∧
          m' = [.init first .full (u64ListBytes xs1)])
      40
      [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 top, .int .w64 retVal,
        .int .w64 (BitVec.ofNat 64 halfLen), .int .w64 first, .int .w64 0#64 ]
      [] [.init first .full (u64ListBytes xs0)] := by
  intro top endPtr halfLen
  let Exit42 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (xs1 : List (BitVec 64)) (hole : Nat),
      0 < hole ∧ hole < len ∧ len ≤ 2 * hole + 1 ∧ FloydPopInvU64 xs0 xs1 len hole ∧
      out = .jump 42
        [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
          .int .w64 top, .int .w64 retVal ] [] ∧
      m' = [.init first .full (u64ListBytes xs1)]
  let Inv40 : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs mem =>
    ∃ (xs : List (BitVec 64)) (hole : Nat),
      rem = len - hole ∧ hole ≤ halfLen ∧ FloydPopInvU64 xs0 xs len hole ∧
      vs = [ .int .w64 first, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 top, .int .w64 retVal,
        .int .w64 (BitVec.ofNat 64 halfLen),
        .int .w64 (first + BitVec.ofNat 64 (8 * hole)), .int .w64 (BitVec.ofNat 64 hole) ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  refine BufReaches.loop_nat (pfn := psU64Fn) 40 Inv40 Exit42 (fun rem vs rs mem ih hInv => by
    rcases hInv with ⟨xs, hole, rfl, hHoleHalf, hFInv, rfl, rfl, rfl⟩
    have hLen : xs.length = xs0.length := hFInv.1
    have hHoleLt : hole < xs.length := by omega
    have hL : 2 * hole + 1 < xs.length := by omega
    have hB39 : ∀ (child : Nat) (hChLt : child < len)
        (hChRel : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
        (hMax : ∀ sib (hsib : sib < xs.length), sib < len →
          (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
          u64Lt (xs[child]'(by omega)) xs[sib] = false),
        BufReaches psU64Fn symAddr ab tls Exit42 39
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
        exact BufReaches.done 42 _ [] _
          ⟨xs.set hole (xs[child]'(by omega)), child, by omega, hChLt, by omega, hStep, rfl, rfl⟩
      · rename_i hInt
        rw [bv64_ofNat_slt (by omega) (by omega)] at hInt
        have hLeHalf : child ≤ halfLen := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hInt); omega
        exact ih (len - child) (by omega) _ [] _
          ⟨xs.set hole (xs[child]'(by omega)), child, rfl, hLeHalf, hStep, rfl, rfl, rfl⟩
    -- B40
    have hV5 : (BitVec.ofNat 64 hole <<< 1) + 2#64 = BitVec.ofNat 64 (2 * hole + 2) := by
      rw [bv64_ofNat_shl1]; change BitVec.ofNat 64 (2 * hole) + BitVec.ofNat 64 2 = _; rw [bv64_ofNat_add]
    have hV3 : bvInsertBits 1 63 1#64 (BitVec.ofNat 64 hole) = BitVec.ofNat 64 (2 * hole + 1) :=
      bv64_insertBits_1_63 (by omega)
    have hV8 : first + BitVec.ofNat 64 (8 * hole) + (BitVec.ofNat 64 hole <<< 3) + 8#64 =
        first + BitVec.ofNat 64 (8 * (2 * hole + 1)) := by
      rw [bv64_ofNat_shl3]; exact bv64_addr_add_eight_mul_add_eight first hole
    buf_enter; buf_pure
    buf_branch
    · -- 2*hole + 2 < len -> B38 (two children)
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
      exact hB39 (maxChildIdxU64 (xs[2 * hole + 1]'hL) (xs[2 * hole + 2]'hR) hole)
        (maxChildIdxU64_lt hR_len) (maxChildIdxU64_rel _ _ _)
        (fun sib hsib _ hch => maxChildIdxU64_dominates xs hL hR sib hsib hch)
    · -- 2*hole + 2 >= len -> B41 (only left child 2*hole + 1 = len - 1)
      rename_i hOnlyL
      rw [hV5, bv64_ofNat_slt (by omega) (by omega)] at hOnlyL
      have hGeLen : len ≤ 2 * hole + 2 := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hOnlyL); omega
      buf_enter
      buf_load 0
      · exact bufCell_read_u64List_addr first _ .full xs hV8 hL (by omega)
      buf_pure
      rw [hV8, hV3]
      exact hB39 (2 * hole + 1) (by omega) (Or.inl rfl) (fun sib hsib hSlen hch => by
        have hEq : sib = 2 * hole + 1 := by omega
        subst sib; exact strictWeakOrder_u64.irrefl _))
    len _ [] _ ⟨xs0, 0, by omega, by omega, floydPopInvU64_init hlen2 hlenLe hHeap0,
      by simp only [Nat.mul_zero, BitVec.add_zero], rfl, rfl⟩

/-- `sort_heap` bottom-up sift-up loop (`B45, B46, B47 → B36`) on `[0..len - 1)`. -/
private theorem sortHeap_siftUp_reaches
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
    BufReaches psU64Fn symAddr ab tls
      (fun out m' =>
        ∃ xs1 : List (BitVec 64),
          xs1.Perm xs0 ∧ IsMaxHeap u64Lt xs1 (len - 1) ∧
          SuffixSorted u64Lt xs1 (len - 1) ∧ PrefixLeSuffix u64Lt xs1 (len - 1) ∧
          out = .jump 36
            [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
              .int .w64 retVal ] [] ∧
          m' = [.init first .full (u64ListBytes xs1)])
      45
      [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (first + BitVec.ofNat 64 (8 * hole0)),
        .int .w64 (BitVec.ofNat 64 par0), .int .w64 retVal,
        .int .w64 v,
        .int .w64 (first + BitVec.ofNat 64 (8 * par0)),
        .int .w64 pv0 ]
      [] [.init first .full (u64ListBytes zs0)] := by
  intro lastHeapPtr par0
  let Exit36 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ xs1 : List (BitVec 64),
      xs1.Perm xs0 ∧ IsMaxHeap u64Lt xs1 (len - 1) ∧
      SuffixSorted u64Lt xs1 (len - 1) ∧ PrefixLeSuffix u64Lt xs1 (len - 1) ∧
      out = .jump 36
        [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 retVal ] [] ∧
      m' = [.init first .full (u64ListBytes xs1)]
  have hB47 : ∀ (zs : List (BitVec 64)) (hole : Nat),
      SiftUpHoleInv u64Lt ys zs (len - 1) hole v →
      zs.drop (len - 1) = ys.drop (len - 1) →
      (hole = 0 ∨ ∀ p (hp : p < zs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
        u64Lt zs[p] v = false) →
      BufReaches psU64Fn symAddr ab tls Exit36 47
        [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
          .int .w64 retVal, .int .w64 v ]
        [] [.init first .full (u64ListBytes zs)] := by
    intro zs hole hInvU hDrop hStop
    have hLen : zs.length = xs0.length := hInvU.1.trans hYsPerm.length_eq
    have hHoleLt : hole < zs.length := by have := hInvU.2.1; omega
    buf_enter
    buf_store 0
    · exact bufCell_write_u64List_addr first _ zs rfl hHoleLt v (by omega)
    buf_br
    have hFin := siftUp_pop_finish_u64 hlen2 hHeap0 hSuf0 hPl0 hYsPerm hYsDrop hlenLe hYsLast hInvU hDrop hStop
    exact BufReaches.done 36 _ [] _ ⟨zs.set hole v, hFin.1, hFin.2.1, hFin.2.2.1, hFin.2.2.2, rfl, rfl⟩
  let Inv45 : Nat → List Val → RegEnv → BufMem → Prop := fun hole vs rs mem =>
    ∃ (zs : List (BitVec 64)) (pv : BitVec 64),
      0 < hole ∧ SiftUpHoleInv u64Lt ys zs (len - 1) hole v ∧
      zs.drop (len - 1) = ys.drop (len - 1) ∧
      zs[(hole - 1) / 2]? = some pv ∧ u64Lt pv v = true ∧
      vs = [ .int .w64 first, .int .w64 lastHeapPtr, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (first + BitVec.ofNat 64 (8 * hole)),
        .int .w64 (BitVec.ofNat 64 ((hole - 1) / 2)), .int .w64 retVal,
        .int .w64 v,
        .int .w64 (first + BitVec.ofNat 64 (8 * ((hole - 1) / 2))),
        .int .w64 pv ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes zs)]
  refine BufReaches.loop_nat (pfn := psU64Fn) 45 Inv45 Exit36 (fun hole vs rs mem ih hInv => by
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
      exact hB47 zs1 par hStep hDrop1 (Or.inl hEq0)
    · rename_i hParNe
      have hParPos : 0 < par := by
        rw [bv64_ofNat_eq_iff (by omega : par < 2 ^ 64) (by decide : 0 < 2 ^ 64)] at hParNe
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hParNe); omega
      have hPar2Lt : (par - 1) / 2 < zs1.length := by simp [zs1]; omega
      -- B46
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
        exact hB47 zs1 par hStep hDrop1 (Or.inr fun p hp hch => by
          have hpEq : p = (par - 1) / 2 := by omega
          subst p; exact Bool.eq_false_iff.mpr hGe2))
    hole0 _ [] _ ⟨zs0, pv0, hHolePos, hInv0, hDrop0, hPv0, hLt0, rfl, rfl, rfl⟩

/-- Outer `sort_heap` loop (`B37..B47, B33, B34 → ret`) sorting a max-heap in place. -/
private theorem sortHeap_loop_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig xsInit : List (BitVec 64))
    (hBound : 8 * orig.length ≤ 2 ^ 48) (hn2 : 2 ≤ orig.length)
    (hPermInit : xsInit.Perm orig) (hHeapInit : IsMaxHeap u64Lt xsInit orig.length) :
    let n := orig.length
    let last := first + BitVec.ofNat 64 (8 * n)
    BufReaches psU64Fn symAddr ab tls
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 last] nrs) ∧
        m' = [.init first .full (u64ListBytes (u64CanonicalSorted orig))])
      37 [ .int .w64 first, .int .w64 last, .int .w64 (BitVec.ofNat 64 n), .int .w64 last ]
      [] [.init first .full (u64ListBytes xsInit)] := by
  intro n last
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 last] nrs) ∧
    m' = [.init first .full (u64ListBytes (u64CanonicalSorted orig))]
  let Inv37 : Nat → List Val → RegEnv → BufMem → Prop := fun len vs rs mem =>
    ∃ xs : List (BitVec 64),
      2 ≤ len ∧ len ≤ n ∧ xs.Perm orig ∧ IsMaxHeap u64Lt xs len ∧
      SuffixSorted u64Lt xs len ∧ PrefixLeSuffix u64Lt xs len ∧
      vs = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * len)),
        .int .w64 (BitVec.ofNat 64 len), .int .w64 last ] ∧
      rs = [] ∧ mem = [.init first .full (u64ListBytes xs)]
  refine BufReaches.loop_nat (pfn := psU64Fn) 37 Inv37 Stop (fun len vs rs mem ih hInv => by
    rcases hInv with ⟨xs0, hlen2, hlenLe, hPerm0, hHeap0, hSuf0, hPl0, rfl, rfl, rfl⟩
    have hLen0 : xs0.length = n := hPerm0.length_eq
    have h0Lt : 0 < xs0.length := by omega
    have hB36 : ∀ xsNext : List (BitVec 64),
        xsNext.Perm xs0 → IsMaxHeap u64Lt xsNext (len - 1) →
        SuffixSorted u64Lt xsNext (len - 1) → PrefixLeSuffix u64Lt xsNext (len - 1) →
        BufReaches psU64Fn symAddr ab tls Stop 36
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
        -- B33 -> B34 -> ret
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
    -- B37 -> B40
    buf_enter; buf_pure
    buf_load 0
    · exact bufCell_read_u64List_addr first _ .full xs0
        (by simp only [Nat.mul_zero, BitVec.add_zero]) h0Lt (by omega)
    buf_pure
    rw [bv64_ofNat_sub hlen2 (by omega), bv64_ofNat_lshr1 (by omega)]
    refine bufReaches_bind
      (floyd_down_reaches symAddr ab tls first last xs0 (by omega) len hlen2 (by omega) hHeap0)
      (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, hOut, _⟩; cases hOut)
      (fun nb nvs nrs m₁ h => by
        rcases h with ⟨xs1, hole, hHolePos, hHoleLt, hLeaf, hFInv, hOut, rfl⟩
        injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
        have hLen1 : xs1.length = n := hFInv.1.trans hLen0
        -- B42
        buf_enter; buf_pure
        rw [bv64_eight_mul_sub_eight first (by omega : 0 < len)]
        buf_branch
        · -- hole = len - 1 -> B35 -> B36
          rename_i hAtEnd
          rw [bv64_add_eight_mul_eq_iff first (by omega) (by omega)] at hAtEnd
          have hHoleEnd : hole = len - 1 := of_decide_eq_true hAtEnd
          subst hHoleEnd
          buf_enter
          buf_store 0
          · exact bufCell_write_u64List_addr first _ xs1 rfl (by omega) (xs0[0]'h0Lt) (by omega)
          buf_br
          have hFin := floydPopInvU64_leaf_at_end hlen2 hHeap0 hSuf0 hPl0 hFInv
          exact hB36 _ hFin.1 hFin.2.1 hFin.2.2.1 hFin.2.2.2
        · -- hole < len - 1 -> B43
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
            -- B44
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
              exact hB36 ys hFin.1 hFin.2.1 hFin.2.2.1 hFin.2.2.2
            · rename_i hLt
              rw [bv64_ule_eq_not_u64Lt, hYsHole] at hLt
              have hLt' : u64Lt (ys[(hole - 1) / 2]'hParLt) v = true := by
                cases h : u64Lt (ys[(hole - 1) / 2]'hParLt) v <;> simp [h] at hLt ⊢
              rw [hYsHole, bv64_ofNat_lshr1 (by omega), bv64_ofNat_shl3]
              refine bufReaches_bind
                (sortHeap_siftUp_reaches symAddr ab tls first last xs0 ys (by omega) len hole
                  hlen2 (by omega) hHeap0 hSuf0 hPl0 hLeafLt.1 hLeafLt.2.1 hLeafLt.2.2.1
                  ys v (ys[(hole - 1) / 2]'hParLt) hHolePos hLeafLt.2.2.2 rfl
                  (List.getElem?_eq_getElem hParLt) hLt')
                (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, hOut, _⟩; cases hOut)
                (fun nb nvs nrs m₂ h => by
                  rcases h with ⟨xs2, hP2, hH2, hS2, hPl2, hOut, rfl⟩
                  injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
                  exact hB36 xs2 hP2 hH2 hS2 hPl2)))
    n _ [] _ ⟨xsInit, hn2, Nat.le_refl _, hPermInit, hHeapInit,
      by simpa [hPermInit.length_eq] using suffixSorted_vacuous u64Lt xsInit,
      by simpa [hPermInit.length_eq] using prefixLeSuffix_vacuous u64Lt xsInit, rfl, rfl, rfl⟩

/-! ## Phase 3: Full Entry `BufReaches` (B0, B1, B17, B32 → ret) & Machine Exports -/

private theorem partialSortU64_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (xs : List (BitVec 64))
    (hBound : 8 * xs.length ≤ 2 ^ 48) :
    let last := first + BitVec.ofNat 64 (8 * xs.length)
    BufReaches psU64Fn symAddr ab tls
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
  · -- first == last -> n = 0 -> B34 -> ret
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
    · -- n < 2 -> n = 1 -> B17 -> B32 -> B33 -> B34 -> ret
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
      -- B17 (last == last = true) -> B32 (1 >=s 2 = false) -> B33 -> B34 -> ret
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
    · -- n >= 2 -> B2 (makeHeap) -> B17 -> B32 -> B37 (sortHeap)
      rename_i hGe2
      rw [bv64_ofNat_slt (by omega) (by decide)] at hGe2
      have hn2 : 2 ≤ n := by have := of_decide_eq_false (Bool.eq_false_iff.mpr hGe2); omega
      rw [bv64_ofNat_sub hn2 (by omega)]
      refine bufReaches_bind (makeHeap_reaches symAddr ab tls first xs hBound hn2)
        (fun _ _ _ h => by rcases h with ⟨_, _, _, hOut, _⟩; cases hOut)
        (fun nb nvs nrs m₁ h => by
          rcases h with ⟨xs1, hPerm1, hHeap1, hOut, rfl⟩
          injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
          -- B17 -> B32 -> B37
          buf_enter; buf_pure
          buf_branch
          · rename_i _
            buf_enter; buf_pure
            buf_branch
            · rename_i _
              exact sortHeap_loop_reaches symAddr ab tls first xs xs1 hBound hn2 hPerm1 hHeap1
            · rename_i hLt2
              rw [bv64_ofNat_sle (by decide) (by omega)] at hLt2
              exact absurd (decide_eq_true hn2) hLt2
          · rename_i hNeLast; exact absurd (beq_self_eq_true last) hNeLast)

public section

/-- Functional correctness (`FnSpecAt`) of LLVM 22 `libc++`
    `std::__1::__partial_sort_impl<uint64_t*>(first, last, last)` (full in-place heapsort)
    under abstract `LinkPlacement`. -/
theorem libcxx_std_partial_sort_impl_u64_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdPartialSortU64Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdPartialSortImplU64Spec xs mcs) := by
  have hM : atom.bytes = stdPartialSortU64CanonAtom.bytes ∧
      atom.relocs = [] ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isStdPartialSortU64Atom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortU64IdMap1 canonStdPartialSortU64Id atom.id) id
  have hCanonId : stdPartialSortU64CanonAtom.id = canonStdPartialSortU64Id := rfl
  have hCanonRel : stdPartialSortU64CanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdPartialSortU64CanonAtom.id = pl.atomAddr atom.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortU64IdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdPartialSortU64CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_u64_leaf_match rfl hCanonRel hM.2.2 hM.1 hM.2.1)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdPartialSortU64CanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs hCanonRel)
  let envCtx : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => 0#64) (arm64CallConvTableOf [(0, stdPartialSortU64_cc)])
  have hLower := stdPartialSortU64_lowerSound onExit pl' ctx envCtx hCodeCanon hVenCanon
  rw [hAddr] at hLower
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr
    (ccId := 0) (nArgs := 3) (nRets := 1) (sn := mcs) (stackNeed := 0)
    (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty stdPartialSortU64_l2) rfl rfl (Nat.zero_le mcs) hLower ?_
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
          · have hReach := partialSortU64_bufReaches envCtx.symAddr ab 0#64 first xs hBound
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
    `std::__1::__partial_sort_impl<uint64_t*>(first, last, last)` under abstract `LinkPlacement`. -/
theorem libcxx_std_partial_sort_impl_u64_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdPartialSortU64Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdPartialSortImplU64Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_partial_sort_impl_u64_fnSpecAt onExit pl ctx atom xs mcs hMatch hCode)

end

end VerifiedLibraries.Libcxx.SortU64
