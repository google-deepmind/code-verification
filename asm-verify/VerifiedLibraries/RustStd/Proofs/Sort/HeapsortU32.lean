/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.HeapsortU32Decomp

/-!
# ProofLib V5 Verification of Rust 1.98.1 `heapsort<u32>`

Verifies `core::slice::sort::unstable::heapsort::heapsort` on ascending `u32`
(`41` insns, `0` calls, `0` stack allocas) via ProofLib V5 Tier 1 (`BufReaches` with
`Mem2RegPlan.empty`), exporting canonical `FnSpecAt`, placement-generic `FnSpecAt`, and
`AbiCallOk` theorems.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.HeapsortU32Decomp

/-! ## 1. Pure & Tier-1 Helpers -/

private def heapsortU32Plan : Mem2RegPlan := Mem2RegPlan.empty

private theorem heapsortU32Plan_ok : checkMem2Reg heapsortU32_l2 heapsortU32Plan = true :=
  checkMem2Reg_empty heapsortU32_l2

private theorem bufReaches_bind
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv}
    {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m', Stop₁ (.ret vals nrs) m' → Stop₂ (.ret vals nrs) m')
    (hJump : ∀ nb nvs nrs m', Stop₁ (.jump nb nvs nrs) m' →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m') :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done b vs rs m h => exact hJump b vs rs m h
  | stepMid b vs rs m Mid hStep hR _ ih =>
    exact .stepMid b vs rs m Mid hStep (fun vals nrs m₁ hm => hRet vals nrs m₁ (hR vals nrs m₁ hm)) ih

private theorem bvInsertBits_1_62_one {i : Nat} (hi : i < 2 ^ 62) :
    bvInsertBits 1 62 1#64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (2 * i + 1) := by
  have h := bv64_bfi_two_mul_add_one hi
  simpa [bvInsertBits, BitVec.allOnes] using h

private theorem listSwap_eq_set_set {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (xs.set i xs[j]).set j xs[i] = listSwap xs i j := by
  unfold listSwap
  simp [hi, hj]

private theorem listSwap_preserves_bound {α : Type} {key : α → Nat} {xs : List α}
    {a b end_ : Nat} (ha : a < end_) (hb : b < end_) (hend : end_ ≤ xs.length)
    (hbound : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      i < end_ → end_ ≤ j → key xs[i] ≤ key xs[j]) :
    ∀ i j (hi : i < (listSwap xs a b).length) (hj : j < (listSwap xs a b).length),
      i < end_ → end_ ≤ j → key (listSwap xs a b)[i] ≤ key (listSwap xs a b)[j] := by
  intro i j hi hj hi_lt hj_ge
  have hlen : (listSwap xs a b).length = xs.length := listSwap_length xs a b
  have hi' : i < xs.length := by omega
  have hj' : j < xs.length := by omega
  have hgi := listSwap_getElem xs (i := a) (j := b) (k := i) (by omega) (by omega) hi'
  have hgj := listSwap_getElem xs (i := a) (j := b) (k := j) (by omega) (by omega) hj'
  rw [hgi, hgj]
  have hjb : j ≠ b := by omega
  have hja : j ≠ a := by omega
  simp only [hjb, hja, ↓reduceIte]
  split
  · exact hbound a j (by omega) hj' ha hj_ge
  · split
    · exact hbound b j (by omega) hj' hb hj_ge
    · exact hbound i j hi' hj' hi_lt hj_ge

/-! ## 2. Inner Sift-Down Loop (Blocks 7–11) -/

private theorem heapsortU32_blk10
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs : List (BitVec 32)) (k start root child end_ : Nat)
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48)
    (hend : end_ ≤ xs.length) (hch_lt : child < end_)
    (hch : child = 2 * root + 1 ∨ child = 2 * root + 2)
    (hSift : SiftDownInv BitVec.toNat xs root start end_)
    (hMax : (∀ h1 : 2 * root + 1 < end_, (xs[2 * root + 1]'(by omega)).toNat ≤ (xs[child]'(by omega)).toNat) ∧
            (∀ h2 : 2 * root + 2 < end_, (xs[2 * root + 2]'(by omega)).toNat ≤ (xs[child]'(by omega)).toNat))
    (hSuf : SortedByKey BitVec.toNat (xs.drop end_))
    (hBound : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      i < end_ → end_ ≤ j → xs[i].toNat ≤ xs[j].toNat)
    (ih : ∀ (xs' : List (BitVec 32)),
      xs'.length = xs.length →
      2 * child + 1 < end_ →
      SiftDownInv BitVec.toNat xs' child start end_ →
      SortedByKey BitVec.toNat (xs'.drop end_) →
      (∀ i j (hi : i < xs'.length) (hj : j < xs'.length),
        i < end_ → end_ ≤ j → xs'[i].toNat ≤ xs'[j].toNat) →
      ∃ ys : List (BitVec 32),
        ys.Perm xs' ∧
        IsMaxHeapFrom BitVec.toNat ys start end_ ∧
        SortedByKey BitVec.toNat (ys.drop end_) ∧
        (∀ i j (hi : i < ys.length) (hj : j < ys.length),
          i < end_ → end_ ≤ j → ys[i].toNat ≤ ys[j].toNat) ∧
        BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
          (fun out m' => out = .jump 2 [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs.length), Val.int .w64 (BitVec.ofNat 64 k)] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes ys)])
          7
          [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs.length), Val.int .w64 (BitVec.ofNat 64 k),
           Val.int .w64 (BitVec.ofNat 64 child), Val.int .w64 (BitVec.ofNat 64 end_),
           Val.int .w64 (BitVec.ofNat 64 (2 * child + 1)), Val.int .w64 (BitVec.ofNat 64 (2 * child))]
          [] [BufCell.init ptr .full (u32ListBytes xs')]) :
    ∃ ys : List (BitVec 32),
      ys.Perm xs ∧
      IsMaxHeapFrom BitVec.toNat ys start end_ ∧
      SortedByKey BitVec.toNat (ys.drop end_) ∧
      (∀ i j (hi : i < ys.length) (hj : j < ys.length),
        i < end_ → end_ ≤ j → ys[i].toNat ≤ ys[j].toNat) ∧
      BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
        (fun out m' => out = .jump 2 [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs.length), Val.int .w64 (BitVec.ofNat 64 k)] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes ys)])
        10
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs.length), Val.int .w64 (BitVec.ofNat 64 k),
         Val.int .w64 (BitVec.ofNat 64 root), Val.int .w64 (BitVec.ofNat 64 end_),
         Val.int .w64 (BitVec.ofNat 64 child)]
        [] [BufCell.init ptr .full (u32ListBytes xs)] := by
  have hRootLt : root < xs.length := by rcases hch with rfl | rfl <;> omega
  have hChildLt : child < xs.length := by omega
  by_cases hGe : xs[child].toNat ≤ xs[root].toNat
  · refine ⟨xs, List.Perm.refl _, ?_, hSuf, hBound, ?_⟩
    · exact siftDown_stop_ge hSift hChildLt ⟨fun h1 _ => hMax.1 h1, fun h2 _ => hMax.2 h2⟩ (fun _ => hGe)
    · buf_enter; buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) hRootLt (by omega)
      buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) hChildLt (by omega)
      buf_steps
      have hCond : xs[child].ule xs[root] = true := by
        simp only [BitVec.ule, decide_eq_true_eq]; exact hGe
      simp only [hCond, ↓reduceIte]
      exact .done _ _ _ _ ⟨rfl, rfl⟩
  · have hLt : xs[root].toNat < xs[child].toNat := by omega
    let xs1 := listSwap xs root child
    have hxs1_eq : (xs.set root xs[child]).set child xs[root] = xs1 := listSwap_eq_set_set xs hRootLt hChildLt
    have hxs1_len : xs1.length = xs.length := listSwap_length xs root child
    have hxs1_perm : xs1.Perm xs := listSwap_perm xs root child
    have hSift1 : SiftDownInv BitVec.toNat xs1 child start end_ :=
      siftDown_step hSift hend hch_lt hch hMax hLt
    have hPres := listSwap_preserves_suffix (xs := xs) (a := root) (b := child) (end_ := end_) (by rcases hch with rfl | rfl <;> omega) hch_lt hend
    have hSuf1 : SortedByKey BitVec.toNat (xs1.drop end_) := by rw [show xs1 = listSwap xs root child from rfl, hPres.1]; exact hSuf
    have hBound1 := listSwap_preserves_bound (key := BitVec.toNat) (a := root) (b := child) (by rcases hch with rfl | rfl <;> omega) hch_lt hend hBound
    by_cases hNext : 2 * child + 1 < end_
    · obtain ⟨ys, hPermY, hHeapY, hSufY, hBoundY, hReachY⟩ := ih xs1 hxs1_len hNext hSift1 hSuf1 hBound1
      refine ⟨ys, hPermY.trans hxs1_perm, hHeapY, hSufY, hBoundY, ?_⟩
      buf_enter; buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) hRootLt (by omega)
      buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) hChildLt (by omega)
      buf_steps
      have hCond : xs[child].ule xs[root] = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not]; omega
      rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_steps
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ xs xs[child] (by rw [bv64_ofNat_shl2 (by omega)]) hRootLt (by omega)
      buf_steps
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ (xs.set root xs[child]) xs[root] (by rw [bv64_ofNat_shl2 (by omega)]) (by simp [hChildLt]) (by simp; omega)
      buf_steps
      rw [hxs1_eq, bvInsertBits_1_62_one (by omega), bv64_ofNat_shl1 (by omega)]
      have hUlt : (BitVec.ofNat 64 (2 * child + 1)).ult (BitVec.ofNat 64 end_) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hNext
      simp only [hUlt, ↓reduceIte]
      exact hReachY
    · refine ⟨xs1, hxs1_perm, siftDown_stop_leaf hSift1 (by omega), hSuf1, hBound1, ?_⟩
      buf_enter; buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) hRootLt (by omega)
      buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) hChildLt (by omega)
      buf_steps
      have hCond : xs[child].ule xs[root] = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not]; omega
      rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_steps
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ xs xs[child] (by rw [bv64_ofNat_shl2 (by omega)]) hRootLt (by omega)
      buf_steps
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ (xs.set root xs[child]) xs[root] (by rw [bv64_ofNat_shl2 (by omega)]) (by simp [hChildLt]) (by simp; omega)
      buf_steps
      rw [hxs1_eq, bvInsertBits_1_62_one (by omega)]
      have hUlt : (BitVec.ofNat 64 (2 * child + 1)).ult (BitVec.ofNat 64 end_) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hUlt]; simp only [Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_pure
      exact .done _ _ _ _ ⟨rfl, rfl⟩

private theorem heapsortU32_inner
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (n k start end_ : Nat)
    (hLen : n < 2 ^ 60) (hVa : 4 * n ≤ 2 ^ 48) (hend : end_ ≤ n) :
    ∀ (d : Nat) (root : Nat) (xs : List (BitVec 32)),
      end_ - root ≤ d →
      xs.length = n →
      2 * root + 1 < end_ →
      SiftDownInv BitVec.toNat xs root start end_ →
      SortedByKey BitVec.toNat (xs.drop end_) →
      (∀ i j (hi : i < xs.length) (hj : j < xs.length),
        i < end_ → end_ ≤ j → xs[i].toNat ≤ xs[j].toNat) →
      ∃ ys : List (BitVec 32),
        ys.Perm xs ∧
        IsMaxHeapFrom BitVec.toNat ys start end_ ∧
        SortedByKey BitVec.toNat (ys.drop end_) ∧
        (∀ i j (hi : i < ys.length) (hj : j < ys.length),
          i < end_ → end_ ≤ j → ys[i].toNat ≤ ys[j].toNat) ∧
        BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
          (fun out m' => out = .jump 2 [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (BitVec.ofNat 64 k)] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes ys)])
          7
          [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (BitVec.ofNat 64 k),
           Val.int .w64 (BitVec.ofNat 64 root), Val.int .w64 (BitVec.ofNat 64 end_),
           Val.int .w64 (BitVec.ofNat 64 (2 * root + 1)), Val.int .w64 (BitVec.ofNat 64 (2 * root))]
          [] [BufCell.init ptr .full (u32ListBytes xs)] := by
  intro d
  induction d with
  | zero =>
    intro root xs hd _ hLeft _ _ _
    omega
  | succ d ih =>
    intro root xs hd hxsLen hLeft hSift hSuf hBound
    have hAdd2 : BitVec.ofNat 64 (2 * root) + 2#64 = BitVec.ofNat 64 (2 * root + 2) := by
      rw [← BitVec.ofNat_add]
    by_cases hRight : 2 * root + 2 < end_
    · let child := if xs[2 * root + 1]'(by omega) < xs[2 * root + 2]'(by omega) then 2 * root + 2 else 2 * root + 1
      have hChildEq : (if (xs[2 * root + 2]'(by omega)).ule (xs[2 * root + 1]'(by omega)) = true
          then BitVec.ofNat 64 (2 * root + 1) else BitVec.ofNat 64 (2 * root + 1) + 1#64) =
          BitVec.ofNat 64 child := by
        dsimp only [child]
        by_cases hCmp : (xs[2 * root + 1]'(by omega)).toNat < (xs[2 * root + 2]'(by omega)).toNat
        · have h1 : (xs[2 * root + 2]'(by omega)).ule (xs[2 * root + 1]'(by omega)) = false := by
            simp only [BitVec.ule, decide_eq_false_iff_not]; omega
          have h2 : xs[2 * root + 1]'(by omega) < xs[2 * root + 2]'(by omega) := by
            simpa [BitVec.lt_def] using hCmp
          simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ← BitVec.ofNat_add]
        · have h1 : (xs[2 * root + 2]'(by omega)).ule (xs[2 * root + 1]'(by omega)) = true := by
            simp only [BitVec.ule, decide_eq_true_eq]; omega
          have h2 : ¬ (xs[2 * root + 1]'(by omega) < xs[2 * root + 2]'(by omega)) := by
            simpa [BitVec.lt_def] using hCmp
          simp only [h1, ↓reduceIte, h2]
      have hChLt : child < end_ := by dsimp only [child]; split <;> omega
      have hChOr : child = 2 * root + 1 ∨ child = 2 * root + 2 := by
        by_cases hCmp : xs[2 * root + 1]'(by omega) < xs[2 * root + 2]'(by omega) <;>
          simp [child, hCmp]
      have hMax : (∀ h1 : 2 * root + 1 < end_, (xs[2 * root + 1]'(by omega)).toNat ≤ (xs[child]'(by omega)).toNat) ∧
                  (∀ h2 : 2 * root + 2 < end_, (xs[2 * root + 2]'(by omega)).toNat ≤ (xs[child]'(by omega)).toNat) := by
        by_cases hCmp : xs[2 * root + 1]'(by omega) < xs[2 * root + 2]'(by omega)
        · have hlt : (xs[2 * root + 1]'(by omega)).toNat < (xs[2 * root + 2]'(by omega)).toNat :=
            BitVec.lt_def.mp hCmp
          simp only [child, hCmp, ↓reduceIte]
          exact ⟨fun _ => by omega, fun _ => Nat.le_refl _⟩
        · have hge : ¬ ((xs[2 * root + 1]'(by omega)).toNat < (xs[2 * root + 2]'(by omega)).toNat) := by
            simpa [BitVec.lt_def] using hCmp
          simp only [child, hCmp, ↓reduceIte]
          exact ⟨fun _ => Nat.le_refl _, fun _ => by omega⟩
      have hChildGt : root < child := by rcases hChOr with h | h <;> omega
      obtain ⟨ys, hPerm, hHeap, hSufY, hBoundY, hReach10⟩ :=
        heapsortU32_blk10 symAddr ab ptr xs k start root child end_ (by omega) (by omega) (by omega)
          hChLt hChOr hSift hMax hSuf hBound
          (fun xs' hxs'Len hNext' hSift' hSuf' hBound' => by
            have hStep := ih child xs' (by omega) (by omega) hNext' hSift' hSuf' hBound'
            simpa [hxsLen] using hStep)
      refine ⟨ys, hPerm, hHeap, hSufY, hBoundY, ?_⟩
      buf_enter; buf_steps
      rw [hAdd2]
      have hUle : (BitVec.ofNat 64 end_).ule (BitVec.ofNat 64 (2 * root + 2)) = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte]
      buf_enter; buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) (by omega) (by omega)
      buf_steps
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) (by omega) (by omega)
      buf_pure
      rw [hChildEq]
      simpa [hxsLen] using hReach10
    · have hMax : (∀ h1 : 2 * root + 1 < end_, (xs[2 * root + 1]'(by omega)).toNat ≤ (xs[2 * root + 1]'(by omega)).toNat) ∧
                  (∀ h2 : 2 * root + 2 < end_, (xs[2 * root + 2]'(by omega)).toNat ≤ (xs[2 * root + 1]'(by omega)).toNat) :=
        ⟨fun _ => Nat.le_refl _, fun h2 => absurd h2 hRight⟩
      obtain ⟨ys, hPerm, hHeap, hSufY, hBoundY, hReach10⟩ :=
        heapsortU32_blk10 symAddr ab ptr xs k start root (2 * root + 1) end_ (by omega) (by omega) (by omega)
          hLeft (Or.inl rfl) hSift hMax hSuf hBound
          (fun xs' hxs'Len hNext' hSift' hSuf' hBound' => by
            have hStep := ih (2 * root + 1) xs' (by omega) (by omega) hNext' hSift' hSuf' hBound'
            simpa [hxsLen] using hStep)
      refine ⟨ys, hPerm, hHeap, hSufY, hBoundY, ?_⟩
      buf_enter; buf_steps
      rw [hAdd2]
      have hUle : (BitVec.ofNat 64 end_).ule (BitVec.ofNat 64 (2 * root + 2)) = true := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hUle, ↓reduceIte]
      buf_enter; buf_pure
      simpa [hxsLen] using hReach10

/-! ## 3. Outer Loop (Blocks 2–6) & Function Entry (Block 0) -/

private def OuterInv (xs0 xs : List (BitVec 32)) (k : Nat) : Prop :=
  xs.Perm xs0 ∧
  IsMaxHeapFrom BitVec.toNat xs (k - xs0.length) (min k xs0.length) ∧
  SortedByKey BitVec.toNat (xs.drop (min k xs0.length)) ∧
  (∀ i j (hi : i < xs.length) (hj : j < xs.length),
    i < min k xs0.length → min k xs0.length ≤ j → xs[i].toNat ≤ xs[j].toNat)

/-- @[inv_witness OuterInv reachable]
    Initial outer-loop state before the first heapify step. -/
private theorem OuterInv_init (xs0 : List (BitVec 32)) :
    OuterInv xs0 xs0 (xs0.length + xs0.length / 2) := by
  have hsub : xs0.length + xs0.length / 2 - xs0.length = xs0.length / 2 := by omega
  have hmin : min (xs0.length + xs0.length / 2) xs0.length = xs0.length := by omega
  rw [OuterInv, hsub, hmin]
  refine ⟨List.Perm.refl _, isMaxHeapFrom_half xs0, ?_, fun i j hi hj _ _ => by omega⟩
  rw [List.drop_eq_nil_of_le (Nat.le_refl _)]
  exact SortedByKey.nil

private theorem heapsortU32_blk5
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs0 xs : List (BitVec 32)) (k root : Nat)
    (hLen : xs0.length < 2 ^ 60) (hVa : 4 * xs0.length ≤ 2 ^ 48)
    (hk : k ≤ xs0.length + xs0.length / 2)
    (hPerm : xs.Perm xs0)
    (hRoot : root = k - xs0.length)
    (hSift : SiftDownInv BitVec.toNat xs root (k - xs0.length) (min k xs0.length))
    (hSuf : SortedByKey BitVec.toNat (xs.drop (min k xs0.length)))
    (hBound : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      i < min k xs0.length → min k xs0.length ≤ j → xs[i].toNat ≤ xs[j].toNat) :
    ∃ xs' : List (BitVec 32),
      OuterInv xs0 xs' k ∧
      BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
        (fun out m' => out = .jump 2 [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs0.length), Val.int .w64 (BitVec.ofNat 64 k)] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs')])
        5
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs0.length),
         Val.int .w64 (BitVec.ofNat 64 k), Val.int .w64 (BitVec.ofNat 64 root)]
        [] [BufCell.init ptr .full (u32ListBytes xs)] := by
  have hxsLen : xs.length = xs0.length := hPerm.length_eq
  have hCsel : (if (BitVec.ofNat 64 xs0.length).ult (BitVec.ofNat 64 k) = true
      then BitVec.ofNat 64 xs0.length else BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (min k xs0.length) := by
    by_cases hlt : xs0.length < k
    · have hu : (BitVec.ofNat 64 xs0.length).ult (BitVec.ofNat 64 k) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      simp only [hu, ↓reduceIte]; rw [Nat.min_eq_right (by omega)]
    · have hu : (BitVec.ofNat 64 xs0.length).ult (BitVec.ofNat 64 k) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.min_eq_left (by omega)]
  by_cases hLeaf : min k xs0.length ≤ 2 * root + 1
  · refine ⟨xs, ⟨hPerm, siftDown_stop_leaf hSift hLeaf, hSuf, hBound⟩, ?_⟩
    buf_enter; buf_steps
    rw [hCsel, bvInsertBits_1_62_one (by omega)]
    have hUle : (BitVec.ofNat 64 (min k xs0.length)).ule (BitVec.ofNat 64 (2 * root + 1)) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hLeaf
    simp only [hUle, ↓reduceIte]
    exact .done _ _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨ys, hPermY, hHeapY, hSufY, hBoundY, hReach7⟩ :=
      heapsortU32_inner symAddr ab ptr xs0.length k (k - xs0.length) (min k xs0.length)
        hLen hVa (Nat.min_le_right _ _) (min k xs0.length - root) root xs
        (Nat.le_refl _) hxsLen (by omega) hSift hSuf hBound
    refine ⟨ys, ⟨hPermY.trans hPerm, hHeapY, hSufY, hBoundY⟩, ?_⟩
    buf_enter; buf_steps
    rw [hCsel, bvInsertBits_1_62_one (by omega)]
    have hUle : (BitVec.ofNat 64 (min k xs0.length)).ule (BitVec.ofNat 64 (2 * root + 1)) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure
    rw [bv64_ofNat_shl1 (by omega)]
    exact hReach7

private theorem heapsortU32_blk3
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs0 xs : List (BitVec 32)) (k : Nat)
    (hLen : xs0.length < 2 ^ 60) (hVa : 4 * xs0.length ≤ 2 ^ 48)
    (hk : k + 1 ≤ xs0.length + xs0.length / 2)
    (hInv : OuterInv xs0 xs (k + 1)) :
    ∃ xs' : List (BitVec 32),
      OuterInv xs0 xs' k ∧
      BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
        (fun out m' => out = .jump 2 [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs0.length), Val.int .w64 (BitVec.ofNat 64 k)] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs')])
        3
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs0.length), Val.int .w64 (BitVec.ofNat 64 (k + 1))]
        [] [BufCell.init ptr .full (u32ListBytes xs)] := by
  rcases hInv with ⟨hPerm, hHeap, hSuf, hBound⟩
  have hxsLen : xs.length = xs0.length := hPerm.length_eq
  have hSub1 : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    have hk1 : (k + 1) % 2 ^ 64 = k + 1 := Nat.mod_eq_of_lt (by omega)
    have hk0 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1, hk1, hk0]; omega
  by_cases hPhase : xs0.length ≤ k
  · have hMin1 : min (k + 1) xs0.length = xs0.length := by omega
    have hMin0 : min k xs0.length = xs0.length := by omega
    have hStartEq : k + 1 - xs0.length = (k - xs0.length) + 1 := by omega
    rw [hMin1, hStartEq] at hHeap
    have hSift : SiftDownInv BitVec.toNat xs (k - xs0.length) (k - xs0.length) (min k xs0.length) := by
      rw [hMin0]; exact siftDown_init hHeap
    have hSuf' : SortedByKey BitVec.toNat (xs.drop (min k xs0.length)) := by
      rw [hMin0, ← hMin1]; exact hSuf
    have hBound' : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
        i < min k xs0.length → min k xs0.length ≤ j → xs[i].toNat ≤ xs[j].toNat := by
      rw [hMin0, ← hMin1]; exact hBound
    obtain ⟨xs', hInv', hReach5⟩ :=
      heapsortU32_blk5 symAddr ab ptr xs0 xs k (k - xs0.length) hLen hVa (by omega)
        hPerm rfl hSift hSuf' hBound'
    refine ⟨xs', hInv', ?_⟩
    buf_enter; buf_steps
    rw [hSub1]
    have hUle : (BitVec.ofNat 64 xs0.length).ule (BitVec.ofNat 64 k) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hPhase
    simp only [hUle, ↓reduceIte]
    have hSubLen : BitVec.ofNat 64 k - BitVec.ofNat 64 xs0.length = BitVec.ofNat 64 (k - xs0.length) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
      have h2 : xs0.length % 2 ^ 64 = xs0.length := Nat.mod_eq_of_lt (by omega)
      have h3 : (k - xs0.length) % 2 ^ 64 = k - xs0.length := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1, h2, h3]; omega
    rw [hSubLen]
    exact hReach5
  · have hkLt : k < xs0.length := by omega
    have hMin1 : min (k + 1) xs0.length = k + 1 := by omega
    have hMin0 : min k xs0.length = k := by omega
    have hStart1 : k + 1 - xs0.length = 0 := by omega
    have hStart0 : k - xs0.length = 0 := by omega
    rw [hMin1, hStart1] at hHeap
    rw [hMin1] at hSuf hBound
    have hPop := heapsort_pop_step hHeap (by omega) hSuf hBound
    let xs1 := listSwap xs 0 k
    have hxs1_eq : (xs.set 0 (xs[k]'(by omega))).set k (xs[0]'(by omega)) = xs1 :=
      listSwap_eq_set_set xs (by omega) (by omega)
    have hSift : SiftDownInv BitVec.toNat xs1 0 (k - xs0.length) (min k xs0.length) := by
      rw [hStart0, hMin0]; exact hPop.1
    have hSuf1 : SortedByKey BitVec.toNat (xs1.drop (min k xs0.length)) := by
      rw [hMin0]; exact hPop.2.1
    have hBound1 : ∀ i j (hi : i < xs1.length) (hj : j < xs1.length),
        i < min k xs0.length → min k xs0.length ≤ j → xs1[i].toNat ≤ xs1[j].toNat := by
      rw [hMin0]; exact hPop.2.2
    obtain ⟨xs', hInv', hReach5⟩ :=
      heapsortU32_blk5 symAddr ab ptr xs0 xs1 k 0 hLen hVa (by omega)
        ((listSwap_perm xs 0 k).trans hPerm) hStart0.symm hSift hSuf1 hBound1
    refine ⟨xs', hInv', ?_⟩
    buf_enter; buf_steps
    rw [hSub1]
    have hUle : (BitVec.ofNat 64 xs0.length).ule (BitVec.ofNat 64 k) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_steps
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (by rw [bv64_ofNat_shl2 (by omega)]) (by omega) (by omega)
    buf_steps
    buf_load 0
    · exact bufCell_read_u32List_addr ptr ptr .full xs (i := 0) (by simp) (by omega) (by omega)
    buf_store 0
    · exact bufCell_write_u32List_addr ptr ptr xs (i := 0) (xs[k]'(by omega)) (by simp) (by omega) (by omega)
    buf_steps
    buf_store 0
    · exact bufCell_write_u32List_addr ptr _ (xs.set 0 (xs[k]'(by omega))) (xs[0]'(by omega))
        (by rw [bv64_ofNat_shl2 (by omega)]) (by simp [hxsLen]; omega) (by simp [hxsLen]; omega)
    buf_pure
    rw [hxs1_eq]
    exact hReach5

private theorem heapsortU32_outer
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs0 : List (BitVec 32))
    (hLen : xs0.length < 2 ^ 60) (hVa : 4 * xs0.length ≤ 2 ^ 48) :
    ∀ (k : Nat) (xs : List (BitVec 32)),
      k ≤ xs0.length + xs0.length / 2 →
      OuterInv xs0 xs k →
      ∃ ys : List (BitVec 32),
        UnstableSortedByKey BitVec.toNat xs0 ys ∧
        BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
          (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
            m' = [BufCell.init ptr .full (u32ListBytes ys)])
          2
          [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs0.length), Val.int .w64 (BitVec.ofNat 64 k)]
          [] [BufCell.init ptr .full (u32ListBytes xs)] := by
  intro k
  induction k with
  | zero =>
    intro xs _ hInv
    rcases hInv with ⟨hPerm, _, hSuf, _⟩
    simp only [Nat.zero_min, List.drop_zero] at hSuf
    refine ⟨xs, ⟨hPerm, hSuf⟩, ?_⟩
    buf_enter; buf_steps
    exact ⟨⟨_, rfl⟩, rfl⟩
  | succ k ih =>
    intro xs hk hInv
    obtain ⟨xs1, hInv1, hReach3⟩ := heapsortU32_blk3 symAddr ab ptr xs0 xs k hLen hVa hk hInv
    obtain ⟨ys, hSorted, hReach2⟩ := ih xs1 (by omega) hInv1
    refine ⟨ys, hSorted, ?_⟩
    buf_enter; buf_steps
    have hNe : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hEq
      have hNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hNat
      rw [Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine bufReaches_bind hReach3 (fun _ _ _ h => by cases h.1) ?_
    intro nb nvs nrs m' h
    rcases h with ⟨hEq, rfl⟩
    injection hEq with hB hVs hRs
    subst hB; subst hVs; subst hRs
    exact hReach2

private theorem heapsortU32_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs0 : List (BitVec 32))
    (hLen : xs0.length < 2 ^ 60) (hVa : 4 * xs0.length ≤ 2 ^ 48) :
    ∃ ys : List (BitVec 32),
      UnstableSortedByKey BitVec.toNat xs0 ys ∧
      BufReaches (promoteFn heapsortU32_l2 heapsortU32Plan) symAddr ab 0#64
        (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
          m' = [BufCell.init ptr .full (u32ListBytes ys)])
        heapsortU32_l2.entry
        [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 xs0.length)]
        (initRegs heapsortU32Plan)
        [BufCell.init ptr .full (u32ListBytes xs0)] := by
  have hInitVal : BitVec.ofNat 64 xs0.length + BitVec.ofNat 64 xs0.length >>> 1 =
      BitVec.ofNat 64 (xs0.length + xs0.length / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  cases hZero : xs0.length with
  | zero =>
    have hNil : xs0 = [] := List.eq_nil_of_length_eq_zero hZero
    subst hNil
    refine ⟨[], UnstableSortedByKey.nil, ?_⟩
    change BufReaches _ _ _ _ _ 0 _ _ _
    buf_enter; buf_steps
    exact ⟨⟨_, rfl⟩, rfl⟩
  | succ m =>
    have hKPos : 0 < xs0.length + xs0.length / 2 := by omega
    let k0 := xs0.length + xs0.length / 2 - 1
    have hk0 : k0 + 1 = xs0.length + xs0.length / 2 := by omega
    have hInitInv : OuterInv xs0 xs0 (k0 + 1) := by
      refine ⟨List.Perm.refl _, ?_, ?_, ?_⟩
      · rw [hk0, Nat.add_sub_cancel_left, Nat.min_eq_right (by omega)]
        exact isMaxHeapFrom_half xs0
      · rw [hk0, Nat.min_eq_right (by omega), List.drop_length]
        exact SortedByKey.nil
      · intro i j hi hj _ hjGe
        rw [hk0, Nat.min_eq_right (by omega)] at hjGe
        omega
    obtain ⟨xs1, hInv1, hReach3⟩ := heapsortU32_blk3 symAddr ab ptr xs0 xs0 k0 hLen hVa (by omega) hInitInv
    obtain ⟨ys, hSorted, hReach2⟩ := heapsortU32_outer symAddr ab ptr xs0 hLen hVa k0 xs1 (by omega) hInv1
    refine ⟨ys, hSorted, ?_⟩
    change BufReaches _ _ _ _ _ 0 _ _ _
    buf_enter; buf_steps
    simp only [← hZero]
    rw [hInitVal]
    have hNe : (BitVec.ofNat 64 (xs0.length + xs0.length / 2) != 0#64) = true := by
      simp only [bne_iff_ne]
      intro hEq
      have hNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hNat
      rw [Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    simp only [hNe, ↓reduceIte]
    rw [← hk0]
    refine bufReaches_bind hReach3 (fun _ _ _ h => by cases h.1) ?_
    intro nb nvs nrs m' h
    rcases h with ⟨hEq, rfl⟩
    injection hEq with hB hVs hRs
    subst hB; subst hVs; subst hRs
    exact hReach2

/-! ## 4. Public Exported Machine Theorems -/

public theorem ruststd_heapsort_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 32)) (mcs : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded heapsortU32CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr heapsortU32CanonAtom.id) (heapsortU32Spec xs mcs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) heapsortU32_ccTable
  have hVen : ctx ⊢ AtomVeneersLoaded heapsortU32CanonAtom pl := by
    ipm intro pers hCtx
    ipm goal apply by atomVeneersLoaded_of_noRelocs rfl
    ipm frame!
  have hLower := heapsortU32_lowerSound onExit pl ctx envCtx hCode hVen
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr (ccId := 0) (nArgs := 2) (nRets := 0)
    (sn := mcs) (stackNeed := 0) (plan := heapsortU32Plan)
    heapsortU32Plan_ok rfl rfl (Nat.zero_le mcs) hLower ?_
  intro args ab
  dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
  refine Entails.trans matchGprList_2_elim ?_
  refine sepExists_elim fun ptr => sepExists_elim fun len => pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  dsimp only [heapsortU32Spec, CallSpec.fn2_void, List.map]
  refine pure_sepConj_elim_left fun ⟨hLenEq, hLen⟩ => ?_
  subst hLenEq
  refine Entails.trans (assert_pure_left (ptsTo_u32List_va_bound ptr .full xs)) ?_
  refine pure_sepConj_elim_left fun hVa => ?_
  obtain ⟨ys, hSorted, hReach⟩ :=
    heapsortU32_bufReaches envCtx.symAddr ab ptr xs hLen hVa
  refine bufWitness_intro (m₀ := [BufCell.init ptr .full (u32ListBytes xs)])
    (m₁ := [BufCell.init ptr .full (u32ListBytes ys)]) (F := emp) (rets := [])
    hReach ?_ ?_
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine pure_sepConj_intro_left hSorted ?_
    sep_perm

public theorem ruststd_heapsort_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 32)) (mcs : Nat := 0)
    (hMatch : isHeapsortU32Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (heapsortU32Spec xs mcs) := by
  have hM : atom.bytes = heapsortU32CanonAtom.bytes ∧
      atom.relocs = [] ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isHeapsortU32Atom isZeroRelocSortAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (ipnsortIdMap1 canonHeapsortU32AtomId atom.id) id
  have hAddr : pl'.atomAddr heapsortU32CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', pullPlacement0, ipnsortIdMap1, heapsortU32CanonAtom, canonHeapsortU32AtomId]
  have hCode' : ctx ⊢ CodeAtomLoaded heapsortU32CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by simp [ipnsortIdMap1, heapsortU32CanonAtom, canonHeapsortU32AtomId])
      rfl hM.2.2 hM.1 (by simp [hM.2.1, heapsortU32CanonAtom]) rfl)
  rw [← hAddr]
  exact ruststd_heapsort_u32_canon_fnSpecAt xs mcs hCode'

public theorem ruststd_heapsort_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 32)) (mcs : Nat := 0)
    (hMatch : isHeapsortU32Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (heapsortU32Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_heapsort_u32_fnSpecAt atom xs mcs hMatch hCode)

end VerifiedLibraries.RustStd.Sort
