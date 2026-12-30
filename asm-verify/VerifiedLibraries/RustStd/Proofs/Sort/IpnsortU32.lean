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
import VerifiedLibraries.RustStd.Generated.Sort.IpnsortU32Decomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `ipnsort<u32>`

Proves functional correctness (`Pure.UnstableSortedByKey BitVec.toNat`) and memory safety for
Rust 1.98.1 `core::slice::sort::unstable::ipnsort` on ascending `u32` (48 AArch64 instructions),
parametric over `quicksort<u32>` (`quicksortU32Spec`), with placement-generic `FnSpecAt` and
`AbiCallOk` exports.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.IpnsortU32Decomp

/-! ## 1. Pure List & BitVec Helpers -/

private theorem bv64_ofNat_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv64_ofNat_sub_one {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have h : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by
    rw [bv64_ofNat_add_one, show n - 1 + 1 = n by omega]
  have hcancel : (1#64 : BitVec 64) + (-1#64) = 0#64 := by decide
  rw [h, BitVec.sub_eq_add_neg, BitVec.add_assoc, hcancel, BitVec.add_zero]

private theorem bv64_add_four_stride (ptr : BitVec 64) (k : Nat) :
    (ptr + BitVec.ofNat 64 (4 * k)) + 4#64 = ptr + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]

private theorem bv64_sub_four_stride (ptr : BitVec 64) {m : Nat} (hm : 1 ≤ m) :
    (ptr + BitVec.ofNat 64 (4 * m)) + 0xfffffffffffffffc#64 =
      ptr + BitVec.ofNat 64 (4 * (m - 1)) := by
  have h4 : BitVec.ofNat 64 (4 * m) = BitVec.ofNat 64 (4 * (m - 1)) + 4#64 := by
    have heq : 4 * m = 4 * (m - 1) + 4 := by omega
    rw [heq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hcancel : (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 := by decide
  rw [h4, BitVec.add_assoc, BitVec.add_assoc, hcancel, BitVec.add_zero]

private theorem bv64_ofNat_ne_of_bne {a b : Nat}
    (h : (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true) : a ≠ b := by
  intro heq
  subst heq
  simp at h

private theorem bv64_ofNat_eq_of_not_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ¬((BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true)) : a = b := by
  have heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by simpa using h
  have htn := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
  exact htn

private theorem bv64_ofNat_eq_of_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = true) : a = b := by
  have heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by simpa using h
  have htn := congrArg BitVec.toNat heq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
  exact htn

private theorem u32_unstable_of_len_lt_two {xs : List (BitVec 32)} (h : xs.length < 2) :
    UnstableSortedByKey BitVec.toNat xs xs := by
  match xs with
  | [] => exact UnstableSortedByKey.nil
  | [a] => exact UnstableSortedByKey.singleton a
  | _ :: _ :: _ => simp at h; omega

private theorem u32_sorted_take_two {xs : List (BitVec 32)} (hGe2 : 2 ≤ xs.length)
    (hle : xs[0].toNat ≤ xs[1].toNat) :
    SortedByKey BitVec.toNat (xs.take 2) := by
  match xs with
  | a :: b :: _ => exact ⟨hle, trivial⟩
  | [] | [_] => simp at hGe2

private theorem u32_strictlyDesc_take_two {xs : List (BitVec 32)} (hGe2 : 2 ≤ xs.length)
    (hlt : xs[1].toNat < xs[0].toNat) :
    StrictlyDescendingByKey BitVec.toNat (xs.take 2) := by
  match xs with
  | a :: b :: _ => exact ⟨hlt, trivial⟩
  | [] | [_] => simp at hGe2

private theorem u32_strictlyDesc_take_succ {xs : List (BitVec 32)} {i : Nat}
    (hpos : 0 < i) (hi : i < xs.length)
    (hpref : StrictlyDescendingByKey BitVec.toNat (xs.take i))
    (hlt : xs[i].toNat < (xs[i - 1]'(by omega)).toNat) :
    StrictlyDescendingByKey BitVec.toNat (xs.take (i + 1)) := by
  rw [StrictlyDescendingByKey.iff_getElem] at hpref ⊢
  intro p q hp hq hpq
  simp only [List.length_take] at hp hq
  simp only [List.getElem_take]
  by_cases hqi : q < i
  · have h1 := hpref p q (by simp; omega) (by simp; omega) hpq
    simpa [List.getElem_take] using h1
  · have hqeq : q = i := by omega
    subst q
    by_cases hp1 : p = i - 1
    · subst p; exact hlt
    · have h1 := hpref p (i - 1) (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_take] at h1
      omega

private structure RevU32Inv (xs cur : List (BitVec 32)) (k : Nat) : Prop where
  hlen : cur.length = xs.length
  hget : ∀ i (hi : i < xs.length),
    cur[i]'(by rw [hlen]; exact hi) =
      if i < k ∨ xs.length - k ≤ i then xs[xs.length - 1 - i]'(by omega) else xs[i]

private theorem revU32Inv_init (xs : List (BitVec 32)) : RevU32Inv xs xs 0 where
  hlen := rfl
  hget := fun i hi => by
    have h1 : ¬(i < 0 ∨ xs.length - 0 ≤ i) := by omega
    simp only [h1, ↓reduceIte]

private theorem revU32Inv_step {xs cur : List (BitVec 32)} {k : Nat}
    (hinv : RevU32Inv xs cur k) (hk : k < xs.length / 2) :
    let hiIdx := xs.length - 1 - k
    let vHi := cur[hiIdx]'(by rw [hinv.hlen]; omega)
    let vLo := cur[k]'(by rw [hinv.hlen]; omega)
    RevU32Inv xs ((cur.set k vHi).set hiIdx vLo) (k + 1) := by
  have hlen := hinv.hlen
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  by_cases h1 : i = xs.length - 1 - k
  · subst i
    have hlo : cur[k]'(by omega) = xs[k] := by
      have h := hinv.hget k (by omega)
      have hn : ¬(k < k ∨ xs.length - k ≤ k) := by omega
      simp only [hn, ↓reduceIte] at h
      exact h
    have hc : xs.length - 1 - k < k + 1 ∨ xs.length - (k + 1) ≤ xs.length - 1 - k := by omega
    rw [List.getElem_set_self, hlo]
    simp only [hc, ↓reduceIte]
    congr 1; omega
  · by_cases h2 : i = k
    · subst i
      have hhi : cur[xs.length - 1 - k]'(by omega) = xs[xs.length - 1 - k] := by
        have h := hinv.hget (xs.length - 1 - k) (by omega)
        have hn : ¬(xs.length - 1 - k < k ∨ xs.length - k ≤ xs.length - 1 - k) := by omega
        simp only [hn, ↓reduceIte] at h
        exact h
      have hc : k < k + 1 ∨ xs.length - (k + 1) ≤ k := by omega
      rw [List.getElem_set_ne (by omega), List.getElem_set_self, hhi]
      simp only [hc, ↓reduceIte]
    · have hcur := hinv.hget i hi
      have hiff : (i < k + 1 ∨ xs.length - (k + 1) ≤ i) ↔ (i < k ∨ xs.length - k ≤ i) := by omega
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), hcur]
      simp only [hiff]

private theorem revU32Inv_done {xs cur : List (BitVec 32)}
    (hinv : RevU32Inv xs cur (xs.length / 2)) :
    cur = xs.reverse := by
  apply List.ext_getElem (by simp [hinv.hlen])
  intro i h1 h2
  have hi : i < xs.length := by simpa [hinv.hlen] using h1
  rw [hinv.hget i hi, List.getElem_reverse]
  split
  · rfl
  · rename_i hn
    have heq : xs.length - 1 - i = i := by omega
    simp [heq]

/-! ## 2. Decompilation Metadata Checks -/

private theorem ipnsortU32_cc_eq : ipnsortU32_cc = aapcs64CallConv 3 0 0 0 false := by
  decide

private theorem ipnsortU32_callees_eq :
    ipnsortU32_hints.callees =
      [{ sym := 0, ccId := 1, target := .atom canonQuicksortU32AtomId 0, addend := 0,
         stackNeed := 0, flavor := .sysv }] := by
  decide

private theorem ipnsortU32_frameSize_eq : ipnsortU32_hints.frameSize = 0 := by
  decide

/-! ## 3. Pure `BufReaches` Execution up to Return or `quicksort` Tail-Call (Block 9) -/

private def IpnsortU32Stop (ptr isLess : BitVec 64) (xs : List (BitVec 32))
    (out : StepOutcome) (m : BufMem) : Prop :=
  (out = .ret [] (initRegs Mem2RegPlan.empty) ∧
    ∃ ys : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs ys ∧
      m = [BufCell.init ptr .full (u32ListBytes ys)]) ∨
  (out = .jump 9 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess]
    (initRegs Mem2RegPlan.empty) ∧
    m = [BufCell.init ptr .full (u32ListBytes xs)])

private theorem ipnsortU32_blk15_reverse
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr isLess : BitVec 64) (xs : List (BitVec 32))
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48)
    (hDesc : StrictlyDescendingByKey BitVec.toNat xs) :
    ∀ rem cur k,
      1 ≤ rem →
      k + rem = xs.length / 2 →
      RevU32Inv xs cur k →
      BufReaches (promoteFn ipnsortU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (IpnsortU32Stop ptr isLess xs) 15
        [.int .w64 (ptr + BitVec.ofNat 64 (4 * k)),
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (xs.length - 1 - k)))]
        (initRegs Mem2RegPlan.empty)
        [BufCell.init ptr .full (u32ListBytes cur)] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro cur k hrem hk hinv
    have hcurLen : cur.length = xs.length := hinv.hlen
    have hBound : 4 * cur.length ≤ 2 ^ 64 := by omega
    have hkLt : k < cur.length := by omega
    have hhiLt : xs.length - 1 - k < cur.length := by omega
    buf_enter
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full cur (i := xs.length - 1 - k) rfl hhiLt hBound
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full cur (i := k) rfl hkLt hBound
    buf_pure 4
    buf_store 0
    · exact bufCell_write_u32List_addr ptr _ cur (i := k) _ rfl hkLt hBound
    buf_pure 2
    buf_store 0
    · exact bufCell_write_u32List_addr ptr _ (cur.set k _) (i := xs.length - 1 - k) _ rfl
        (by simp [hhiLt]) (by simp [hBound])
    buf_pure 4
    have hSub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) :=
      bv64_ofNat_sub_one hrem
    have hLoNext := bv64_add_four_stride ptr k
    have hinv' := revU32Inv_step hinv (by omega)
    buf_branch
    · -- rem ≠ 1: next iteration
      have hRemNe : rem ≠ 1 := by
        rename_i hc
        exact bv64_ofNat_ne_of_bne hc
      have hHiNext : (ptr + BitVec.ofNat 64 (4 * (xs.length - 1 - k))) + 0xfffffffffffffffc#64 =
          ptr + BitVec.ofNat 64 (4 * (xs.length - 1 - (k + 1))) := by
        have hEq : xs.length - 1 - (k + 1) = (xs.length - 1 - k) - 1 := by omega
        rw [hEq]
        exact bv64_sub_four_stride ptr (by omega)
      rw [hSub, hLoNext, hHiNext]
      exact ih (rem - 1) (by omega) _ (k + 1) (by omega) (by omega) hinv'
    · -- rem = 1: exit to block 16 (ret)
      have hRemEq1 : rem = 1 := by
        rename_i hc
        exact bv64_ofNat_eq_of_not_bne (by omega) (by decide) hc
      have hkDone : k + 1 = xs.length / 2 := by omega
      have hcurRev : (cur.set k (cur[xs.length - 1 - k]'hhiLt)).set (xs.length - 1 - k) (cur[k]'hkLt) =
          xs.reverse := revU32Inv_done (hkDone ▸ hinv')
      buf_enter
      buf_ret
      refine Or.inl ⟨rfl, xs.reverse, UnstableSortedByKey.reverse_of_strictly_desc hDesc, ?_⟩
      rw [hcurRev]

private theorem ipnsortU32_blk13_done
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr isLess : BitVec 64) (xs : List (BitVec 32))
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48)
    (hGe2 : 2 ≤ xs.length)
    (hAsc : xs[0].toNat ≤ xs[1].toNat → SortedByKey BitVec.toNat xs)
    (hDesc : xs[1].toNat < xs[0].toNat → StrictlyDescendingByKey BitVec.toNat xs) :
    BufReaches (promoteFn ipnsortU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (IpnsortU32Stop ptr isLess xs) 13
      [.int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 xs.length),
       .int .w64 (BitVec.zeroExtend 64 xs[1]),
       .int .w64 (BitVec.zeroExtend 64 xs[0])]
      (initRegs Mem2RegPlan.empty)
      [BufCell.init ptr .full (u32ListBytes xs)] := by
  buf_enter
  buf_pure 3
  buf_branch
  · -- xs[0] ≤ xs[1]: already sorted -> block 16 (ret)
    have hle : xs[0].toNat ≤ xs[1].toNat := by
      rename_i hc
      simpa [BitVec.ule_iff_toNat_le] using hc
    buf_enter
    buf_ret
    exact Or.inl ⟨rfl, xs, UnstableSortedByKey.of_sorted (hAsc hle), rfl⟩
  · -- xs[1] < xs[0]: strictly descending -> block 14 -> block 15 (reverse)
    have hlt : xs[1].toNat < xs[0].toNat := by
      rename_i hc
      have : ¬(xs[0].toNat ≤ xs[1].toNat) := by simpa [BitVec.ule_iff_toNat_le] using hc
      omega
    buf_enter
    buf_pure 7
    buf_br
    have hLo0 : ptr = ptr + BitVec.ofNat 64 (4 * 0) := by simp
    have hHi0 : ptr + (BitVec.ofNat 64 xs.length <<< 2) - 4#64 =
        ptr + BitVec.ofNat 64 (4 * (xs.length - 1 - 0)) := by
      rw [bv64_ofNat_shl2 (by omega)]
      have h1 : BitVec.ofNat 64 (4 * xs.length) =
          BitVec.ofNat 64 (4 * (xs.length - 1 - 0)) + 4#64 := by
        have heq : 4 * xs.length = 4 * (xs.length - 1 - 0) + 4 := by omega
        rw [heq]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcancel : (4#64 : BitVec 64) + (-4#64) = 0#64 := by decide
      rw [h1, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, hcancel, BitVec.add_zero]
    have hCnt0 : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 (xs.length / 2) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have h1 : xs.length % 2 ^ 64 = xs.length := Nat.mod_eq_of_lt (by omega)
      have h2 : (xs.length / 2) % 2 ^ 64 = xs.length / 2 := Nat.mod_eq_of_lt (by omega)
      omega
    rw [hHi0, hCnt0]
    have hRev := ipnsortU32_blk15_reverse symAddr ab ptr isLess xs hLen hVa (hDesc hlt)
      (xs.length / 2) xs 0 (by omega) (by omega) (revU32Inv_init xs)
    simpa [← hLo0, initRegs] using hRev

private theorem ipnsortU32_blk8_check
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr isLess : BitVec 64) (xs : List (BitVec 32)) (i : Nat)
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48)
    (hGe2 : 2 ≤ xs.length) (hiLe : i ≤ xs.length)
    (hAsc : i = xs.length → xs[0].toNat ≤ xs[1].toNat → SortedByKey BitVec.toNat xs)
    (hDesc : i = xs.length → xs[1].toNat < xs[0].toNat → StrictlyDescendingByKey BitVec.toNat xs) :
    BufReaches (promoteFn ipnsortU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (IpnsortU32Stop ptr isLess xs) 8
      [.int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 xs.length),
       .int .w64 isLess,
       .int .w64 (BitVec.zeroExtend 64 xs[1]),
       .int .w64 (BitVec.zeroExtend 64 xs[0]),
       .int .w64 (BitVec.ofNat 64 i)]
      (initRegs Mem2RegPlan.empty)
      [BufCell.init ptr .full (u32ListBytes xs)] := by
  buf_enter
  buf_pure 1
  buf_branch
  · -- i == len -> block 13
    have hiEq : i = xs.length := by
      rename_i hc
      exact bv64_ofNat_eq_of_beq (by omega) (by omega) hc
    exact ipnsortU32_blk13_done symAddr ab ptr isLess xs hLen hVa hGe2 (hAsc hiEq) (hDesc hiEq)
  · -- i ≠ len -> stop at block 9 (quicksort tail-call)
    exact BufReaches.done _ _ _ _ (Or.inr ⟨rfl, rfl⟩)

private theorem ipnsortU32_blk4_desc_loop
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr isLess : BitVec 64) (xs : List (BitVec 32))
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48)
    (hGe2 : 2 ≤ xs.length) (h01 : xs[1].toNat < xs[0].toNat) :
    ∀ (rem i : Nat) (_hrem : 1 ≤ rem) (_hi2 : 2 ≤ i) (_hiRem : i + rem = xs.length),
      StrictlyDescendingByKey BitVec.toNat (xs.take i) →
      BufReaches (promoteFn ipnsortU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (IpnsortU32Stop ptr isLess xs) 4
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess,
         .int .w64 (BitVec.zeroExtend 64 xs[1]),
         .int .w64 (BitVec.zeroExtend 64 xs[0]),
         .int .w64 (BitVec.ofNat 64 i),
         .int .w64 (BitVec.zeroExtend 64 (xs[i - 1]'(by omega)))]
        (initRegs Mem2RegPlan.empty)
        [BufCell.init ptr .full (u32ListBytes xs)] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hrem hi2 hiRem hpref
    have hiLt : i < xs.length := by omega
    buf_enter
    buf_pure 3
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := i)
        (by rw [bv64_ofNat_shl2 (by omega)]) hiLt (by omega)
    buf_pure 3
    buf_branch
    · -- xs[i] ≥ xs[i - 1]: descending run broke -> block 8 with i < len
      exact ipnsortU32_blk8_check symAddr ab ptr isLess xs i hLen hVa hGe2 (by omega)
        (fun h => by omega) (fun h => by omega)
    · -- xs[i] < xs[i - 1]: extend descending prefix (block 5)
      have hlt : xs[i].toNat < (xs[i - 1]'(by omega)).toNat := by
        rename_i hc
        have : ¬((xs[i - 1]'(by omega)).toNat ≤ xs[i].toNat) := by
          simpa [BitVec.ule_iff_toNat_le] using hc
        omega
      have hpref' := u32_strictlyDesc_take_succ (by omega) hiLt hpref hlt
      buf_enter
      buf_pure 5
      have hAdd := bv64_ofNat_add_one i
      buf_branch
      · -- len ≠ i + 1: continue loop
        have hNe : xs.length ≠ i + 1 := by
          rename_i hc
          rw [hAdd] at hc
          exact bv64_ofNat_ne_of_bne hc
        rw [hAdd]
        exact ih (rem - 1) (by omega) (i + 1) (by omega) (by omega) (by omega) hpref'
      · -- len = i + 1: whole slice is strictly descending -> block 6 -> block 13
        have hiDone : xs.length = i + 1 := by
          rename_i hc
          rw [hAdd] at hc
          exact bv64_ofNat_eq_of_not_bne (by omega) (by omega) hc
        have hFullDesc : StrictlyDescendingByKey BitVec.toNat xs := by
          simpa [← hiDone] using hpref'
        buf_enter
        buf_br
        exact ipnsortU32_blk13_done symAddr ab ptr isLess xs hLen hVa hGe2
          (fun h => by omega) (fun _ => hFullDesc)

private theorem ipnsortU32_blk11_asc_loop
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr isLess : BitVec 64) (xs : List (BitVec 32))
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48)
    (hGe2 : 2 ≤ xs.length) (h01 : xs[0].toNat ≤ xs[1].toNat) :
    ∀ (rem i : Nat) (_hrem : 1 ≤ rem) (_hi2 : 2 ≤ i) (_hiRem : i + rem = xs.length),
      SortedByKey BitVec.toNat (xs.take i) →
      BufReaches (promoteFn ipnsortU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (IpnsortU32Stop ptr isLess xs) 11
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess,
         .int .w64 (BitVec.zeroExtend 64 xs[1]),
         .int .w64 (BitVec.zeroExtend 64 xs[0]),
         .int .w64 (BitVec.ofNat 64 i),
         .int .w64 (BitVec.zeroExtend 64 (xs[i - 1]'(by omega)))]
        (initRegs Mem2RegPlan.empty)
        [BufCell.init ptr .full (u32ListBytes xs)] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hrem hi2 hiRem hpref
    have hiLt : i < xs.length := by omega
    buf_enter
    buf_pure 3
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := i)
        (by rw [bv64_ofNat_shl2 (by omega)]) hiLt (by omega)
    buf_pure 3
    buf_branch
    · -- xs[i] < xs[i - 1]: ascending run broke -> block 8 with i < len
      exact ipnsortU32_blk8_check symAddr ab ptr isLess xs i hLen hVa hGe2 (by omega)
        (fun h => by omega) (fun h => by omega)
    · -- xs[i] ≥ xs[i - 1]: extend ascending prefix (block 12)
      have hge : (xs[i - 1]'(by omega)).toNat ≤ xs[i].toNat := by
        rename_i hc
        have : ¬(xs[i].toNat < (xs[i - 1]'(by omega)).toNat) := by
          simpa [BitVec.ult_iff_toNat_lt] using hc
        omega
      have hpref' := insShift_outer_skip (by omega) hiLt hpref hge
      buf_enter
      buf_pure 5
      have hAdd := bv64_ofNat_add_one i
      buf_branch
      · -- len ≠ i + 1: continue loop
        have hNe : xs.length ≠ i + 1 := by
          rename_i hc
          rw [hAdd] at hc
          exact bv64_ofNat_ne_of_bne hc
        rw [hAdd]
        exact ih (rem - 1) (by omega) (i + 1) (by omega) (by omega) (by omega) hpref'
      · -- len = i + 1: whole slice is sorted -> block 13
        have hiDone : xs.length = i + 1 := by
          rename_i hc
          rw [hAdd] at hc
          exact bv64_ofNat_eq_of_not_bne (by omega) (by omega) hc
        have hFullAsc : SortedByKey BitVec.toNat xs := by
          simpa [← hiDone] using hpref'
        exact ipnsortU32_blk13_done symAddr ab ptr isLess xs hLen hVa hGe2
          (fun _ => hFullAsc) (fun h => by omega)

private theorem ipnsortU32_entry_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr isLess : BitVec 64) (xs : List (BitVec 32))
    (hLen : xs.length < 2 ^ 60) (hVa : 4 * xs.length ≤ 2 ^ 48) :
    BufReaches (promoteFn ipnsortU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (IpnsortU32Stop ptr isLess xs)
      ipnsortU32_l2.entry
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess]
      (initRegs Mem2RegPlan.empty)
      [BufCell.init ptr .full (u32ListBytes xs)] := by
  buf_enter
  buf_pure 2
  buf_branch
  · -- len < 2 -> block 16 (ret)
    have hLt2 : xs.length < 2 := by
      rename_i hc
      rw [BitVec.ult_iff_toNat_lt] at hc
      simp [BitVec.toNat_ofNat] at hc
      omega
    buf_enter
    buf_ret
    exact Or.inl ⟨rfl, xs, u32_unstable_of_len_lt_two hLt2, rfl⟩
  · -- len ≥ 2 -> block 1
    have hGe2 : 2 ≤ xs.length := by
      rename_i hc
      rw [BitVec.ult_iff_toNat_lt] at hc
      simp [BitVec.toNat_ofNat] at hc
      omega
    buf_enter
    buf_load 0
    · exact bufCell_read_u32List_addr ptr ptr .full xs (i := 0) (by simp) (by omega) (by omega)
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u32List_addr ptr (ptr + 4#64) .full xs (i := 1) (by simp) (by omega) (by omega)
    buf_pure 6
    buf_branch
    · -- xs[0] ≤ xs[1] (ascending start) -> block 7
      have h01 : xs[0].toNat ≤ xs[1].toNat := by
        rename_i hc; simpa [BitVec.ule_iff_toNat_le] using hc
      buf_enter
      buf_pure 2
      buf_branch
      · -- len ≠ 2 -> block 10 -> block 11
        have hNe2 : xs.length ≠ 2 := by
          rename_i hc
          exact bv64_ofNat_ne_of_bne hc
        buf_enter; buf_pure 2; buf_br
        exact ipnsortU32_blk11_asc_loop symAddr ab ptr isLess xs hLen hVa hGe2 h01
          (xs.length - 2) 2 (by omega) (by omega) (by omega) (u32_sorted_take_two hGe2 h01)
      · -- len == 2 -> block 8
        have hEq2 : xs.length = 2 := by
          rename_i hc
          exact bv64_ofNat_eq_of_not_bne (by omega) (by decide) hc
        have hFullAsc : SortedByKey BitVec.toNat xs := by
          simpa [List.take_of_length_le (show xs.length ≤ 2 by omega)] using u32_sorted_take_two hGe2 h01
        exact ipnsortU32_blk8_check symAddr ab ptr isLess xs 2 hLen hVa hGe2 (by omega)
          (fun _ _ => hFullAsc)
          (fun _ h => by omega)
    · -- xs[1] < xs[0] (strictly descending start) -> block 2
      have h01 : xs[1].toNat < xs[0].toNat := by
        rename_i hc
        have : ¬(xs[0].toNat ≤ xs[1].toNat) := by simpa [BitVec.ule_iff_toNat_le] using hc
        omega
      buf_enter
      buf_pure 2
      buf_branch
      · -- len == 2 -> block 8
        have hEq2 : xs.length = 2 := by
          rename_i hc
          exact bv64_ofNat_eq_of_beq (by omega) (by decide) hc
        have hFullDesc : StrictlyDescendingByKey BitVec.toNat xs := by
          simpa [List.take_of_length_le (show xs.length ≤ 2 by omega)] using
            u32_strictlyDesc_take_two hGe2 h01
        exact ipnsortU32_blk8_check symAddr ab ptr isLess xs 2 hLen hVa hGe2 (by omega)
          (fun _ h => by omega)
          (fun _ _ => hFullDesc)
      · -- len ≠ 2 -> block 3 -> block 4
        have hNe2 : xs.length ≠ 2 := by
          rename_i hc
          intro hEq
          rw [hEq] at hc
          simp at hc
        buf_enter; buf_pure 2; buf_br
        exact ipnsortU32_blk4_desc_loop symAddr ab ptr isLess xs hLen hVa hGe2 h01
          (xs.length - 2) 2 (by omega) (by omega) (by omega) (u32_strictlyDesc_take_two hGe2 h01)

/-! ## 4. Machine-Code Canonical, Placement-Generic `FnSpecAt`, and `AbiCallOk` Exports -/

/-- Canonical `FnSpecAt` proof for Rust 1.98.1 `ipnsort<u32>`, parametric over `quicksort<u32>`. -/
public theorem ruststd_ipnsort_u32_canon_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (xs : List (BitVec 32)) (stackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded ipnsortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded ipnsortU32CanonAtom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr canonQuicksortU32AtomId)
      (quicksortU32Spec xs none (ipnsortLimit xs.length) stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortU32CanonAtom.id)
      (ipnsortU32Spec xs stackNeed) := by
  let qSpec : V4CallSpec SepProp :=
    V4CallSpec.ofCallSpecExact 1 5 0
      (quicksortU32Spec xs none (ipnsortLimit xs.length) stackNeed)
  let envCtx : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (Arm64EnvCtx.empty (fun _ => 0#64) ipnsortU32_ccTable) 0 1 qSpec
  have hLowerWith := ipnsortU32_lowerSoundWith onExit pl ctx envCtx stackNeed (fun _ => stackNeed)
    hCode hVen
    (by intro d _; exact Nat.le_refl _)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      rw [ipnsortU32_callees_eq] at hMem
      simp only [List.mem_singleton] at hMem
      subst hMem
      have hSpecEq : spec = qSpec := by
        simpa [envCtx, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty] using hCall
      subst hSpecEq
      have hCcEq : calleeCc = aapcs64CallConv 5 0 0 0 false := by
        have hLookup : ipnsortU32_ccTable.lookup 1 = some (aapcs64CallConv 5 0 0 0 false) := by
          decide
        rw [hLookup] at hCc
        exact Option.some.inj hCc.symm
      subst hCcEq
      have hSigEq : sig = CallSig.c 5 0 stackNeed .sysv := by
        have hS := callConvToCallSig?_aapcs64C 5 0 stackNeed .sysv (by omega) (by omega)
        rw [hS] at hSig
        exact Option.some.inj hSig.symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 5) (nRets := 0) (sn := stackNeed)
          (stackNeed := stackNeed) rfl (Nat.le_refl _) hQuick)
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr ipnsortU32CanonAtom.id)
      ctx envCtx (aapcs64CallConv 3 0 0 0 false) stackNeed .sysv ipnsortU32_l2 := by
    have hf := hLowerWith.forget
    rwa [ipnsortU32_cc_eq, ipnsortU32_frameSize_eq, Nat.zero_add] at hf
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 3) (nRets := 0)
    (sn := stackNeed) (stackNeed := stackNeed) rfl (Nat.le_refl _) ?_
  refine abiCallOk_of_funcIR_promoted_noKept_noTpidr (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty ipnsortU32_l2) rfl hLower
    (V4CallSpec.ofCallSpecExact 0 3 0 (ipnsortU32Spec xs stackNeed)) ?_
  intro args ab _
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
  rcases args with _ | ⟨a0, args1⟩
  · exact false_elim _
  cases a0 with | v128 _ | bool _ => exact false_elim _ | int w0 ptr =>
  cases w0 <;> try exact false_elim _
  rcases args1 with _ | ⟨a1, args2⟩
  · exact false_elim _
  cases a1 with | v128 _ | bool _ => exact false_elim _ | int w1 len =>
  cases w1 <;> try exact false_elim _
  rcases args2 with _ | ⟨a2, args3⟩
  · exact false_elim _
  cases a2 with | v128 _ | bool _ => exact false_elim _ | int w2 isLess =>
  cases w2 <;> try exact false_elim _
  rcases args3 with _ | ⟨_, _⟩
  · dsimp only [matchGprList, ipnsortU32Spec, CallSpec.fn3_void, List.map]
    apply pure_sepConj_elim_left; intro ⟨hlen, hLenLt⟩
    subst hlen
    refine Entails.trans (assert_pure_left (ptsTo_u32List_va_bound ptr .full xs)) ?_
    apply pure_sepConj_elim_left; intro hVa
    have hPreEq : ptsTo ptr .full (u32ListBytes xs) =
        interpBufMem arm64V4Arch.logic [BufCell.init ptr .full (u32ListBytes xs)] ∗ emp := by
      change ptsTo ptr .full (u32ListBytes xs) = (ptsTo ptr .full (u32ListBytes xs) ∗ emp) ∗ emp
      simp only [sepConj_emp]
    rw [hPreEq]
    refine arm64WpPromotedBlock_of_bufReaches (checkMem2Reg_empty ipnsortU32_l2)
      (ipnsortU32_entry_buf envCtx.symAddr ab ptr isLess xs hLenLt hVa) ?_ ?_
    · -- hJump: block 9 (quicksort tail-call)
      intro nb nvs nrs m' hStop
      rcases hStop with ⟨habs, _⟩ | ⟨hEq, hmEq⟩
      · cases habs
      · injection hEq with hnb hnvs hnrs
        subst hnb; subst hnvs; subst hnrs; subst hmEq
        funcm_enter
        funcm_pure 10
        refine funcm_step_term_tailCall (ab := ab) (regs := initRegs Mem2RegPlan.empty) rfl ?_
        refine arm64WpFuncM_tailCall qSpec (P := _) (F := emp)
          (by simp [envCtx, ProofLib.Arm64.V5.Arm64EnvCtx.withCall]) ?_ ?_
        · have hLimEq :
              BitVec.truncate 32
                (BitVec.zeroExtend 64
                  ((BitVec.truncate 32
                    (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 xs.length ||| 1#64))) <<< 1) ^^^
                    0x7e#32)) =
              BitVec.ofNat 32 (ipnsortLimit xs.length) := by
            rw [bv32_trunc_zext64]
            apply BitVec.eq_of_toNat_eq
            have h1 := ipnsortLimit_bv64_eq (BitVec.ofNat 64 xs.length)
            have hlenMod : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            rw [hlenMod] at h1
            have hLimLt : ipnsortLimit xs.length < 2 ^ 32 := by
              have := ipnsortLimit_le_126 xs.length; omega
            rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLimLt]
          have hLimLt : ipnsortLimit xs.length < 2 ^ 32 := by
            have := ipnsortLimit_le_126 xs.length; omega
          change (ptsTo ptr .full (u32ListBytes xs) ∗ emp) ∗ emp ⊢
            (⌜BitVec.ofNat 64 xs.length = BitVec.ofNat 64 xs.length ∧
              BitVec.truncate 32
                (BitVec.zeroExtend 64
                  ((BitVec.truncate 32
                    (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 xs.length ||| 1#64))) <<< 1) ^^^
                    0x7e#32)) = BitVec.ofNat 32 (ipnsortLimit xs.length) ∧
              ipnsortLimit xs.length < 2 ^ 32 ∧
              xs.length < 2 ^ 60⌝ ∗
              ptsTo ptr .full (u32ListBytes xs) ∗ ⌜(0#64 : BitVec 64) = 0#64⌝) ∗ emp
          simp only [sepConj_emp]
          refine pure_sepConj_intro_left ⟨trivial, hLimEq, hLimLt, hLenLt⟩ ?_
          rw [sepConj_comm]
          exact pure_sepConj_intro_left trivial (Entails.refl _)
        · intro rets
          match rets with
          | [] =>
            change emp ∗ (∃ₛ ys, ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
                ptsTo ptr .full (u32ListBytes ys) ∗ ⌜(0#64 : BitVec 64) = 0#64⌝) ⊢
              |==> (∃ₛ ys, ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
                ptsTo ptr .full (u32ListBytes ys))
            simp only [emp_sepConj]
            apply sepExists_elim; intro ys
            apply pure_sepConj_elim_left; intro hSort
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepExists_intro _ ys)
            exact pure_sepConj_intro_left hSort (sepConj_elim_left _ _)
          | _ :: _ =>
            dsimp only [qSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, matchGprList]
            exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · -- hRet: direct return from block 16 (sorted or reversed)
      intro vals nrs m' hStop
      rcases hStop with ⟨hEq, ys, hSort, hmEq⟩ | ⟨habs, _⟩
      · injection hEq with hvals _
        subst hvals; subst hmEq
        have hAlloc : ipnsortU32_l2.allocas = [] := by decide
        dsimp only [planKeptRes]
        rw [hAlloc]
        change (ptsTo ptr .full (u32ListBytes ys) ∗ emp) ∗ emp ⊢
          |==> (emp ∗ ∃ₛ ys', ⌜UnstableSortedByKey BitVec.toNat xs ys'⌝ ∗
            ptsTo ptr .full (u32ListBytes ys'))
        simp only [sepConj_emp, emp_sepConj]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ ys)
        exact pure_sepConj_intro_left hSort (Entails.refl _)
      · cases habs
  · exact false_elim _

/-- Placement-generic `FnSpecAt` template for any `CodeAtom` matching `isIpnsortU32Atom`. -/
public theorem ruststd_ipnsort_u32_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (quicksortId : AtomId) (xs : List (BitVec 32)) (stackNeed : Nat)
    (hMatch : isIpnsortU32Atom atom quicksortId = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortId)
      (quicksortU32Spec xs none (ipnsortLimit xs.length) stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (ipnsortU32Spec xs stackNeed) := by
  let idMap := ipnsortIdMap2 canonIpnsortU32AtomId atom.id canonQuicksortU32AtomId quicksortId
  let pl' := pullPlacement0 pl idMap id
  have hBytes : atom.bytes = ipnsortU32CanonAtom.bytes := by
    simp only [isIpnsortU32Atom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1
  have hRels : atom.relocs = ipnsortU32CanonAtom.relocs.map (remapReloc0 idMap id) := by
    simp only [isIpnsortU32Atom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.2
  have hAlign : Nat.max atom.align 4 % 4 = 0 := by
    simp only [isIpnsortU32Atom, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.2
  have hIdSelf : atom.id = idMap ipnsortU32CanonAtom.id := by
    change atom.id = ipnsortIdMap2 canonIpnsortU32AtomId atom.id canonQuicksortU32AtomId quicksortId
      canonIpnsortU32AtomId
    simp [ipnsortIdMap2]
  have hIdQuick : quicksortId = idMap canonQuicksortU32AtomId := by
    have hNe : (canonQuicksortU32AtomId == canonIpnsortU32AtomId) = false := by decide
    simp [idMap, ipnsortIdMap2, hNe]
  have hCode' : ctx ⊢ CodeAtomLoaded ipnsortU32CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hIdSelf (by decide) hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded ipnsortU32CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hIdSelf hRels)
  have hQuick' : ctx ⊢ FnSpecAt onExit (pl'.atomAddr canonQuicksortU32AtomId)
      (quicksortU32Spec xs none (ipnsortLimit xs.length) stackNeed) := by
    simpa [pl', pullPlacement0_atomAddr, ← hIdQuick] using hQuick
  have hRes := ruststd_ipnsort_u32_canon_fnSpecAt (onExit := onExit) (pl := pl') (ctx := ctx)
    xs stackNeed hCode' hVen' hQuick'
  simpa [pl', pullPlacement0_atomAddr, ← hIdSelf] using hRes

/-- Placement-generic `AbiCallOk` wrapper for any `CodeAtom` matching `isIpnsortU32Atom`. -/
public theorem ruststd_ipnsort_u32_abi_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (quicksortId : AtomId) (xs : List (BitVec 32)) (stackNeed : Nat)
    (hMatch : isIpnsortU32Atom atom quicksortId = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortId)
      (quicksortU32Spec xs none (ipnsortLimit xs.length) stackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (ipnsortU32Spec xs stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_ipnsort_u32_fnSpecAt atom quicksortId xs stackNeed hMatch hCode hVen hQuick)

end VerifiedLibraries.RustStd.Sort
