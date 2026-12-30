/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU64Merge
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# `core::slice::sort::stable::drift::sort<u64/usize>` — Natural Run Creation (`create_run`)

Proves `create_run` (`blocks 5..7, 10..13, 42..62 → 14`) of `driftSortU64_l2` on ProofLib V5
(Tier 0 `MidProg` with pure `BufReaches` for the descending scan `B50`, ascending scan `B54`,
and in-place reverse `B61` inner loops).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp

public section

private theorem bv64_shl3_cr (n : Nat) (hBound : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq]
  omega

private theorem bv64_add_p8_cr (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (8 * k)) + 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  have hk : 8 * (k + 1) = 8 * k + 8 := by omega
  rw [hk, BitVec.ofNat_add]

private theorem bv64_add_m8_cr (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (8 * (k - 1)) := by
  have hEq : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 1)) + 8#64 := by
    have hk' : 8 * k = 8 * (k - 1) + 8 := by omega
    rw [hk', BitVec.ofNat_add]
  rw [hEq, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_rev_end_eq (ptr : BitVec 64) {scanPos rLen : Nat}
    (hPos : 1 ≤ rLen) (hBound : 8 * (scanPos + rLen) < 2 ^ 64) :
    (ptr - 8#64) + (BitVec.ofNat 64 (8 * rLen) + BitVec.ofNat 64 (8 * scanPos)) =
      (ptr + BitVec.ofNat 64 (8 * scanPos)) + BitVec.ofNat 64 (8 * (rLen - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * rLen) + BitVec.ofNat 64 (8 * scanPos) =
      8#64 + (BitVec.ofNat 64 (8 * scanPos) + BitVec.ofNat 64 (8 * (rLen - 1))) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * rLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * scanPos < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (rLen - 1) < 2 ^ 64)]
    omega
  rw [h1, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc]

private theorem u64Array_split3_run (ptr : BitVec 64) (pref runSeg tail : List (BitVec 64))
    (hBound : 8 * (pref.length + runSeg.length + tail.length) ≤ 2 ^ 64) :
    ptsTo ptr .full (u64ListBytes (pref ++ runSeg ++ tail)) =
      (ptsTo ptr .full (u64ListBytes pref) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * pref.length)) .full (u64ListBytes runSeg) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * (pref.length + runSeg.length))) .full (u64ListBytes tail)) := by
  have h1 := u64Array_split_at ptr .full (pref ++ runSeg ++ tail) pref.length (by simp) (by simp; omega)
  have h1t : (pref ++ runSeg ++ tail).take pref.length = pref := by simp [List.append_assoc]
  have h1d : (pref ++ runSeg ++ tail).drop pref.length = runSeg ++ tail := by simp [List.append_assoc]
  rw [h1t, h1d] at h1
  have h2 := u64Array_split_at (ptr + BitVec.ofNat 64 (8 * pref.length)) .full (runSeg ++ tail)
    runSeg.length (by simp) (by simp; omega)
  have h2t : (runSeg ++ tail).take runSeg.length = runSeg := List.take_left
  have h2d : (runSeg ++ tail).drop runSeg.length = tail := List.drop_left
  rw [h2t, h2d] at h2
  have haddr : (ptr + BitVec.ofNat 64 (8 * pref.length)) + BitVec.ofNat 64 (8 * runSeg.length) =
      ptr + BitVec.ofNat 64 (8 * (pref.length + runSeg.length)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr] at h2
  rw [h1, h2]

private theorem pairwise_desc_of_forall {xs : List (BitVec 64)} {rLen : Nat}
    (hLe : rLen ≤ xs.length)
    (hDesc : ∀ i j (hi : i < rLen) (hj : j < rLen), i < j →
      (xs[j]'(by omega)).toNat < (xs[i]'(by omega)).toNat) :
    (xs.take rLen).Pairwise (fun a b => b.toNat < a.toNat) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_take, Nat.min_eq_left hLe] at hi hj
  simp only [List.getElem_take]
  exact hDesc i j hi hj hij

private theorem sorted_asc_of_forall {xs : List (BitVec 64)} {rLen : Nat}
    (hLe : rLen ≤ xs.length)
    (hAsc : ∀ i j (hi : i < rLen) (hj : j < rLen), i < j →
      (xs[i]'(by omega)).toNat ≤ (xs[j]'(by omega)).toNat) :
    SortedByKey BitVec.toNat (xs.take rLen) := by
  rw [SortedByKey.iff_getElem]
  intro i j hi hj hij
  simp only [List.length_take, Nat.min_eq_left hLe] at hi hj
  simp only [List.getElem_take]
  exact hAsc i j hi hj hij

/-- Pure `BufReaches` proof for strictly descending run scan (`B50 → B51 → B52/B56 → B57`). -/
private theorem driftSortU64_desc_scan_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (runPtr cmpPtr curRunWord : BitVec 64)
    (scLen len scanPos top : Nat)
    (remSlice : List (BitVec 64))
    (hRemGt2 : 2 < remSlice.length)
    (hRemBound : 8 * remSlice.length ≤ 2 ^ 48)
    (hLt01 : (remSlice[1]'(by omega)).toNat < (remSlice[0]'(by omega)).toNat) :
    BufReaches (promoteFn driftSortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ rLen : Nat,
          2 ≤ rLen ∧ rLen ≤ remSlice.length ∧
          (remSlice.take rLen).Pairwise (fun a b => b.toNat < a.toNat) ∧
          out = .jump 57
            [.int .w64 runPtr,
             .int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (ab 0 + 720#64),
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 cmpPtr,
             .int .w64 (BitVec.ofNat 64 scanPos),
             .int .w64 curRunWord,
             .int .w64 (BitVec.ofNat 64 top),
             .int .w64 (BitVec.ofNat 64 remSlice.length),
             .int .w64 (remSlice[1]'(by omega)),
             .int .w64 (remSlice[0]'(by omega)),
             .int .w64 (BitVec.ofNat 64 rLen)] [] ∧
          m' = [BufCell.init runPtr .full (u64ListBytes remSlice)])
      50
      [.int .w64 runPtr,
       .int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 scanPos),
       .int .w64 curRunWord,
       .int .w64 (BitVec.ofNat 64 top),
       .int .w64 (BitVec.ofNat 64 remSlice.length),
       .int .w64 (remSlice[1]'(by omega)),
       .int .w64 (remSlice[0]'(by omega)),
       .int .w64 (BitVec.ofNat 64 2),
       .int .w64 (remSlice[1]'(by omega))]
      []
      [BufCell.init runPtr .full (u64ListBytes remSlice)] := by
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun n vs rs m =>
    ∃ (k : Nat) (hk2 : 2 ≤ k) (hkLt : k < remSlice.length),
      n = remSlice.length - k ∧
      (∀ i j (hi : i < k) (hj : j < k), i < j →
        (remSlice[j]'(by omega)).toNat < (remSlice[i]'(by omega)).toNat) ∧
      vs = [.int .w64 runPtr,
            .int .w64 (BitVec.ofNat 64 scLen),
            .int .w64 (ab 0 + 720#64),
            .int .w64 (BitVec.ofNat 64 len),
            .int .w64 cmpPtr,
            .int .w64 (BitVec.ofNat 64 scanPos),
            .int .w64 curRunWord,
            .int .w64 (BitVec.ofNat 64 top),
            .int .w64 (BitVec.ofNat 64 remSlice.length),
            .int .w64 (remSlice[1]'(by omega)),
            .int .w64 (remSlice[0]'(by omega)),
            .int .w64 (BitVec.ofNat 64 k),
            .int .w64 (remSlice[k - 1]'(by omega))] ∧
      rs = [] ∧
      m = [BufCell.init runPtr .full (u64ListBytes remSlice)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ rLen : Nat,
      2 ≤ rLen ∧ rLen ≤ remSlice.length ∧
      (remSlice.take rLen).Pairwise (fun a b => b.toNat < a.toNat) ∧
      out = .jump 57
        [.int .w64 runPtr,
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (BitVec.ofNat 64 remSlice.length),
         .int .w64 (remSlice[1]'(by omega)),
         .int .w64 (remSlice[0]'(by omega)),
         .int .w64 (BitVec.ofNat 64 rLen)] [] ∧
      m' = [BufCell.init runPtr .full (u64ListBytes remSlice)]
  have hLoop := BufReaches.loop_nat (raw := BufRawSem.empty)
    (pfn := promoteFn driftSortU64_l2 Mem2RegPlan.empty)
    (symAddr := symAddr) (ab := ab) (tls := tls) 50 Inv Stop (by
    intro n vs rs m ih ⟨k, hk2, hkLt, hn, hDesc, hVs, hRs, hM⟩
    subst hVs hRs hM
    buf_enter
    buf_pure 3
    have hShl := bv64_shl3_cr k (by omega)
    buf_load 0
    · exact bufCell_read_u64List_addr runPtr _ .full remSlice (by rw [hShl]) hkLt (by omega)
    buf_pure 1
    by_cases hStop : (remSlice[k - 1]'(by omega)).toNat ≤ (remSlice[k]'hkLt).toNat
    · have hUleT : (remSlice[k - 1]'(by omega)).ule (remSlice[k]'hkLt) = true := by
        simp [BitVec.ule, hStop]
      rw [hUleT]
      buf_branch
      · exact BufReaches.done _ _ _ _ ⟨k, hk2, by omega, pairwise_desc_of_forall (by omega) hDesc, rfl, rfl⟩
      · rename_i hC; exact absurd rfl hC
    · have hUleF : (remSlice[k - 1]'(by omega)).ule (remSlice[k]'hkLt) = false := by
        simp [BitVec.ule]; omega
      rw [hUleF]
      buf_branch
      · rename_i hC; exact Bool.noConfusion hC
      · buf_enter
        buf_pure 5
        have hDesc' : ∀ i j (hi : i < k + 1) (hj : j < k + 1), i < j →
            (remSlice[j]'(by omega)).toNat < (remSlice[i]'(by omega)).toNat := by
          intro i j hi hj hij
          by_cases hjK : j = k
          · subst j
            by_cases hiPrev : i = k - 1
            · subst i; omega
            · have h1 := hDesc i (k - 1) (by omega) (by omega) (by omega)
              omega
          · exact hDesc i j (by omega) (by omega) hij
        have hAdd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
        rw [hAdd1]
        by_cases hEnd : k + 1 = remSlice.length
        · have hNeF : (BitVec.ofNat 64 remSlice.length != BitVec.ofNat 64 (k + 1)) = false := by
            rw [hEnd]; exact bne_self_eq_false _
          rw [hNeF]
          buf_branch
          · rename_i hC; exact Bool.noConfusion hC
          · buf_enter; buf_br
            buf_enter; buf_pure 2; buf_br
            refine BufReaches.done _ _ _ _ ⟨remSlice.length, by omega, Nat.le_refl _,
              pairwise_desc_of_forall (Nat.le_refl _) (fun i j hi hj hij => hDesc' i j (by omega) (by omega) hij),
              by simp, rfl⟩
        · have hNeT : (BitVec.ofNat 64 remSlice.length != BitVec.ofNat 64 (k + 1)) = true := by
            rw [bne_iff_ne]; intro hEq
            have h1 := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h1
            omega
          rw [hNeT]
          buf_branch
          · exact ih (remSlice.length - (k + 1)) (by omega) _ _ _
              ⟨k + 1, by omega, by omega, rfl, hDesc', by simp, rfl, rfl⟩
          · rename_i hC; exact absurd rfl hC)
  exact hLoop (remSlice.length - 2) _ _ _ ⟨2, Nat.le_refl _, hRemGt2, rfl,
    fun i j hi hj hij => by
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0 hj1; exact hLt01, rfl, rfl, rfl⟩

/-- Pure `BufReaches` proof for weakly ascending run scan (`B54 → B55 → B56 → B57`). -/
private theorem driftSortU64_asc_scan_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (runPtr cmpPtr curRunWord : BitVec 64)
    (scLen len scanPos top : Nat)
    (remSlice : List (BitVec 64))
    (hRemGt2 : 2 < remSlice.length)
    (hRemBound : 8 * remSlice.length ≤ 2 ^ 48)
    (hLe01 : (remSlice[0]'(by omega)).toNat ≤ (remSlice[1]'(by omega)).toNat) :
    BufReaches (promoteFn driftSortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ rLen : Nat,
          2 ≤ rLen ∧ rLen ≤ remSlice.length ∧
          SortedByKey BitVec.toNat (remSlice.take rLen) ∧
          out = .jump 57
            [.int .w64 runPtr,
             .int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (ab 0 + 720#64),
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 cmpPtr,
             .int .w64 (BitVec.ofNat 64 scanPos),
             .int .w64 curRunWord,
             .int .w64 (BitVec.ofNat 64 top),
             .int .w64 (BitVec.ofNat 64 remSlice.length),
             .int .w64 (remSlice[1]'(by omega)),
             .int .w64 (remSlice[0]'(by omega)),
             .int .w64 (BitVec.ofNat 64 rLen)] [] ∧
          m' = [BufCell.init runPtr .full (u64ListBytes remSlice)])
      54
      [.int .w64 runPtr,
       .int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 scanPos),
       .int .w64 curRunWord,
       .int .w64 (BitVec.ofNat 64 top),
       .int .w64 (BitVec.ofNat 64 remSlice.length),
       .int .w64 (remSlice[1]'(by omega)),
       .int .w64 (remSlice[0]'(by omega)),
       .int .w64 (BitVec.ofNat 64 2),
       .int .w64 (remSlice[1]'(by omega))]
      []
      [BufCell.init runPtr .full (u64ListBytes remSlice)] := by
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun n vs rs m =>
    ∃ (k : Nat) (hk2 : 2 ≤ k) (hkLt : k < remSlice.length),
      n = remSlice.length - k ∧
      (∀ i j (hi : i < k) (hj : j < k), i < j →
        (remSlice[i]'(by omega)).toNat ≤ (remSlice[j]'(by omega)).toNat) ∧
      vs = [.int .w64 runPtr,
            .int .w64 (BitVec.ofNat 64 scLen),
            .int .w64 (ab 0 + 720#64),
            .int .w64 (BitVec.ofNat 64 len),
            .int .w64 cmpPtr,
            .int .w64 (BitVec.ofNat 64 scanPos),
            .int .w64 curRunWord,
            .int .w64 (BitVec.ofNat 64 top),
            .int .w64 (BitVec.ofNat 64 remSlice.length),
            .int .w64 (remSlice[1]'(by omega)),
            .int .w64 (remSlice[0]'(by omega)),
            .int .w64 (BitVec.ofNat 64 k),
            .int .w64 (remSlice[k - 1]'(by omega))] ∧
      rs = [] ∧
      m = [BufCell.init runPtr .full (u64ListBytes remSlice)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ rLen : Nat,
      2 ≤ rLen ∧ rLen ≤ remSlice.length ∧
      SortedByKey BitVec.toNat (remSlice.take rLen) ∧
      out = .jump 57
        [.int .w64 runPtr,
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (BitVec.ofNat 64 remSlice.length),
         .int .w64 (remSlice[1]'(by omega)),
         .int .w64 (remSlice[0]'(by omega)),
         .int .w64 (BitVec.ofNat 64 rLen)] [] ∧
      m' = [BufCell.init runPtr .full (u64ListBytes remSlice)]
  have hLoop := BufReaches.loop_nat (raw := BufRawSem.empty)
    (pfn := promoteFn driftSortU64_l2 Mem2RegPlan.empty)
    (symAddr := symAddr) (ab := ab) (tls := tls) 54 Inv Stop (by
    intro n vs rs m ih ⟨k, hk2, hkLt, hn, hAsc, hVs, hRs, hM⟩
    subst hVs hRs hM
    buf_enter
    buf_pure 3
    have hShl := bv64_shl3_cr k (by omega)
    buf_load 0
    · exact bufCell_read_u64List_addr runPtr _ .full remSlice (by rw [hShl]) hkLt (by omega)
    buf_pure 1
    by_cases hStop : (remSlice[k]'hkLt).toNat < (remSlice[k - 1]'(by omega)).toNat
    · have hUltT : (remSlice[k]'hkLt).ult (remSlice[k - 1]'(by omega)) = true := by
        simp [BitVec.ult, hStop]
      rw [hUltT]
      buf_branch
      · exact BufReaches.done _ _ _ _ ⟨k, hk2, by omega, sorted_asc_of_forall (by omega) hAsc, rfl, rfl⟩
      · rename_i hC; exact absurd rfl hC
    · have hUltF : (remSlice[k]'hkLt).ult (remSlice[k - 1]'(by omega)) = false := by
        simp [BitVec.ult]; omega
      rw [hUltF]
      buf_branch
      · rename_i hC; exact Bool.noConfusion hC
      · buf_enter
        buf_pure 5
        have hAsc' : ∀ i j (hi : i < k + 1) (hj : j < k + 1), i < j →
            (remSlice[i]'(by omega)).toNat ≤ (remSlice[j]'(by omega)).toNat := by
          intro i j hi hj hij
          by_cases hjK : j = k
          · subst j
            by_cases hiPrev : i = k - 1
            · subst i; omega
            · have h1 := hAsc i (k - 1) (by omega) (by omega) (by omega)
              omega
          · exact hAsc i j (by omega) (by omega) hij
        have hAdd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
        rw [hAdd1]
        by_cases hEnd : k + 1 = remSlice.length
        · have hNeF : (BitVec.ofNat 64 remSlice.length != BitVec.ofNat 64 (k + 1)) = false := by
            rw [hEnd]; exact bne_self_eq_false _
          rw [hNeF]
          buf_branch
          · rename_i hC; exact Bool.noConfusion hC
          · buf_enter; buf_pure 2; buf_br
            refine BufReaches.done _ _ _ _ ⟨remSlice.length, by omega, Nat.le_refl _,
              sorted_asc_of_forall (Nat.le_refl _) (fun i j hi hj hij => hAsc' i j (by omega) (by omega) hij),
              by simp, rfl⟩
        · have hNeT : (BitVec.ofNat 64 remSlice.length != BitVec.ofNat 64 (k + 1)) = true := by
            rw [bne_iff_ne]; intro hEq
            have h1 := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h1
            omega
          rw [hNeT]
          buf_branch
          · exact ih (remSlice.length - (k + 1)) (by omega) _ _ _
              ⟨k + 1, by omega, by omega, rfl, hAsc', by simp, rfl, rfl⟩
          · rename_i hC; exact absurd rfl hC)
  exact hLoop (remSlice.length - 2) _ _ _ ⟨2, Nat.le_refl _, hRemGt2, rfl,
    fun i j hi hj hij => by
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0 hj1; exact hLe01, rfl, rfl, rfl⟩

/-- Pure `BufReaches` proof for in-place reverse loop (`B61 → B62 → B12`). -/
private theorem driftSortU64_reverse_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (runPtr cmpPtr curRunWord : BitVec 64)
    (scLen len scanPos top : Nat)
    (orig : List (BitVec 64))
    (hLen2 : 2 ≤ orig.length)
    (hBound : 8 * orig.length ≤ 2 ^ 48) :
    BufReaches (promoteFn driftSortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        out = .jump 12
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 top),
           .int .w64 (BitVec.ofNat 64 orig.length)] [] ∧
        m' = [BufCell.init runPtr .full (u64ListBytes orig.reverse)])
      61
      [.int .w64 (runPtr + BitVec.ofNat 64 (8 * 0)),
       .int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 scanPos),
       .int .w64 curRunWord,
       .int .w64 (BitVec.ofNat 64 top),
       .int .w64 (BitVec.ofNat 64 (orig.length / 2)),
       .int .w64 (runPtr + BitVec.ofNat 64 (8 * (orig.length - 1 - 0))),
       .int .w64 (BitVec.ofNat 64 orig.length)]
      []
      [BufCell.init runPtr .full (u64ListBytes orig)] := by
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun remSwaps vs rs m =>
    ∃ (k : Nat) (seg : List (BitVec 64)) (hSegLen : seg.length = orig.length),
      remSwaps = orig.length / 2 - k ∧ 1 ≤ remSwaps ∧ k < orig.length / 2 ∧
      (∀ idx (h : idx < orig.length),
        seg[idx]'(by omega) =
          if idx < k ∨ orig.length - k ≤ idx then orig[orig.length - 1 - idx]'(by omega)
          else orig[idx]'h) ∧
      vs = [.int .w64 (runPtr + BitVec.ofNat 64 (8 * k)),
            .int .w64 (BitVec.ofNat 64 scLen),
            .int .w64 (ab 0 + 720#64),
            .int .w64 (BitVec.ofNat 64 len),
            .int .w64 cmpPtr,
            .int .w64 (BitVec.ofNat 64 scanPos),
            .int .w64 curRunWord,
            .int .w64 (BitVec.ofNat 64 top),
            .int .w64 (BitVec.ofNat 64 remSwaps),
            .int .w64 (runPtr + BitVec.ofNat 64 (8 * (orig.length - 1 - k))),
            .int .w64 (BitVec.ofNat 64 orig.length)] ∧
      rs = [] ∧
      m = [BufCell.init runPtr .full (u64ListBytes seg)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 12
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 scanPos),
       .int .w64 curRunWord,
       .int .w64 (BitVec.ofNat 64 top),
       .int .w64 (BitVec.ofNat 64 orig.length)] [] ∧
    m' = [BufCell.init runPtr .full (u64ListBytes orig.reverse)]
  have hLoop := BufReaches.loop_nat (raw := BufRawSem.empty)
    (pfn := promoteFn driftSortU64_l2 Mem2RegPlan.empty)
    (symAddr := symAddr) (ab := ab) (tls := tls) 61 Inv Stop (by
    intro remSwaps vs rs m ih ⟨k, seg, hSegLen, hremEq, hrem1, hkLt, hInv, hVs, hRs, hM⟩
    subst hVs hRs hM
    buf_enter
    buf_load 0
    · exact bufCell_read_u64List_addr runPtr _ .full seg rfl (by omega) (by omega)
    buf_load 0
    · exact bufCell_read_u64List_addr runPtr _ .full seg rfl (by omega) (by omega)
    buf_pure 4
    buf_store 0
    · exact bufCell_write_u64List_addr runPtr _ seg (seg[orig.length - 1 - k]'(by omega)) rfl (by omega) (by omega)
    buf_pure 2
    buf_store 0
    · exact bufCell_write_u64List_addr runPtr _ (seg.set k (seg[orig.length - 1 - k]'(by omega)))
        (seg[k]'(by omega)) rfl (by simp; omega) (by simp; omega)
    buf_pure 1
    let seg' := (seg.set k (seg[orig.length - 1 - k]'(by omega))).set (orig.length - 1 - k) (seg[k]'(by omega))
    have hSegLen' : seg'.length = orig.length := by simp [seg', hSegLen]
    have hSegK : seg[k]'(by omega) = orig[k]'(by omega) := by
      have h := hInv k (by omega)
      have hnot : ¬ (k < k ∨ orig.length - k ≤ k) := by omega
      simp only [hnot, ↓reduceIte] at h; exact h
    have hSegR : seg[orig.length - 1 - k]'(by omega) = orig[orig.length - 1 - k]'(by omega) := by
      have h := hInv (orig.length - 1 - k) (by omega)
      have hnot : ¬ (orig.length - 1 - k < k ∨ orig.length - k ≤ orig.length - 1 - k) := by omega
      simp only [hnot, ↓reduceIte] at h; exact h
    have hInv' : ∀ idx (h : idx < orig.length),
        seg'[idx]'(by omega) =
          if idx < k + 1 ∨ orig.length - (k + 1) ≤ idx then orig[orig.length - 1 - idx]'(by omega)
          else orig[idx]'h := by
      intro idx hidx
      dsimp only [seg']
      by_cases hRight : idx = orig.length - 1 - k
      · subst hRight
        rw [List.getElem_set_self]
        have hCond : orig.length - 1 - k < k + 1 ∨ orig.length - (k + 1) ≤ orig.length - 1 - k := by omega
        simp only [hCond, ↓reduceIte, hSegK]
        congr 1; omega
      · rw [List.getElem_set_ne (by omega)]
        by_cases hLeft : idx = k
        · subst idx
          rw [List.getElem_set_self]
          have hCond : k < k + 1 ∨ orig.length - (k + 1) ≤ k := by omega
          simp only [hCond, ↓reduceIte, hSegR]
        · rw [List.getElem_set_ne (by omega)]
          have h := hInv idx hidx
          have hEquiv : (idx < k ∨ orig.length - k ≤ idx) ↔ (idx < k + 1 ∨ orig.length - (k + 1) ≤ idx) := by omega
          by_cases hC : idx < k ∨ orig.length - k ≤ idx
          · have hC' := hEquiv.mp hC
            simp only [hC, hC', ↓reduceIte] at h ⊢; exact h
          · have hC' : ¬ (idx < k + 1 ∨ orig.length - (k + 1) ≤ idx) := fun x => hC (hEquiv.mpr x)
            simp only [hC, hC', ↓reduceIte] at h ⊢; exact h
    have hSub1 : BitVec.ofNat 64 remSwaps - 1#64 = BitVec.ofNat 64 (remSwaps - 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : remSwaps < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : remSwaps - 1 < 2 ^ 64)]
      omega
    have hLNext := bv64_add_p8_cr runPtr k
    have hRNext : (runPtr + BitVec.ofNat 64 (8 * (orig.length - 1 - k))) + 0xfffffffffffffff8#64 =
        runPtr + BitVec.ofNat 64 (8 * (orig.length - 1 - (k + 1))) := by
      have h := bv64_add_m8_cr runPtr (k := orig.length - 1 - k) (by omega)
      have heq : orig.length - 1 - k - 1 = orig.length - 1 - (k + 1) := by omega
      rw [heq] at h; exact h
    rw [hSub1, hLNext, hRNext]
    by_cases hDone : remSwaps = 1
    · subst hDone
      have hNeF : ((1#64 : BitVec 64) != 1#64) = false := by decide
      rw [hNeF]
      buf_branch
      · rename_i hC; exact Bool.noConfusion hC
      · buf_enter; buf_br
        have hRevEq : seg' = orig.reverse := by
          apply List.ext_getElem (by simp [hSegLen'])
          intro idx h1 h2
          rw [hInv' idx (by omega), List.getElem_reverse]
          by_cases hC : idx < k + 1 ∨ orig.length - (k + 1) ≤ idx
          · simp only [hC, ↓reduceIte]
          · simp only [hC, ↓reduceIte]
            congr 1; omega
        exact BufReaches.done _ _ _ _ ⟨rfl, by simp [seg', hRevEq]⟩
    · have hNeT : (BitVec.ofNat 64 remSwaps != 1#64) = true := by
        rw [bne_iff_ne]; intro hEq
        have h1 := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : remSwaps < 2 ^ 64)] at h1
        omega
      rw [hNeT]
      buf_branch
      · exact ih (remSwaps - 1) (by omega) _ _ _
          ⟨k + 1, seg', hSegLen', by omega, by omega, by omega, hInv', rfl, rfl, rfl⟩
      · rename_i hC; exact absurd rfl hC)
  exact hLoop (orig.length / 2) _ _ _ ⟨0, orig, rfl, by omega, by omega, by omega,
    fun idx h => by simp [Nat.not_lt_zero, Nat.sub_zero, Nat.not_le.mpr h], rfl, rfl, rfl⟩

/-- Complete `create_run` proof (`B5 → B14`).
    Only requires `hQsortSmall` when `eager = true` (zero dependency on general `quicksort`!). -/
theorem driftSortU64_create_run_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool}
    {ptr scratchPtr cmpPtr scale curRunWord : BitVec 64}
    {pref remSlice : List (BitVec 64)}
    {scLen minGood top : Nat}
    {F : SepProp}
    (hP1 : P.fns 1 = none)
    (hQsortSmall : eager = true →
      ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
        ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU64Spec ys sc)))
    (hRemPos : 1 ≤ remSlice.length)
    (hLenBound : pref.length + remSlice.length < 2 ^ 30)
    (hMinGoodPos : 1 ≤ minGood) (hMinGoodLeSc : minGood ≤ scLen)
    (hScGe48 : 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hCont14 :
      ∀ (nextRun : DriftStackRun (BitVec 64)),
        DriftStackRunValid BitVec.toNat eager scLen nextRun →
        nextRun.orig.length ≤ remSlice.length →
        nextRun.orig = remSlice.take nextRun.orig.length →
        (ptsTo ptr .full (u64ListBytes (pref ++ nextRun.cur ++ remSlice.drop nextRun.orig.length)) ∗
         ptsToUninit scratchPtr (8 * scLen) ∗
         driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale (pref.length + remSlice.length) scLen minGood eager ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU64_l2 ab post tailPost onExit 14
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 (pref.length + remSlice.length)),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 pref.length),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 top),
           .int .w64 (driftRunWord nextRun.orig.length nextRun.sorted)]) :
    (ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale (pref.length + remSlice.length) scLen minGood eager ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 5
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 (pref.length + remSlice.length)),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 pref.length),
       .int .w64 curRunWord,
       .int .w64 (BitVec.ofNat 64 top),
       .int .w64 (BitVec.ofNat 64 remSlice.length)] := by
  let len := pref.length + remSlice.length
  let scanPos := pref.length
  let runPtr := ptr + BitVec.ofNat 64 (8 * scanPos)
  -- Shared B12 handler (already-sorted run of length `rLen`, `1 ≤ rLen ≤ remSlice.length`)
  have hBlk12 : ∀ (rLen : Nat) (curSeg : List (BitVec 64)),
      1 ≤ rLen → rLen ≤ remSlice.length →
      StableSortedByKey BitVec.toNat (remSlice.take rLen) curSeg →
      (ptsTo ptr .full (u64ListBytes (pref ++ curSeg ++ remSlice.drop rLen)) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 12
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (BitVec.ofNat 64 rLen)] := by
    intro rLen curSeg h1 hLe hSt
    prog_enter
    prog_steps_block
    have hMkT := driftRunWord_make_true (rLen := rLen) (by omega)
    rw [hMkT]
    let nr : DriftStackRun (BitVec 64) :=
      { orig := remSlice.take rLen, cur := curSeg, sorted := true }
    have hNrLen : nr.orig.length = rLen := by simp [nr, List.length_take]; omega
    have hNrValid : DriftStackRunValid BitVec.toNat eager scLen nr :=
      ⟨by omega, fun _ => hSt, fun h => Bool.noConfusion h⟩
    have hC := hCont14 nr hNrValid (by omega) (by simp [nr, hNrLen])
    rw [hNrLen] at hC
    exact hC
  -- Shared B6 handler (short/fallback run: eager → B7 small quicksort; lazy → B13 unsorted run)
  have hBlk6 :
      (ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 6
        [.int .w64 runPtr,
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (BitVec.ofNat 64 remSlice.length)] := by
    dsimp only [driftSortU64FixedSlots]
    prog_enter
    prog_pure_n 1; prog_load; prog_pure_n 5
    cases hEag : eager with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hCondT : ((BitVec.zeroExtend 64 (0#32 : BitVec 32) &&& 1#64) == 0#64) = true := by decide
      rw [hCondT]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      -- Enter B13: unsorted run of length min(rem, minGood)
      prog_enter
      prog_pure_n 1; prog_load; prog_pure_n 4
      have hCmp : (BitVec.ofNat 64 remSlice.length).ult (BitVec.ofNat 64 minGood) =
          decide (remSlice.length < minGood) := by
        simp [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
      let rLen := if remSlice.length < minGood then remSlice.length else minGood
      have hSel : (if (BitVec.ofNat 64 remSlice.length).ult (BitVec.ofNat 64 minGood) = true
          then BitVec.ofNat 64 remSlice.length else BitVec.ofNat 64 minGood) =
          BitVec.ofNat 64 rLen := by
        rw [hCmp]; dsimp only [rLen]; by_cases h : remSlice.length < minGood <;> simp [h]
      rw [hSel]
      have hr1 : 1 ≤ rLen := by dsimp only [rLen]; split <;> omega
      have hrRem : rLen ≤ remSlice.length := by dsimp only [rLen]; split <;> omega
      have hrSc : rLen ≤ scLen := by dsimp only [rLen]; split <;> omega
      have hMkF := driftRunWord_make_false (rLen := rLen) (by omega)
      rw [hMkF]
      dsimp only [wpOps, wpTerm, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      let nr : DriftStackRun (BitVec 64) :=
        { orig := remSlice.take rLen, cur := remSlice.take rLen, sorted := false }
      have hNrLen : nr.orig.length = rLen := by simp [nr, List.length_take]; omega
      have hNrValid : DriftStackRunValid BitVec.toNat eager scLen nr := by
        rw [hEag]
        exact ⟨by omega, fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl, by omega⟩⟩
      have hC := hCont14 nr hNrValid (by omega) (by simp [nr, hNrLen])
      rw [hNrLen] at hC
      refine Entails.trans ?_ hC
      have hRejoin : pref ++ remSlice.take rLen ++ remSlice.drop rLen = pref ++ remSlice := by
        rw [List.append_assoc, List.take_append_drop]
      dsimp only [driftSortU64FixedSlots, nr]
      rw [hEag, hRejoin]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
    | true =>
      simp only [↓reduceIte]
      have hCondF : ((BitVec.zeroExtend 64 (1#32 : BitVec 32) &&& 1#64) == 0#64) = false := by decide
      rw [hCondF]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      -- Enter B7: small quicksort on min(rem, 32)
      prog_enter
      prog_pure_n 10; prog_load
      prog_pure_n 3; prog_load
      prog_pure_n 1; prog_load
      prog_pure_n 9
      let rLen := if remSlice.length < 32 then remSlice.length else 32
      have hr1 : 1 ≤ rLen := by dsimp only [rLen]; split <;> omega
      have hr32 : rLen ≤ 32 := by dsimp only [rLen]; split <;> omega
      have hrRem : rLen ≤ remSlice.length := by dsimp only [rLen]; split <;> omega
      have hCmp32 : (BitVec.ofNat 64 remSlice.length).ult 32#64 = decide (remSlice.length < 32) := by
        simp [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64)]
      have hSel32 : (if (BitVec.ofNat 64 remSlice.length).ult 32#64 = true
          then BitVec.ofNat 64 remSlice.length else 32#64) = BitVec.ofNat 64 rLen := by
        rw [hCmp32]; dsimp only [rLen]; by_cases h : remSlice.length < 32 <;> simp [h]
      rw [hSel32]
      have hSplit : ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) =
          (ptsTo ptr .full (u64ListBytes pref) ∗
           ptsTo runPtr .full (u64ListBytes (remSlice.take rLen)) ∗
           ptsTo (ptr + BitVec.ofNat 64 (8 * (pref.length + rLen))) .full
             (u64ListBytes (remSlice.drop rLen))) := by
        have h := u64Array_split3_run ptr pref (remSlice.take rLen) (remSlice.drop rLen)
          (by simp [List.length_take, List.length_drop]; omega)
        have hEq : pref ++ remSlice.take rLen ++ remSlice.drop rLen = pref ++ remSlice := by
          rw [List.append_assoc, List.take_append_drop]
        have hTL : (remSlice.take rLen).length = rLen := by simp [List.length_take]; omega
        rw [hEq, hTL] at h; exact h
      rw [hSplit]
      have hQs := hQsortSmall hEag (remSlice.take rLen) scLen (by simp [List.length_take]; omega)
      prog_ext_call! hQs => _
      · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
        have hTL : (remSlice.take rLen).length = rLen := by simp [List.length_take]; omega
        rw [hTL]
        exact ⟨rfl, hr32, rfl, fun _ => by omega, hScBound⟩
      · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
        refine Entails.trans (by sep_perm) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun sortedSeg => ?_
        refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
        refine pure_sepConj_elim_left fun hSt => ?_
        have hSLen : sortedSeg.length = rLen := by
          have := StableSortedByKey.length_eq hSt; simp [List.length_take] at this; omega
        prog_steps_block
        have hMkT := driftRunWord_make_true (rLen := rLen) (by omega)
        rw [hMkT]
        let nr : DriftStackRun (BitVec 64) :=
          { orig := remSlice.take rLen, cur := sortedSeg, sorted := true }
        have hNrLen : nr.orig.length = rLen := by simp [nr, List.length_take]; omega
        have hNrValid : DriftStackRunValid BitVec.toNat eager scLen nr := by
          rw [hEag]
          exact ⟨by omega, fun _ => hSt, fun h => Bool.noConfusion h⟩
        have hC := hCont14 nr hNrValid (by omega) (by simp [nr, hNrLen])
        rw [hNrLen] at hC
        have hSplit' := u64Array_split3_run ptr pref sortedSeg (remSlice.drop rLen)
          (by rw [hSLen]; simp [List.length_drop]; omega)
        rw [hSLen] at hSplit'
        refine Entails.trans ?_ hC
        dsimp only [driftSortU64FixedSlots, nr]
        rw [hEag, hSplit']; simp only [↓reduceIte]; sep_perm
  -- Shared B60 handler (in-place reverse of strictly descending `remSlice.take rLen`)
  have hBlk60 : ∀ (rLen : Nat),
      2 ≤ rLen → rLen ≤ remSlice.length →
      (remSlice.take rLen).Pairwise (fun a b => b.toNat < a.toNat) →
      (ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 60
        [.int .w64 runPtr,
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (BitVec.ofNat 64 (rLen / 2)),
         .int .w64 (BitVec.ofNat 64 rLen)] := by
    intro rLen hr2 hrLe hDesc
    dsimp only [driftSortU64FixedSlots]
    prog_enter
    prog_steps_block
    have hShlR := bv64_shl3_cr rLen (by omega)
    have hShlS := bv64_shl3_cr scanPos (by omega)
    have hRevEnd := bv64_rev_end_eq ptr (scanPos := scanPos) (rLen := rLen) (by omega) (by omega)
    rw [hShlR, hShlS, hRevEnd]
    have hTL : (remSlice.take rLen).length = rLen := by simp [List.length_take]; omega
    have hBuf := driftSortU64_reverse_buf ext.symAddr ab cfg.tlsBase runPtr cmpPtr curRunWord
      scLen len scanPos top (remSlice.take rLen) (by omega) (by omega)
    simp only [hTL, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at hBuf
    have hSplit : ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) =
        (ptsTo ptr .full (u64ListBytes pref) ∗
         ptsTo runPtr .full (u64ListBytes (remSlice.take rLen)) ∗
         ptsTo (ptr + BitVec.ofNat 64 (8 * (pref.length + rLen))) .full
           (u64ListBytes (remSlice.drop rLen))) := by
      have h := u64Array_split3_run ptr pref (remSlice.take rLen) (remSlice.drop rLen)
        (by rw [hTL]; simp [List.length_drop]; omega)
      have hEq : pref ++ remSlice.take rLen ++ remSlice.drop rLen = pref ++ remSlice := by
        rw [List.append_assoc, List.take_append_drop]
      rw [hEq, hTL] at h; exact h
    refine Entails.trans ?_ (ds64_wpBlockTerm_of_bufReaches_empty
      (F := ptsTo ptr .full (u64ListBytes pref) ∗
        ptsTo (ptr + BitVec.ofNat 64 (8 * (pref.length + rLen))) .full (u64ListBytes (remSlice.drop rLen)) ∗
        ptsToUninit scratchPtr (8 * scLen) ∗
        driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F)
      hBuf ?_ (fun _ _ _ h => by cases h.1))
    · simp only [interpBufMem, interpBufCell]
      change _ ⊢ ((ptsTo runPtr .full (u64ListBytes (remSlice.take rLen)) ∗ emp) ∗ _)
      rw [hSplit]
      dsimp only [driftSortU64FixedSlots]
      sep_perm
    · rintro _ _ _ _ ⟨hOut, hM'⟩
      injection hOut with hNb hNvs hNrs
      subst hNb hNvs hNrs hM'
      simp only [interpBufMem, interpBufCell]
      change ((ptsTo runPtr .full (u64ListBytes (remSlice.take rLen).reverse) ∗ emp) ∗ _) ⊢ _
      have hStRev : StableSortedByKey BitVec.toNat (remSlice.take rLen) (remSlice.take rLen).reverse :=
        StableSortedByKey.reverse_of_strictly_desc hDesc
      have hSplit' := u64Array_split3_run ptr pref (remSlice.take rLen).reverse (remSlice.drop rLen)
        (by simp [hTL, List.length_drop]; omega)
      simp only [List.length_reverse, hTL] at hSplit'
      refine Entails.trans ?_ (hBlk12 rLen (remSlice.take rLen).reverse (by omega) hrLe hStRev)
      rw [hSplit']; sep_perm
  -- Shared B57 handler (after natural run scan of length `rLen`, `2 ≤ rLen ≤ remSlice.length`)
  have hBlk57 : ∀ (rLen : Nat) (hr2 : 2 ≤ rLen) (hrLe : rLen ≤ remSlice.length),
      (((remSlice[0]'(by omega)).toNat ≤ (remSlice[1]'(by omega)).toNat ∧
        SortedByKey BitVec.toNat (remSlice.take rLen)) ∨
       ((remSlice[1]'(by omega)).toNat < (remSlice[0]'(by omega)).toNat ∧
        (remSlice.take rLen).Pairwise (fun a b => b.toNat < a.toNat))) →
      (ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 57
        [.int .w64 runPtr,
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (BitVec.ofNat 64 remSlice.length),
         .int .w64 (remSlice[1]'(by omega)),
         .int .w64 (remSlice[0]'(by omega)),
         .int .w64 (BitVec.ofNat 64 rLen)] := by
    intro rLen hr2 hrLe hRun
    dsimp only [driftSortU64FixedSlots]
    prog_enter
    prog_pure_n 1; prog_load; prog_pure_n 1
    have hCmpMG : (BitVec.ofNat 64 rLen).ult (BitVec.ofNat 64 minGood) = decide (rLen < minGood) := by
      simp [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
    rw [hCmpMG]
    by_cases hShort : rLen < minGood
    · simp only [hShort, decide_true]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      refine Entails.trans ?_ hBlk6
      dsimp only [driftSortU64FixedSlots]; sep_perm
    · simp only [hShort, decide_false]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      -- B58: test ascending vs descending
      prog_enter
      prog_pure_n 1
      rcases hRun with ⟨hLe01, hAsc⟩ | ⟨hLt01, hDesc⟩
      · have hUleT : (remSlice[0]'(by omega)).ule (remSlice[1]'(by omega)) = true := by
          simp [BitVec.ule, hLe01]
        rw [hUleT]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        have hStAsc : StableSortedByKey BitVec.toNat (remSlice.take rLen) (remSlice.take rLen) :=
          ⟨List.Perm.refl _, hAsc, fun _ => rfl⟩
        refine Entails.trans ?_ (hBlk12 rLen (remSlice.take rLen) (by omega) hrLe hStAsc)
        have hEq : pref ++ remSlice.take rLen ++ remSlice.drop rLen = pref ++ remSlice := by
          rw [List.append_assoc, List.take_append_drop]
        dsimp only [driftSortU64FixedSlots]
        rw [hEq]; sep_perm
      · have hUleF : (remSlice[0]'(by omega)).ule (remSlice[1]'(by omega)) = false := by
          simp [BitVec.ule]; omega
        rw [hUleF]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- B59: half = rLen >>> 1 ≥ 1 → B60
        prog_enter
        prog_pure_n 4
        have hHalfEq : BitVec.ofNat 64 rLen >>> 1 = BitVec.ofNat 64 (rLen / 2) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : rLen < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : rLen / 2 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        have hHalfNe0 : (BitVec.ofNat 64 (rLen / 2) == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro hEq
          have h1 := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : rLen / 2 < 2 ^ 64)] at h1
          omega
        rw [hHalfEq, hHalfNe0]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans ?_ (hBlk60 rLen hr2 hrLe hDesc)
        dsimp only [driftSortU64FixedSlots]; sep_perm
  -- Enter B5
  dsimp only [driftSortU64FixedSlots]
  prog_enter
  prog_pure_n 1; prog_load
  prog_pure_n 4; prog_load
  prog_pure_n 1
  have hShlS := bv64_shl3_cr scanPos (by omega)
  rw [hShlS]
  have hCmpRemMG : (BitVec.ofNat 64 minGood).ule (BitVec.ofNat 64 remSlice.length) =
      decide (minGood ≤ remSlice.length) := by
    simp [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64)]
  rw [hCmpRemMG]
  by_cases hRemGeMG : minGood ≤ remSlice.length
  · simp only [hRemGeMG, decide_true]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    -- Enter B10: check rem ≥ 2
    prog_enter
    prog_pure_n 2
    have hCmp2 : (2#64 : BitVec 64).ule (BitVec.ofNat 64 remSlice.length) =
        decide (2 ≤ remSlice.length) := by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64)]
    rw [hCmp2]
    by_cases hRem2 : 2 ≤ remSlice.length
    · simp only [hRem2, decide_true]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      -- Enter B42: load remSlice[0], remSlice[1]
      have hSplitRem : ptsTo ptr .full (u64ListBytes (pref ++ remSlice)) =
          (ptsTo ptr .full (u64ListBytes pref) ∗
           ptsTo runPtr .full (u64ListBytes remSlice)) := by
        have h := u64Array_split_at ptr .full (pref ++ remSlice) pref.length (by simp) (by simp; omega)
        simpa [runPtr, scanPos] using h
      rw [hSplitRem]
      prog_enter
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo runPtr .full (u64ListBytes remSlice) ∗ _)
        (wpOps_load_u64List (base := runPtr) (dq := .full) (xs := remSlice) (i := 0)
          (by simp [Val.as64, runPtr]) (by omega) ?_)
      prog_pure_n 2
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo runPtr .full (u64ListBytes remSlice) ∗ _)
        (wpOps_load_u64List (base := runPtr) (dq := .full) (xs := remSlice) (i := 1)
          (by dsimp only [Val.as64, runPtr]; rw [BitVec.add_assoc]; congr 1)
          (by omega) ?_)
      prog_pure_n 1
      by_cases hAsc01 : (remSlice[0]'(by omega)).toNat ≤ (remSlice[1]'(by omega)).toNat
      · have hUleT : (remSlice[0]'(by omega)).ule (remSlice[1]'(by omega)) = true := by
          simp [BitVec.ule, hAsc01]
        rw [hUleT]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- Enter B46: check rem ≠ 2
        prog_enter
        prog_pure_n 2
        by_cases hRemEq2 : remSlice.length = 2
        · have hNeF : (BitVec.ofNat 64 remSlice.length != 2#64) = false := by
            rw [hRemEq2]; decide
          rw [hNeF]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- Enter B47: check minGood > 2 (impossible since minGood ≤ rem = 2!)
          prog_enter
          prog_pure_n 1; prog_load; prog_pure_n 2
          have hGt2F : (2#64 : BitVec 64).ult (BitVec.ofNat 64 minGood) = false := by
            simp [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]; omega
          rw [hGt2F]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- B48 → B12
          prog_enter; prog_steps_block
          have hSt2 : StableSortedByKey BitVec.toNat (remSlice.take 2) (remSlice.take 2) :=
            ⟨List.Perm.refl _, sorted_asc_of_forall hRem2 fun i j hi hj hij => by
              have : i = 0 := by omega
              have : j = 1 := by omega
              subst_vars; exact hAsc01, fun _ => rfl⟩
          refine Entails.trans ?_ (hBlk12 2 (remSlice.take 2) (by omega) hRem2 hSt2)
          have hEq : pref ++ remSlice.take 2 ++ remSlice.drop 2 = pref ++ remSlice := by
            rw [List.append_assoc, List.take_append_drop]
          rw [hEq, hSplitRem]
          dsimp only [driftSortU64FixedSlots]; sep_perm
        · have hNeT : (BitVec.ofNat 64 remSlice.length != 2#64) = true := by
            rw [bne_iff_ne]; intro hEq
            have h1 := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64)] at h1
            omega
          rw [hNeT]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- B53 → B54 (BufReaches ascending scan) → B57
          prog_enter; prog_steps_block
          have hBuf := driftSortU64_asc_scan_buf ext.symAddr ab cfg.tlsBase runPtr cmpPtr curRunWord
            scLen len scanPos top remSlice (by omega) (by omega) hAsc01
          refine Entails.trans ?_ (ds64_wpBlockTerm_of_bufReaches_empty
            (F := ptsTo ptr .full (u64ListBytes pref) ∗
              ptsToUninit scratchPtr (8 * scLen) ∗
              driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F)
            hBuf ?_ (fun _ _ _ h => by rcases h with ⟨_, _, _, _, hOut, _⟩; cases hOut))
          · simp only [interpBufMem, interpBufCell]
            change _ ⊢ ((ptsTo runPtr .full (u64ListBytes remSlice) ∗ emp) ∗ _)
            dsimp only [driftSortU64FixedSlots]; sep_perm
          · rintro _ _ _ _ ⟨rLen, hr2, hrLe, hAsc, hOut, hM'⟩
            injection hOut with hNb hNvs hNrs
            subst hNb hNvs hNrs hM'
            simp only [interpBufMem, interpBufCell]
            change ((ptsTo runPtr .full (u64ListBytes remSlice) ∗ emp) ∗ _) ⊢ _
            refine Entails.trans ?_ (hBlk57 rLen hr2 hrLe (Or.inl ⟨hAsc01, hAsc⟩))
            rw [hSplitRem]; sep_perm
      · -- Strictly descending: remSlice[1] < remSlice[0]
        have hLt01 : (remSlice[1]'(by omega)).toNat < (remSlice[0]'(by omega)).toNat := by omega
        have hUleF : (remSlice[0]'(by omega)).ule (remSlice[1]'(by omega)) = false := by
          simp [BitVec.ule]; omega
        rw [hUleF]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- Enter B43: check rem ≠ 2
        prog_enter
        prog_pure_n 2
        by_cases hRemEq2 : remSlice.length = 2
        · have hNeF : (BitVec.ofNat 64 remSlice.length != 2#64) = false := by
            rw [hRemEq2]; decide
          rw [hNeF]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- Enter B44: check minGood > 2 (impossible since minGood ≤ rem = 2!)
          prog_enter
          prog_pure_n 1; prog_load; prog_pure_n 2
          have hGt2F : (2#64 : BitVec 64).ult (BitVec.ofNat 64 minGood) = false := by
            simp [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]; omega
          rw [hGt2F]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- B45 → B60 (reverse 2 elements!)
          prog_enter; prog_steps_block
          have hDesc2 : (remSlice.take 2).Pairwise (fun a b => b.toNat < a.toNat) :=
            pairwise_desc_of_forall hRem2 fun i j hi hj hij => by
              have : i = 0 := by omega
              have : j = 1 := by omega
              subst_vars; exact hLt01
          refine Entails.trans ?_ (hBlk60 2 (Nat.le_refl 2) hRem2 hDesc2)
          rw [hSplitRem]
          dsimp only [driftSortU64FixedSlots]; sep_perm
        · have hNeT : (BitVec.ofNat 64 remSlice.length != 2#64) = true := by
            rw [bne_iff_ne]; intro hEq
            have h1 := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : remSlice.length < 2 ^ 64)] at h1
            omega
          rw [hNeT]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- B49 → B50 (BufReaches descending scan) → B57
          prog_enter; prog_steps_block
          have hBuf := driftSortU64_desc_scan_buf ext.symAddr ab cfg.tlsBase runPtr cmpPtr curRunWord
            scLen len scanPos top remSlice (by omega) (by omega) hLt01
          refine Entails.trans ?_ (ds64_wpBlockTerm_of_bufReaches_empty
            (F := ptsTo ptr .full (u64ListBytes pref) ∗
              ptsToUninit scratchPtr (8 * scLen) ∗
              driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗ F)
            hBuf ?_ (fun _ _ _ h => by rcases h with ⟨_, _, _, _, hOut, _⟩; cases hOut))
          · simp only [interpBufMem, interpBufCell]
            change _ ⊢ ((ptsTo runPtr .full (u64ListBytes remSlice) ∗ emp) ∗ _)
            dsimp only [driftSortU64FixedSlots]; sep_perm
          · rintro _ _ _ _ ⟨rLen, hr2, hrLe, hDesc, hOut, hM'⟩
            injection hOut with hNb hNvs hNrs
            subst hNb hNvs hNrs hM'
            simp only [interpBufMem, interpBufCell]
            change ((ptsTo runPtr .full (u64ListBytes remSlice) ∗ emp) ∗ _) ⊢ _
            refine Entails.trans ?_ (hBlk57 rLen hr2 hrLe (Or.inr ⟨hLt01, hDesc⟩))
            rw [hSplitRem]; sep_perm
    · -- rem = 1 → B11 → B12
      have hRem1 : remSlice.length = 1 := by omega
      simp only [hRem2, decide_false]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      prog_enter; prog_steps_block
      have hSt1 : StableSortedByKey BitVec.toNat (remSlice.take 1) (remSlice.take 1) :=
        ⟨List.Perm.refl _, sorted_asc_of_forall (by omega) (fun i j hi hj hij => by omega),
         fun _ => rfl⟩
      have h12 := hBlk12 1 (remSlice.take 1) (Nat.le_refl 1) (by omega) hSt1
      rw [← hRem1] at h12
      refine Entails.trans ?_ h12
      have hEq : pref ++ remSlice.take remSlice.length ++ remSlice.drop remSlice.length = pref ++ remSlice := by
        rw [List.append_assoc, List.take_append_drop]
      dsimp only [driftSortU64FixedSlots]
      rw [hEq]; sep_perm
  · -- rem < minGood → B6
    simp only [hRemGeMG, decide_false]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ hBlk6
    dsimp only [driftSortU64FixedSlots]; sep_perm

end

end VerifiedLibraries.RustStd.Sort
