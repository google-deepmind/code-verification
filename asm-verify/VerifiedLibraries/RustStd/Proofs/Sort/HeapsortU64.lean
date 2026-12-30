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
import VerifiedLibraries.RustStd.Generated.Sort.HeapsortU64Decomp

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.HeapsortU64Decomp

/-! ## 1. Pure & Bitvector Helpers -/

private theorem heapsortU64_cc_eq : heapsortU64_cc = aapcs64CallConv 2 0 0 0 false := by
  decide

private theorem heapsortU64_stack_eq :
    heapsortU64_hints.frameSize + heapsortU64_hints.maxCalleeStack = 0 := rfl

private theorem bufReaches_bind
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done b vs rs m h => exact hJump b vs rs m h
  | stepMid b vs rs m Mid hStep hR _ ih =>
    exact .stepMid b vs rs m Mid hStep
      (fun vals nrs m₁ hm => hRet vals nrs m₁ (hR vals nrs m₁ hm)) ih

private theorem bvInsertBits_1_62_one {i : Nat} (hi : i < 2 ^ 62) :
    bvInsertBits 1 62 1#64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (2 * i + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [bvInsertBits_getLsbD 1 62 1#64 (BitVec.ofNat 64 i) hk]
  simp only [BitVec.getLsbD_ofNat]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk63 : k = 63
    · subst hk63
      have hdiv : (2 * i + 1) / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    · have h1 : 1 ≤ k ∧ k < 1 + 62 := by omega
      have hk1 : k - 1 < 64 := by omega
      simp only [h1, and_self, ↓reduceIte, hk, hk1, decide_true, Bool.true_and]
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases hkv : k with
        | zero => omega
        | succ m => simp [Nat.pow_succ, Nat.mul_comm]
      simp only [Nat.testBit_eq_decide_div_mod_eq, hpow]
      have hdiv : (2 * i + 1) / (2 * 2 ^ (k - 1)) = i / 2 ^ (k - 1) := by
        rw [← Nat.div_div_eq_div_mul]
        have : (2 * i + 1) / 2 = i := by omega
        rw [this]
      rw [hdiv]

private theorem bv64_ofNat_add_shr1 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n + n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_ofNat_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true ↔ a ≤ b := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]

private theorem bv64_ofNat_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]

private theorem listSwap_eq_set_set {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (xs.set i xs[j]).set j xs[i] = listSwap xs i j := by
  simp [listSwap, hi, hj]

private theorem bound_of_perm_take_drop {xs xs' : List (BitVec 64)} {k : Nat}
    (hlen : xs'.length = xs.length) (hk : k ≤ xs.length)
    (hdrop : xs'.drop k = xs.drop k) (htake : (xs'.take k).Perm (xs.take k))
    (hbound : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      i < k → k ≤ j → xs[i].toNat ≤ xs[j].toNat) :
    ∀ i j (hi : i < xs'.length) (hj : j < xs'.length),
      i < k → k ≤ j → xs'[i].toNat ≤ xs'[j].toNat := by
  intro i j hi hj hik hkj
  have hi' : i < (xs'.take k).length := by simp [hlen]; omega
  have hmem : xs'[i] ∈ xs'.take k := by
    have : (xs'.take k)[i]'hi' = xs'[i] := List.getElem_take
    rw [← this]
    exact List.getElem_mem hi'
  have hmem' : xs'[i] ∈ xs.take k := htake.mem_iff.mp hmem
  rw [List.mem_iff_getElem] at hmem'
  rcases hmem' with ⟨i', hi't, heq⟩
  have hi'k : i' < k := by
    have := List.length_take (l := xs) (i := k); omega
  have hi'l : i' < xs.length := by omega
  have hgetI : xs'[i] = xs[i'] := by
    rw [← heq, List.getElem_take]
  have hgetJ : xs'[j] = xs[j] := by
    have hj1 : j - k < (xs'.drop k).length := by simp; omega
    have hj2 : j - k < (xs.drop k).length := by simp; omega
    have hopt : (xs'.drop k)[j - k]? = (xs.drop k)[j - k]? := by rw [hdrop]
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hopt
    have hval := Option.some.inj hopt
    simp only [List.getElem_drop, Nat.add_sub_cancel' hkj] at hval
    exact hval
  rw [hgetI, hgetJ]
  exact hbound i' j hi'l (by omega) hi'k hkj

/-! ## 2. Sift-Down Loop & Entry (`blocks 5..12 -> block 2`) -/

private theorem siftDown_loop_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr x8 : BitVec 64) (start end_ : Nat) :
    ∀ (d : Nat) (root : Nat) (xs : List (BitVec 64)),
      end_ - root = d →
      start ≤ root →
      2 * root + 1 < end_ →
      end_ ≤ xs.length →
      xs.length < 2 ^ 60 →
      SiftDownInv BitVec.toNat xs root start end_ →
      ∃ xs' : List (BitVec 64),
        IsMaxHeapFrom BitVec.toNat xs' start end_ ∧
        xs'.length = xs.length ∧
        xs'.Perm xs ∧
        xs'.drop end_ = xs.drop end_ ∧
        (xs'.take end_).Perm (xs.take end_) ∧
        BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64
          (fun out m' =>
            out = .jump 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8] [] ∧
            m' = [.init ptr .full (u64ListBytes xs')])
          7
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8,
            .int .w64 (BitVec.ofNat 64 root), .int .w64 (BitVec.ofNat 64 end_),
            .int .w64 (BitVec.ofNat 64 (2 * root + 1)), .int .w64 (BitVec.ofNat 64 (2 * root))]
          [] [.init ptr .full (u64ListBytes xs)] := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro root xs hd hStart hLeftLt hEndLe hLenLt hInv
    have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
    have hRootLt : root < xs.length := by omega
    have hLeftXs : 2 * root + 1 < xs.length := by omega
    -- Compute which child block 7/8/9 selects.
    let child : Nat :=
      if hR : 2 * root + 2 < end_ then
        if xs[2 * root + 1] < xs[2 * root + 2] then 2 * root + 2 else 2 * root + 1
      else 2 * root + 1
    have hChildLt : child < end_ := by
      dsimp only [child]; split
      · split <;> omega
      · omega
    have hChildXs : child < xs.length := by omega
    have hChildCases : child = 2 * root + 1 ∨ child = 2 * root + 2 := by
      dsimp only [child]; split
      · split <;> simp
      · simp
    have hChildMax :
        (∀ h1 : 2 * root + 1 < end_, (xs[2 * root + 1]'(by omega)).toNat ≤ xs[child].toNat) ∧
        (∀ h2 : 2 * root + 2 < end_, (xs[2 * root + 2]'(by omega)).toNat ≤ xs[child].toNat) := by
      constructor
      · intro _
        by_cases hR : 2 * root + 2 < end_
        · by_cases hLt : xs[2 * root + 1] < xs[2 * root + 2]
          · have hce : child = 2 * root + 2 := by simp [child, hR, hLt]
            simp only [hce]; exact Nat.le_of_lt (BitVec.lt_def.mp hLt)
          · have hce : child = 2 * root + 1 := by simp [child, hR, hLt]
            simp only [hce]; exact Nat.le_refl _
        · have hce : child = 2 * root + 1 := by simp [child, hR]
          simp only [hce]; exact Nat.le_refl _
      · intro h2
        by_cases hLt : xs[2 * root + 1] < xs[2 * root + 2]
        · have hce : child = 2 * root + 2 := by simp [child, h2, hLt]
          simp only [hce]; exact Nat.le_refl _
        · have hce : child = 2 * root + 1 := by simp [child, h2, hLt]
          simp only [hce]
          have : ¬ (xs[2 * root + 1].toNat < xs[2 * root + 2].toNat) := by
            simpa [BitVec.lt_def] using hLt
          omega
    -- Step from block 10 onward (parameterized by `child`).
    have hFrom10 : ∃ xs' : List (BitVec 64),
        IsMaxHeapFrom BitVec.toNat xs' start end_ ∧
        xs'.length = xs.length ∧
        xs'.Perm xs ∧
        xs'.drop end_ = xs.drop end_ ∧
        (xs'.take end_).Perm (xs.take end_) ∧
        BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64
          (fun out m' =>
            out = .jump 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8] [] ∧
            m' = [.init ptr .full (u64ListBytes xs')])
          10
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8,
            .int .w64 (BitVec.ofNat 64 root), .int .w64 (BitVec.ofNat 64 end_),
            .int .w64 (BitVec.ofNat 64 child)]
          [] [.init ptr .full (u64ListBytes xs)] := by
      by_cases hStop : xs[child].toNat ≤ xs[root].toNat
      · refine ⟨xs, ?_, rfl, List.Perm.refl _, rfl, List.Perm.refl _, ?_⟩
        · exact siftDown_stop_ge hInv hChildXs
            ⟨fun h1 _ => hChildMax.1 h1, fun h2 _ => hChildMax.2 h2⟩
            (fun _ => hStop)
        · buf_enter; buf_pure 4
          buf_load 0
          · exact bufCell_read_u64List_addr ptr _ .full xs
              (by rw [bv64_ofNat_shl3 (by omega)]) hRootLt hBound
          buf_pure 4
          buf_load 0
          · exact bufCell_read_u64List_addr ptr _ .full xs
              (by rw [bv64_ofNat_shl3 (by omega)]) hChildXs hBound
          buf_pure 4
          buf_branch
          · exact .done _ _ _ _ ⟨rfl, rfl⟩
          · exfalso; rename_i hF
            have hUle : xs[child].ule xs[root] = true := by
              simp [BitVec.ule, hStop]
            exact hF hUle
      · have hLt : xs[root].toNat < xs[child].toNat := by omega
        let xs1 := listSwap xs root child
        have hLen1 : xs1.length = xs.length := listSwap_length xs root child
        have hPerm1 : xs1.Perm xs := listSwap_perm xs root child
        have hInv1 : SiftDownInv BitVec.toNat xs1 child start end_ :=
          siftDown_step hInv hEndLe hChildLt hChildCases hChildMax hLt
        have hSuf1 := listSwap_preserves_suffix (xs := xs) (a := root) (b := child)
          (end_ := end_) (by omega) hChildLt hEndLe
        have hSwapEq : (xs.set root xs[child]).set child xs[root] = xs1 :=
          listSwap_eq_set_set xs hRootLt hChildXs
        have hStep10To11 :
            ∀ (Stop : StepOutcome → BufMem → Prop)
              (hCont :
                if 2 * child + 1 < end_ then
                  BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 7
                    [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8,
                      .int .w64 (BitVec.ofNat 64 child), .int .w64 (BitVec.ofNat 64 end_),
                      .int .w64 (BitVec.ofNat 64 (2 * child + 1)), .int .w64 (BitVec.ofNat 64 (2 * child))]
                    [] [.init ptr .full (u64ListBytes xs1)]
                else
                  Stop (.jump 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8] [])
                    [.init ptr .full (u64ListBytes xs1)]),
              BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop 10
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 x8,
                  .int .w64 (BitVec.ofNat 64 root), .int .w64 (BitVec.ofNat 64 end_),
                  .int .w64 (BitVec.ofNat 64 child)]
                [] [.init ptr .full (u64ListBytes xs)] := by
          intro Stop hCont
          buf_enter; buf_pure 4
          buf_load 0
          · exact bufCell_read_u64List_addr ptr _ .full xs
              (by rw [bv64_ofNat_shl3 (by omega)]) hRootLt hBound
          buf_pure 4
          buf_load 0
          · exact bufCell_read_u64List_addr ptr _ .full xs
              (by rw [bv64_ofNat_shl3 (by omega)]) hChildXs hBound
          buf_pure 4
          buf_branch
          · exfalso; rename_i hT
            simp only [BitVec.ule, decide_eq_true_eq] at hT; omega
          · buf_enter; buf_pure 5
            buf_store 0
            · exact bufCell_write_u64List_addr ptr _ xs xs[child]
                (by rw [bv64_ofNat_shl3 (by omega)]) hRootLt hBound
            buf_pure 10
            buf_store 0
            · exact bufCell_write_u64List_addr ptr _ (xs.set root xs[child]) xs[root]
                (by rw [bv64_ofNat_shl3 (by omega)]) (by simp [hChildXs]) (by simp [hBound])
            rw [hSwapEq]
            buf_pure 5
            rw [bvInsertBits_1_62_one (by omega), bv64_ofNat_shl1 (by omega)]
            buf_branch
            · rename_i hT
              rw [bv64_ofNat_ult_iff (by omega) (by omega)] at hT
              simpa [hT] using hCont
            · rename_i hF
              rw [bv64_ofNat_ult_iff (by omega) (by omega)] at hF
              buf_enter; buf_br
              exact .done _ _ _ _ (by simpa [hF] using hCont)
        by_cases hNext : 2 * child + 1 < end_
        · have hd' : end_ - child < d := by omega
          rcases ih (end_ - child) hd' child xs1 rfl (by omega) hNext (by omega) (by omega) hInv1 with
            ⟨xs', hHeap', hLen', hPerm', hDrop', hTake', hRec⟩
          refine ⟨xs', hHeap', by omega, hPerm'.trans hPerm1,
            hDrop'.trans hSuf1.1, hTake'.trans hSuf1.2,
            hStep10To11 _ (by simpa [hNext, hLen1] using hRec)⟩
        · exact ⟨xs1, siftDown_stop_leaf hInv1 (by omega), hLen1, hPerm1, hSuf1.1, hSuf1.2,
            hStep10To11 _ (by simp [hNext])⟩
    -- Now step block 7 -> (block 9 or block 8) -> block 10!
    rcases hFrom10 with ⟨xs', hHeap', hLen', hPerm', hDrop', hTake', h10⟩
    refine ⟨xs', hHeap', hLen', hPerm', hDrop', hTake', ?_⟩
    buf_enter; buf_pure 10
    have hRightEq : BitVec.ofNat 64 (2 * root) + 2#64 = BitVec.ofNat 64 (2 * root + 2) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    buf_branch
    · rename_i hGe
      rw [hRightEq, bv64_ofNat_ule_iff (by omega) (by omega)] at hGe
      have hChildEq : child = 2 * root + 1 := by
        have hNotR : ¬ (2 * root + 2 < end_) := by omega
        simp [child, hNotR]
      buf_enter; buf_pure 5; buf_br
      rwa [← hChildEq]
    · rename_i hLtR
      rw [hRightEq, bv64_ofNat_ule_iff (by omega) (by omega)] at hLtR
      have hR : 2 * root + 2 < end_ := by omega
      have hRXs : 2 * root + 2 < xs.length := by omega
      buf_enter; buf_pure 5
      buf_load 0
      · exact bufCell_read_u64List_addr ptr _ .full xs
          (by rw [bv64_ofNat_shl3 (by omega)]) hLeftXs hBound
      buf_pure 5
      buf_load 0
      · exact bufCell_read_u64List_addr ptr _ .full xs
          (by rw [hRightEq, bv64_ofNat_shl3 (by omega)]) hRXs hBound
      buf_pure 10
      buf_br
      have hSel :
          (if (xs[2 * root + 2].ule xs[2 * root + 1]) = true then
            BitVec.ofNat 64 (2 * root + 1)
          else BitVec.ofNat 64 (2 * root + 1) + 1#64) = BitVec.ofNat 64 child := by
        by_cases hCmp : xs[2 * root + 1] < xs[2 * root + 2]
        · have hce : child = 2 * root + 2 := by simp [child, hR, hCmp]
          have h1 : xs[2 * root + 2].ule xs[2 * root + 1] = false := by
            have := BitVec.lt_def.mp hCmp
            simp only [BitVec.ule, decide_eq_false_iff_not]; omega
          simp only [hce, h1, Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        · have hce : child = 2 * root + 1 := by simp [child, hR, hCmp]
          have h1 : xs[2 * root + 2].ule xs[2 * root + 1] = true := by
            have : ¬ (xs[2 * root + 1].toNat < xs[2 * root + 2].toNat) := by
              simpa [BitVec.lt_def] using hCmp
            simp only [BitVec.ule, decide_eq_true_eq]; omega
          simp [hce, h1]
      rwa [hSel]

private theorem siftDown_entry_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs : List (BitVec 64)) (k root : Nat)
    (hLenLt : xs.length < 2 ^ 60)
    (hkLt : k < 2 ^ 62)
    (hRootLe : root ≤ min xs.length k)
    (hInv : SiftDownInv BitVec.toNat xs root root (min xs.length k)) :
    ∃ xs' : List (BitVec 64),
      IsMaxHeapFrom BitVec.toNat xs' root (min xs.length k) ∧
      xs'.length = xs.length ∧
      xs'.Perm xs ∧
      xs'.drop (min xs.length k) = xs.drop (min xs.length k) ∧
      (xs'.take (min xs.length k)).Perm (xs.take (min xs.length k)) ∧
      BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' =>
          out = .jump 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 k)] [] ∧
          m' = [.init ptr .full (u64ListBytes xs')])
        5
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 root)]
        [] [.init ptr .full (u64ListBytes xs)] := by
  let end_ := min xs.length k
  have hEndLe : end_ ≤ xs.length := Nat.min_le_left xs.length k
  have hEndLt : end_ < 2 ^ 60 := Nat.lt_of_le_of_lt hEndLe hLenLt
  have hMinEq :
      (if (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 k) = true then
        BitVec.ofNat 64 xs.length
      else BitVec.ofNat 64 k) = BitVec.ofNat 64 end_ := by
    by_cases hlt : xs.length < k
    · have h1 : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 k) = true :=
        (bv64_ofNat_ult_iff (by omega) (by omega)).mpr hlt
      simp only [h1, ↓reduceIte, end_, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · have h1 : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 k) = false := by
        cases hc : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 k) with
        | false => rfl
        | true => exact absurd ((bv64_ofNat_ult_iff (by omega) (by omega)).mp hc) hlt
      simp only [h1, Bool.false_eq_true, ↓reduceIte, end_, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
  have hBfi : bvInsertBits 1 62 1#64 (BitVec.ofNat 64 root) = BitVec.ofNat 64 (2 * root + 1) :=
    bvInsertBits_1_62_one (by omega)
  by_cases hLeaf : end_ ≤ 2 * root + 1
  · refine ⟨xs, siftDown_stop_leaf hInv hLeaf, rfl, List.Perm.refl _, rfl, List.Perm.refl _, ?_⟩
    buf_enter; buf_pure 15
    rw [hMinEq, hBfi]
    buf_branch
    · exact .done _ _ _ _ ⟨rfl, rfl⟩
    · exfalso; rename_i hF
      rw [bv64_ofNat_ule_iff (by omega) (by omega)] at hF
      exact hF hLeaf
  · have hLeftLt : 2 * root + 1 < end_ := by omega
    rcases siftDown_loop_reaches symAddr ab ptr (BitVec.ofNat 64 k) root end_
        (end_ - root) root xs rfl (Nat.le_refl _) hLeftLt hEndLe hLenLt hInv with
      ⟨xs', hHeap', hLen', hPerm', hDrop', hTake', hLoop⟩
    refine ⟨xs', hHeap', hLen', hPerm', hDrop', hTake', ?_⟩
    buf_enter; buf_pure 15
    rw [hMinEq, hBfi]
    buf_branch
    · exfalso; rename_i hT
      rw [bv64_ofNat_ule_iff (by omega) (by omega)] at hT
      omega
    · buf_enter; buf_pure 5; buf_br
      rw [bv64_ofNat_shl1 (by omega)]
      exact hLoop

/-! ## 3. Outer Loop (`blocks 2, 3, 4 -> block 1`) & Entry (`block 0`) -/

private def OuterInv (xs0 xs : List (BitVec 64)) (k : Nat) : Prop :=
  xs.length = xs0.length ∧
  xs.Perm xs0 ∧
  (xs0.length ≤ k → IsMaxHeapFrom BitVec.toNat xs (k - xs0.length) xs0.length) ∧
  (k ≤ xs0.length →
    IsMaxHeapFrom BitVec.toNat xs 0 k ∧
    SortedByKey BitVec.toNat (xs.drop k) ∧
    ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      i < k → k ≤ j → xs[i].toNat ≤ xs[j].toNat)

/-- @[inv_witness OuterInv reachable]
    Initial outer-loop state before the first heapify step. -/
private theorem OuterInv_init (xs0 : List (BitVec 64)) :
    OuterInv xs0 xs0 (xs0.length + xs0.length / 2) := by
  refine ⟨rfl, List.Perm.refl _, fun _ => ?_, fun hle => ?_⟩
  · have hsub : xs0.length + xs0.length / 2 - xs0.length = xs0.length / 2 := by omega
    rw [hsub]
    exact isMaxHeapFrom_half xs0
  · have hzero : xs0.length / 2 = 0 := by omega
    have hdrop : xs0.drop (xs0.length + xs0.length / 2) = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨?_, ?_, fun i j hi hj _ _ => by omega⟩
    · intro i hi; exact ⟨fun h1 => by omega, fun h2 => by omega⟩
    · rw [hdrop]; exact SortedByKey.nil

private theorem outer_step_block3
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs0 xs : List (BitVec 64)) (k : Nat)
    (hLenLt : xs0.length < 2 ^ 60)
    (hkLe : k + 1 ≤ xs0.length + xs0.length / 2)
    (hInv : OuterInv xs0 xs (k + 1)) :
    ∃ xs' : List (BitVec 64),
      OuterInv xs0 xs' k ∧
      BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' =>
          out = .jump 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
            .int .w64 (BitVec.ofNat 64 k)] [] ∧
          m' = [.init ptr .full (u64ListBytes xs')])
        3
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
          .int .w64 (BitVec.ofNat 64 (k + 1))]
        [] [.init ptr .full (u64ListBytes xs)] := by
  rcases hInv with ⟨hLen, hPerm, hP1, hP2⟩
  have hSub1 : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  by_cases hPhase1 : xs0.length ≤ k
  · have hHeapPrev : IsMaxHeapFrom BitVec.toNat xs ((k - xs0.length) + 1) xs0.length := by
      have := hP1 (by omega)
      have heq : k + 1 - xs0.length = (k - xs0.length) + 1 := by omega
      rwa [heq] at this
    have hmin : min xs.length k = xs0.length := by
      rw [hLen, Nat.min_eq_left hPhase1]
    have hSiftInit : SiftDownInv BitVec.toNat xs (k - xs0.length) (k - xs0.length)
        (min xs.length k) := by
      rw [hmin]
      exact siftDown_init hHeapPrev
    rcases siftDown_entry_reaches symAddr ab ptr xs k (k - xs0.length)
        (by omega) (by omega) (by rw [hmin]; omega) hSiftInit with
      ⟨xs', hHeap', hLen', hPerm', _, _, hReach⟩
    rw [hmin] at hHeap'
    refine ⟨xs', ⟨by omega, hPerm'.trans hPerm, fun _ => hHeap', fun hkLeL => ?_⟩, ?_⟩
    · have hkEq : k = xs0.length := by omega
      have h0 : k - xs0.length = 0 := by omega
      refine ⟨by rwa [hkEq, ← h0], ?_, ?_⟩
      · rw [List.drop_eq_nil_of_le (by omega)]; exact SortedByKey.nil
      · intro i j hi hj _ hkj; omega
    · buf_enter; buf_pure 10
      buf_branch
      · have hSubLen : BitVec.ofNat 64 k - BitVec.ofNat 64 xs0.length =
            BitVec.ofNat 64 (k - xs0.length) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
        rw [hSub1, hSubLen]
        simpa [hLen] using hReach
      · exfalso; rename_i hF
        rw [hSub1, bv64_ofNat_ule_iff (by omega) (by omega)] at hF
        exact hF hPhase1
  · have hkLt : k < xs0.length := by omega
    rcases hP2 (by omega) with ⟨hHeapP, hSufP, hBoundP⟩
    have hPop := heapsort_pop_step hHeapP (by omega) hSufP hBoundP
    let xs1 := listSwap xs 0 k
    have hLen1 : xs1.length = xs.length := listSwap_length xs 0 k
    have hPerm1 : xs1.Perm xs := listSwap_perm xs 0 k
    have hmin1 : min xs1.length k = k := by
      rw [hLen1, hLen, Nat.min_eq_right (Nat.le_of_lt hkLt)]
    have hSiftInit : SiftDownInv BitVec.toNat xs1 0 0 (min xs1.length k) := by
      rw [hmin1]; exact hPop.1
    rcases siftDown_entry_reaches symAddr ab ptr xs1 k 0
        (by omega) (by omega) (Nat.zero_le _) hSiftInit with
      ⟨xs', hHeap', hLen', hPerm', hDrop', hTake', hReach⟩
    rw [hmin1] at hHeap' hDrop' hTake'
    refine ⟨xs', ⟨by omega, hPerm'.trans (hPerm1.trans hPerm), fun h => by omega, fun _ => ?_⟩, ?_⟩
    · refine ⟨hHeap', ?_, ?_⟩
      · rw [hDrop']; exact hPop.2.1
      · exact bound_of_perm_take_drop hLen' (by omega) hDrop' hTake' hPop.2.2
    · have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
      have h0Lt : 0 < xs.length := by omega
      have hkXs : k < xs.length := by omega
      have hSwapEq : (xs.set 0 xs[k]).set k xs[0] = xs1 := listSwap_eq_set_set xs h0Lt hkXs
      buf_enter; buf_pure 10
      buf_branch
      · exfalso; rename_i hT
        rw [hSub1, bv64_ofNat_ule_iff (by omega) (by omega)] at hT
        omega
      · rw [hSub1]
        buf_enter; buf_pure 5
        buf_load 0
        · exact bufCell_read_u64List_addr ptr _ .full xs
            (by rw [bv64_ofNat_shl3 (by omega)]) hkXs hBound
        buf_pure 5
        buf_load 0
        · exact bufCell_read_u64List_addr ptr ptr .full xs
            (by simp) h0Lt hBound
        buf_store 0
        · exact bufCell_write_u64List_addr ptr ptr xs xs[k]
            (by simp) h0Lt hBound
        buf_pure 5
        buf_store 0
        · exact bufCell_write_u64List_addr ptr _ (xs.set 0 xs[k]) xs[0]
            (by rw [bv64_ofNat_shl3 (by omega)]) (by simp [hkXs]) (by simp [hBound])
        rw [hSwapEq]
        buf_br
        simpa [hLen1, hLen] using hReach

private theorem outer_loop_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs0 : List (BitVec 64))
    (hLenLt : xs0.length < 2 ^ 60) :
    ∀ (k : Nat) (xs : List (BitVec 64)),
      k ≤ xs0.length + xs0.length / 2 →
      OuterInv xs0 xs k →
      ∃ ys : List (BitVec 64),
        UnstableSortedByKey BitVec.toNat xs0 ys ∧
        BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64
          (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init ptr .full (u64ListBytes ys)])
          2
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length), .int .w64 (BitVec.ofNat 64 k)]
          [] [.init ptr .full (u64ListBytes xs)] := by
  intro k
  induction k with
  | zero =>
    intro xs _ hInv
    rcases hInv with ⟨_, hPerm, _, hP2⟩
    rcases hP2 (Nat.zero_le _) with ⟨_, hSorted, _⟩
    refine ⟨xs, ⟨hPerm, hSorted⟩, ?_⟩
    buf_enter; buf_pure 5
    buf_branch
    · buf_enter; buf_ret; exact ⟨⟨_, rfl⟩, rfl⟩
    · exfalso; rename_i hF; exact hF rfl
  | succ k ih =>
    intro xs hkLe hInv
    rcases outer_step_block3 symAddr ab ptr xs0 xs k hLenLt hkLe hInv with
      ⟨xs1, hInv1, hStep⟩
    rcases ih xs1 (by omega) hInv1 with ⟨ys, hSort, hRest⟩
    refine ⟨ys, hSort, ?_⟩
    buf_enter; buf_pure 5
    buf_branch
    · exfalso; rename_i hT
      have hToNat : (BitVec.ofNat 64 (k + 1)).toNat = (0#64).toNat :=
        congrArg BitVec.toNat (beq_iff_eq.mp hT)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at hToNat
      omega
    · refine bufReaches_bind hStep (fun _ _ _ h => nomatch h.1) ?_
      intro nb nvs nrs m₁ ⟨hJ, hm⟩
      cases hJ; subst hm
      exact hRest

private theorem heapsortU64_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (xs : List (BitVec 64))
    (hLenLt : xs.length < 2 ^ 60) :
    ∃ ys : List (BitVec 64),
      UnstableSortedByKey BitVec.toNat xs ys ∧
      BufReaches (promoteFn heapsortU64_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init ptr .full (u64ListBytes ys)])
        heapsortU64_l2.entry
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)]
        (initRegs Mem2RegPlan.empty)
        [.init ptr .full (u64ListBytes xs)] := by
  by_cases hEmpty : xs.length = 0
  · have hNil : xs = [] := List.eq_nil_of_length_eq_zero hEmpty
    subst hNil
    refine ⟨[], UnstableSortedByKey.nil, ?_⟩
    buf_enter; buf_pure 10
    buf_branch
    · exfalso; rename_i hT; exact absurd hT (by decide)
    · buf_enter; buf_ret; exact ⟨⟨_, rfl⟩, rfl⟩
  · have hPos : 0 < xs.length + xs.length / 2 := by omega
    let k := xs.length + xs.length / 2 - 1
    have hkSucc : k + 1 = xs.length + xs.length / 2 := by omega
    have hInitInv : OuterInv xs xs (k + 1) := by
      refine ⟨rfl, List.Perm.refl _, ?_, ?_⟩
      · intro _; rw [hkSucc, Nat.add_sub_cancel_left]; exact isMaxHeapFrom_half xs
      · intro hLe
        have hHalf0 : xs.length / 2 = 0 := by omega
        have hkEq : k + 1 = xs.length := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hkEq, ← hHalf0]; exact isMaxHeapFrom_half xs
        · rw [List.drop_eq_nil_of_le (Nat.le_of_eq hkEq.symm)]; exact SortedByKey.nil
        · intro i j hi hj _ hkj; omega
    rcases outer_step_block3 symAddr ab ptr xs xs k hLenLt (by omega) hInitInv with
      ⟨xs1, hInv1, hStep⟩
    rcases outer_loop_reaches symAddr ab ptr xs hLenLt k xs1 (by omega) hInv1 with
      ⟨ys, hSort, hRest⟩
    refine ⟨ys, hSort, ?_⟩
    buf_enter; buf_pure 10
    have hSum : BitVec.ofNat 64 xs.length + BitVec.ofNat 64 xs.length >>> 1 =
        BitVec.ofNat 64 (k + 1) := by
      rw [bv64_ofNat_add_shr1 hLenLt, hkSucc]
    buf_branch
    · rw [hSum]
      refine bufReaches_bind hStep (fun _ _ _ h => nomatch h.1) ?_
      intro nb nvs nrs m₁ ⟨hJ, hm⟩
      cases hJ; subst hm
      exact hRest
    · exfalso; rename_i hF
      rw [hSum] at hF
      have hNe : (BitVec.ofNat 64 (k + 1) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        have hToNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at hToNat
        omega
      exact hF hNe

/-! ## 4. Public Machine-Level Contracts (`FnSpecAt` & `AbiCallOk`) -/

/-- Machine-level V2 `FnSpecAt` contract for canonical `heapsortU64CanonAtom`. -/
public theorem ruststd_heapsort_u64_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded heapsortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded heapsortU64CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr heapsortU64CanonAtom.id) (heapsortU64Spec xs mcs) := by
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64) heapsortU64_ccTable
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr heapsortU64CanonAtom.id) ctx
      envCtx (aapcs64CallConv 2 0 0 0 false) 0 .sysv heapsortU64_l2 := by
    have h := heapsortU64_lowerSound onExit pl ctx envCtx hCode hVen
    rwa [heapsortU64_cc_eq, heapsortU64_stack_eq] at h
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr (ccId := 0) (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty heapsortU64_l2) rfl rfl (Nat.zero_le mcs) hLower ?_
  intro args ab
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, heapsortU64Spec, CallSpec.fn2_void]
  refine Bridges.matchGprList_elim2
    (Q := fun a => BufWitness (promoteFn heapsortU64_l2 Mem2RegPlan.empty) envCtx.symAddr ab 0#64
      heapsortU64_l2.entry a (initRegs Mem2RegPlan.empty)
      (fun rets => Bridges.matchGprList 2 a fun xs_1 => Bridges.matchGprList 0 rets fun _ =>
        ∃ₛ ys : List (BitVec 64), ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
          ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full (u64ListBytes ys)))
    fun ptr len => ?_
  dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLenEq, hLenLt⟩ => ?_
  subst hLenEq
  rcases heapsortU64_bufReaches envCtx.symAddr ab ptr xs hLenLt with ⟨ys, hSort, hReach⟩
  refine bufWitness_intro (m₀ := [.init ptr .full (u64ListBytes xs)])
    (m₁ := [.init ptr .full (u64ListBytes ys)]) (F := emp) (rets := []) hReach ?_ ?_
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    exact Entails.refl _
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp,
      Bridges.matchGprList]
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    exact Entails.trans (pure_sepConj_intro_left hSort (Entails.refl _))
      (sepExists_intro (fun y => ⌜UnstableSortedByKey BitVec.toNat xs y⌝ ∗
        ptsTo ptr .full (u64ListBytes y)) ys)

/-- Machine-level V2 `FnSpecAt` contract for any ELF `CodeAtom` matching `isHeapsortU64Atom`. -/
public theorem ruststd_heapsort_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isHeapsortU64Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (heapsortU64Spec xs mcs) := by
  have hM : atom.bytes = heapsortU64CanonAtom.bytes ∧
      atom.relocs = [] ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isHeapsortU64Atom isZeroRelocSortAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := ipnsortIdMap1 canonHeapsortU64AtomId atom.id
  let pl' : LinkPlacement := pullPlacement0 pl idMap id
  have hCanonId : heapsortU64CanonAtom.id = canonHeapsortU64AtomId := rfl
  have hCanonRel : heapsortU64CanonAtom.relocs = [] := rfl
  have hId : atom.id = idMap heapsortU64CanonAtom.id := by
    simp [idMap, ipnsortIdMap1, hCanonId]
  have hRels : atom.relocs = heapsortU64CanonAtom.relocs.map (remapReloc0 idMap id) := by
    simp [hM.2.1, hCanonRel]
  have hAddr : pl'.atomAddr heapsortU64CanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', pullPlacement0, hId]
  have hCode' : ctx ⊢ CodeAtomLoaded heapsortU64CanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hId rfl hM.2.2 hM.1 hRels rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded heapsortU64CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hId hRels)
  rw [← hAddr]
  exact ruststd_heapsort_u64_canon_fnSpecAt xs mcs hCode' hVen'

/-- V1 `AbiCallOk` wrapper for any ELF `CodeAtom` matching `isHeapsortU64Atom`. -/
public theorem ruststd_heapsort_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isHeapsortU64Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (heapsortU64Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_heapsort_u64_fnSpecAt atom xs mcs hMatch hCode hVen)

end VerifiedLibraries.RustStd.Sort
