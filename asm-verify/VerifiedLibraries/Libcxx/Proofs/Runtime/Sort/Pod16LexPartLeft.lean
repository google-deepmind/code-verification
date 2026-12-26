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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdPartLeftPod16LexDecomp

/-!
# ProofLib V5 Verification of `std::__1::__partition_with_equals_on_left` (16-Byte Lexicographical Slice Family)

Proves functional correctness (`FnSpecAt` and `AbiCallOk`) of LLVM 22 `libc++`'s
`std::__1::__partition_with_equals_on_left<..., Slice16*, __less<void, void>&>` (`180` insns,
`0` relocs, `0` calls, `frameSize = 16`) on ProofLib V5 Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdPartLeftPod16LexDecomp

/-! ## 1. Bitvector, Pointer, Byte-Comparison, & Alloca Helpers -/

private theorem bv64_ptr_eq_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i) == base + BitVec.ofNat 64 (16 * j)) = decide (i = j) := by
  have h1 := bv64_ptr_toNat_16 hva hi
  have h2 := bv64_ptr_toNat_16 hva hj
  by_cases h : i = j
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    omega

private theorem bv64_ptr_ult_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).ult (base + BitVec.ofNat 64 (16 * j)) = decide (i < j) := by
  rw [BitVec.ult, bv64_ptr_toNat_16 hva hi, bv64_ptr_toNat_16 hva hj]
  by_cases h : i < j
  · have h' : base.toNat + 16 * i < base.toNat + 16 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 16 * i < base.toNat + 16 * j) := by omega
    simp [h, h']

private theorem bv64_ptr_ule_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).ule (base + BitVec.ofNat 64 (16 * j)) = decide (i ≤ j) := by
  rw [BitVec.ule, bv64_ptr_toNat_16 hva hi, bv64_ptr_toNat_16 hva hj]
  by_cases h : i ≤ j
  · have h' : base.toNat + 16 * i ≤ base.toNat + 16 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 16 * i ≤ base.toNat + 16 * j) := by omega
    simp [h, h']

private theorem bv64_16_mul_add_neg16 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 =
      base + BitVec.ofNat 64 (16 * (i - 1)) := by
  have h : 0xfffffffffffffff0#64 = -(16#64) := by decide
  rw [h, ← BitVec.sub_eq_add_neg]
  exact bv64_16_mul_sub_16 base hi

private theorem bv64_16_mul_add_neg32 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    base + BitVec.ofNat 64 (16 * i) + 0xffffffffffffffe0#64 =
      base + BitVec.ofNat 64 (16 * (i - 2)) := by
  have h1 : 16 * i = 16 * (i - 2) + 32 := by omega
  rw [h1]
  have h2 : BitVec.ofNat 64 (16 * (i - 2) + 32) = BitVec.ofNat 64 (16 * (i - 2)) + 32#64 := by
    bv_omega
  rw [h2]; bv_omega

private theorem bv64_16_mul_add_24 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 24#64 = base + BitVec.ofNat 64 (16 * (i + 1)) + 8#64 := by
  have h : BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (16 * i) + 16#64 := by bv_omega
  rw [h]; bv_omega

private theorem bv64_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

private theorem bv8_zext32_ult (a b : BitVec 8) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)]

private theorem bv8_zext64_trunc32 (a : BitVec 8) :
    (a.zeroExtend 64).truncate 32 = a.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega)]

private theorem bv64_ofNat_eq_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == 0#64) = decide (a = 0) := by
  by_cases h : a = 0
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt ha] at this
    exact h this

private theorem bv64_eq_zero_iff (x : BitVec 64) :
    (x == 0#64) = decide (x.toNat = 0) := by
  have h := bv64_ofNat_eq_zero x.isLt
  rwa [BitVec.ofNat_toNat] at h

private theorem bv64_bne_zero_ofNat {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a != 0#64) = decide (a ≠ 0) := by
  simp only [bne, bv64_ofNat_eq_zero ha]
  by_cases h : a = 0 <;> simp [h]

private theorem bv64_sub1_init {x : BitVec 64} (hx : x.toNat ≠ 0) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1 - 0) := by
  have h := bv64_ofNat_sub (a := x.toNat) (b := 1) (by omega) x.isLt
  simpa [BitVec.ofNat_toNat] using h

private theorem bv64_sub1_ofNat_pred {n i : Nat} (hi : ¬ n - 1 - i = 0) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (n - 1 - i) - 1#64 = BitVec.ofNat 64 (n - 1 - (i + 1)) := by
  have h1 := bv64_ofNat_sub (a := n - 1 - i) (b := 1) (by omega) (by omega)
  simpa [show n - 1 - i - 1 = n - 1 - (i + 1) by omega] using h1

private theorem bytesLt_of_zero_left (r : SliceBytesReader) {a b : Pod16}
    (ha : r.valid a) (hb : r.valid b) (ha0 : a.2.toNat = 0) :
    r.lexLt a b = decide (b.2.toNat ≠ 0) := by
  unfold SliceBytesReader.lexLt
  have hlenA : (r.bytesOf a).length = 0 := by rw [r.len_eq a ha, ha0]
  have hlenB : (r.bytesOf b).length = b.2.toNat := r.len_eq b hb
  have hA : r.bytesOf a = [] := List.eq_nil_of_length_eq_zero hlenA
  rw [hA]
  cases hB : r.bytesOf b with
  | nil =>
    have : b.2.toNat = 0 := by rw [← hlenB, hB]; rfl
    simp [bytesLt, this]
  | cons _ _ =>
    have : b.2.toNat ≠ 0 := by rw [← hlenB, hB]; simp
    simp [bytesLt, this]

private theorem bytesLt_of_zero_right (r : SliceBytesReader) {a b : Pod16}
    (hb : r.valid b) (hb0 : b.2.toNat = 0) :
    r.lexLt a b = false := by
  unfold SliceBytesReader.lexLt
  have hB : r.bytesOf b = [] := List.eq_nil_of_length_eq_zero (by rw [r.len_eq b hb, hb0])
  rw [hB]
  cases r.bytesOf a <;> rfl

private theorem bytesLt_drop_true_of_lt {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hlt : A[i] < B[i]) :
    bytesLt (A.drop i) (B.drop i) = true := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hlt]

private theorem bytesLt_drop_false_of_gt {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hge : ¬ A[i] < B[i]) (hgt : B[i] < A[i]) :
    bytesLt (A.drop i) (B.drop i) = false := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hge, hgt]

private theorem bytesLt_drop_step_eq {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hge : ¬ A[i] < B[i]) (hle : ¬ B[i] < A[i]) :
    bytesLt (A.drop i) (B.drop i) = bytesLt (A.drop (i + 1)) (B.drop (i + 1)) := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hge, hle]

private theorem list_set_pod16_pair (xs : List Pod16) {i : Nat} (hi : i < xs.length) (p : Pod16) :
    (xs.set i (p.1, (xs[i]'hi).2)).set i (((xs.set i (p.1, (xs[i]'hi).2))[i]'(by simp [hi])).1, p.2) =
      xs.set i p := by
  rw [List.getElem_set_self, List.set_set]

private theorem ite_t {α : Type _} {b : Bool} {x y : α} (h : b = true) :
    (if b = true then x else y) = x := by rw [h]; rfl

private theorem ite_f {α : Type _} {b : Bool} {x y : α} (h : b = false) :
    (if b = true then x else y) = y := by rw [h]; rfl

private theorem reclaim_alloca16 {ab : AllocaId → BitVec 64} {tmpBs : List (BitVec 8)}
    {P Q : SepProp} (hLen : tmpBs.length = 16) (hPQ : P ⊢ Q) :
    (P ∗ ptsTo (ab 0) .full tmpBs) ⊢
      |==> (midAllocaRes «IPM».instIpmLogicAtomSep [{ size := 16, align := 16 }] ab ∗ Q) := by
  have hVa : ptsTo (ab 0) .full tmpBs ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full tmpBs := by
    have hNe : tmpBs ≠ [] := by intro h; subst h; simp at hLen
    have hB : ptsTo (ab 0) .full tmpBs ⊢ ⌜(ab 0).toNat + tmpBs.length ≤ 2 ^ 48⌝ :=
      ptsTo_va_bound hNe
    rw [hLen] at hB
    rw [← pers_and_eq_sepConj]
    exact sepAnd_intro (Entails.trans hB (pure_elim fun h => pure_intro (by omega))) (Entails.refl _)
  ipm enter as [hP, hTmp]
  ipm have [hBnd, hTmp'] consuming hTmp by hVa
  ipm update [hU] consuming hTmp' by AtomSep.IPM.ptsTo_reclaim_len (L := «IPM».instIpmLogicAtomSep) 16 hLen
  ipm have [hQ] consuming hP by hPQ
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  change _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 16 ∗ emp)) ∗ Q
  sep_perm

/-! ## 2. `MidProg` Shorthand & Epilogue (`B62`–`B64`) -/

private abbrev partLeftArch (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) :
    V4Arch SepProp :=
  progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev wpPartLeftBlk (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (partLeftArch P ext onExit) .erased ext { tlsBase := 0#64 }
    stdPartLeftPod16Lex_l2 ab post post (fun o _ => onExit o) blkId args

private abbrev partLeftRetPost (reader : SliceBytesReader) (xs : List Pod16)
    (first : BitVec 64) (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes «IPM».instIpmLogicAtomSep stdPartLeftPod16Lex_l2.allocas ab ∗
    matchGprList 1 rets fun rs =>
      ∃ₛ (xs' : List Pod16) (r : Nat),
        ⌜1 ≤ r ∧ r ≤ xs'.length ∧
          CallSpec.a64 (rs.map AbiVal.gpr) 0 = first + BitVec.ofNat 64 (16 * r) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hr : r - 1 < xs'.length),
            xs'[r - 1]'hr = xs[0]'h0 ∧ IsPartLeftResult reader.lexLt xs' (xs[0]'h0) r)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- Epilogue `B62`–`B64` of `__partition_with_equals_on_left`:
    swaps `ys[0] = piv` into `ys[i - 1]` (if `i ≥ 2`) and returns `first + 16 * i`. -/
private theorem wpPartLeft_B62_finish
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs ys : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48)
    (hPerm : ys.Perm xs) (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ ys.length)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPiv0 : ys[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < ys.length), t < i → reader.lexLt piv (ys[t]'ht) = false)
    (hRight : ∀ t (ht : t < ys.length), i ≤ t → reader.lexLt piv (ys[t]'ht) = true) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 62
        [.int .w64 first, .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hord := strictWeakOrder_lexLt reader
  have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
  have hSubM : first + BitVec.ofNat 64 (16 * i) - 16#64 =
      first + BitVec.ofNat 64 (16 * (i - 1)) := bv64_16_mul_sub_16 first (by omega)
  have hSub : first + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * (i - 1)) := bv64_16_mul_add_neg16 first (by omega)
  prog_enter
  prog_steps_block
  by_cases hiEq1 : i = 1
  · subst hiEq1
    have hEq : (first == first + BitVec.ofNat 64 (16 * 1) - 16#64) = true := by
      rw [hSubM]; simp
    rw [ite_t hEq]
    prog_enter
    prog_steps_block
    refine wpOps_store_pod16_lo (A := partLeftArch P ext onExit) (i := 0) (lo' := piv.1)
      rfl (by omega) hBound64 ?_ ?_ ?_
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_hi (A := partLeftArch P ext onExit) (i := 0) (hi' := piv.2)
      rfl (by simp; omega) (by simp; omega) ?_ ?_ ?_
    · simp [envGet, Val.as64]
    · simp [envGet]
    rw [list_set_pod16_pair ys (by omega) piv, ← hPiv0, List.set_getElem_self]
    prog_steps_block
    dsimp only [partLeftRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ∗
      ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ 1)
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    refine ⟨Nat.le_refl 1, hiN, rfl, hPerm, fun h0 hr => ?_⟩
    rw [hPivOrig h0]
    exact ⟨hPiv0, hiN, hLeft, hRight⟩
  · have hNe : (first == first + BitVec.ofNat 64 (16 * i) - 16#64) = false := by
      rw [hSubM]
      have h0 := bv64_ptr_eq_iff_16 hVa (Nat.zero_le _) (show i - 1 ≤ ys.length by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0]; simp [show 0 ≠ i - 1 by omega]
    rw [ite_f hNe]
    prog_enter
    refine wpOps_load_pod16_v128 (A := partLeftArch P ext onExit) (i := i - 1)
      rfl (by omega) hBound64 ?_ ?_
    · simp [envGet, Val.as64, hSubM]
    refine wpOps_store_pod16_v128 (A := partLeftArch P ext onExit) (i := 0)
      (v := ys[i - 1]'(by omega)) rfl (by omega) hBound64 ?_ ?_ ?_
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_lo (A := partLeftArch P ext onExit) (i := i - 1) (lo' := piv.1)
      rfl (by simp; omega) (by simp; omega) ?_ ?_ ?_
    · simp [envGet, Val.as64, hSub]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_hi (A := partLeftArch P ext onExit) (i := i - 1) (hi' := piv.2)
      rfl (by simp; omega) (by simp; omega) ?_ ?_ ?_
    · simp [envGet, Val.as64, hSub]
    · simp [envGet]
    rw [list_set_pod16_pair (ys.set 0 (ys[i - 1]'(by omega))) (by simp; omega) piv]
    have hSwapEq : (ys.set 0 (ys[i - 1]'(by omega))).set (i - 1) piv = listSwap ys 0 (i - 1) := by
      rw [listSwap_eq_set_set ys (by omega) (by omega), hPiv0]
    rw [hSwapEq]
    prog_steps_block
    dsimp only [partLeftRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes (listSwap ys 0 (i - 1))) ∗
      reader.mem) ∗ ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ (listSwap ys 0 (i - 1)))
    refine Entails.trans ?_ (sepExists_intro _ i)
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    have hSwapLen : (listSwap ys 0 (i - 1)).length = ys.length := listSwap_length ys 0 (i - 1)
    refine ⟨hi1, by rw [hSwapLen]; exact hiN, rfl, (listSwap_perm ys 0 (i - 1)).trans hPerm,
      fun h0 hr => ?_⟩
    rw [hPivOrig h0]
    refine ⟨?_, by rw [hSwapLen]; exact hiN, ?_, ?_⟩
    · rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
    · intro t ht hti
      by_cases ht0 : t = 0
      · subst ht0; rw [listSwap_getElem_left ys (by omega) (by omega)]
        exact hLeft (i - 1) (by omega) (by omega)
      · by_cases htm : t = i - 1
        · subst htm; rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
          exact hord.irrefl piv
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) ht0 htm]
          exact hLeft t (by omega) hti
    · intro t ht hti
      rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hRight t (by omega) hti

/-! ## 3. Main Hoare Swap Loop (`B42`–`B61`) -/

/-- Inner forward scan `B45`–`B52`/`B44`: increments `i` until `reader.lexLt piv ys[i'] = true`,
    guaranteed to terminate before or at `j` because `reader.lexLt piv ys[j] = true`. -/
private theorem wpPartLeft_B45_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {ys : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {j : Nat}
    (hBound64 : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, reader.valid x) (hPivValid : reader.valid piv)
    (hjN : j < ys.length) (hGtJ : reader.lexLt piv (ys[j]'hjN) = true)
    (rem : Nat) :
    ∀ (i : Nat),
      j - i = rem → i < j →
      (∀ t (ht : t < ys.length), t ≤ i → reader.lexLt piv (ys[t]'ht) = false) →
      (∀ i' (hi' : i' < ys.length),
        i < i' → i' ≤ j →
        (∀ t (ht : t < ys.length), t < i' → reader.lexLt piv (ys[t]'ht) = false) →
        reader.lexLt piv (ys[i']'hi') = true →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 54
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * i'))]) →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab post 45
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  induction rem with
  | zero => intro i hrem hij; omega
  | succ rem' ih =>
    intro i hrem hij hLeft hCont
    have hi1N : i + 1 < ys.length := by omega
    let b := ys[i + 1]'hi1N
    have hValB : reader.valid b := hValid _ (List.getElem_mem hi1N)
    have hLenA : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivValid
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hFalseNext : reader.lexLt piv b = false →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 45
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1)))] := by
      intro hCmp
      have hij1 : i + 1 < j := by
        by_cases hEq : i + 1 = j
        · exfalso; subst hEq; rw [hCmp] at hGtJ; exact Bool.noConfusion hGtJ
        · omega
      have hLeft1 : ∀ t (ht : t < ys.length), t ≤ i + 1 → reader.lexLt piv (ys[t]'ht) = false := by
        intro t ht hti
        by_cases hteq : t = i + 1
        · subst hteq; exact hCmp
        · exact hLeft t ht (by omega)
      exact ih (i + 1) (by omega) hij1 hLeft1 (fun i' hi' hlt hle hL hG =>
        hCont i' hi' (by omega) hle hL hG)
    have hTrueNext : reader.lexLt piv b = true →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 54
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1)))] := by
      intro hCmp
      exact hCont (i + 1) hi1N (by omega) (by omega) (fun t ht hti => hLeft t ht (by omega)) hCmp
    have hB44 : ∀ (flag : Bool), reader.lexLt piv b = flag →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 44
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
             .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
      intro flag hEq
      prog_enter; prog_steps_block
      cases flag with
      | false =>
        have hc : ((0#32 : BitVec 32) != 0#32) = false := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hc]
        exact hFalseNext hEq
      | true =>
        have hc : ((1#32 : BitVec 32) != 0#32) = true := by decide
        simp only [↓reduceIte, hc]
        exact hTrueNext hEq
    -- Inner byte comparison loop at B48
    let Inv48 : Nat → List Val → SepProp := fun remA args =>
      ∃ₛ (k : Nat),
        ⌜k < piv.2.toNat ∧ k < b.2.toNat ∧ remA = piv.2.toNat - 1 - k ∧
          reader.lexLt piv b = bytesLt ((reader.bytesOf piv).drop k) ((reader.bytesOf b).drop k) ∧
          args = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (b.1 + BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
            .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
            .int .w64 (piv.1 + BitVec.ofNat 64 k) ]⌝ ∗
        (reader.mem ∗ ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0) .full tmpBs)
    have hLoop48 := wpBlockTerm_loop_gen (A := partLeftArch P ext onExit) (lm := .erased)
      (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartLeftPod16Lex_l2)
      (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
      48 Inv48 (fun remA args ih48 => by
      refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkB, hRem, hDrop, hArgs⟩ => ?_
      subst hArgs
      have hkA' : k < (reader.bytesOf piv).length := by omega
      have hkB' : k < (reader.bytesOf b).length := by omega
      prog_enter
      prog_pure_n 2
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := piv) (i := k)
        rfl hPivValid hkA ?_ ?_
      · rfl
      prog_pure_n 3
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := b) (i := k)
        rfl hValB hkB ?_ ?_
      · rfl
      prog_steps_block
      rw [bv8_zext32_ult]
      by_cases hlt : (reader.bytesOf piv)[k]'hkA' < (reader.bytesOf b)[k]'hkB'
      · simp only [hlt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt piv b = true := by
          rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkB' hlt
        exact Entails.trans (by sep_perm) (hTrueNext hRes)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hgt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkA'
        · simp only [hgt, decide_true, ↓reduceIte]
          have hRes : reader.lexLt piv b = false := by
            rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkB' hlt hgt
          exact Entails.trans (by sep_perm) (hFalseNext hRes)
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hDropNext : reader.lexLt piv b =
              bytesLt ((reader.bytesOf piv).drop (k + 1)) ((reader.bytesOf b).drop (k + 1)) := by
            rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkB' hlt hgt
          prog_enter; prog_steps_block
          have hEqA : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
              decide (piv.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
          have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
              decide (b.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
          rw [hEqA, hEqB]
          by_cases hAend : piv.2.toNat - 1 - k = 0
          · simp only [hAend, decide_true, ↓reduceIte]
            have hRes : reader.lexLt piv b = decide (k + 1 < b.2.toNat) := by
              rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · have hF : reader.lexLt piv b = false := by rw [hRes]; exact decide_eq_false (by omega)
              simp only [hBend, decide_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB44 false hF)
            · have hT : reader.lexLt piv b = true := by rw [hRes]; exact decide_eq_true (by omega)
              simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB44 true hT)
          · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block
            rw [bv64_bne_zero_ofNat (by have := b.2.isLt; omega)]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - k ≠ 0))]
              simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
              prog_enter; prog_steps_block
              have hF : reader.lexLt piv b = false := by
                rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
              exact Entails.trans (by sep_perm) (hFalseNext hF)
            · rw [decide_eq_true (by omega : b.2.toNat - 1 - k ≠ 0)]
              simp only [↓reduceIte]
              rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
                bv64_sub1_ofNat_pred hAend piv.2.isLt, bv64_sub1_ofNat_pred hBend b.2.isLt]
              refine Entails.trans ?_ (ih48 (piv.2.toNat - 1 - (k + 1)) _ (by omega))
              dsimp only [Inv48]
              refine Entails.trans ?_ (sepExists_intro _ (k + 1))
              exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
    )
    -- Step B45 -> B46 -> B47 -> B48
    prog_enter
    prog_pure_n 2
    refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := i + 1)
      rfl hi1N hBound64 ?_ ?_
    · simp [envGet, Val.as64, bv64_16_mul_add_16]
    prog_pure_n 2
    refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := i + 1)
      rfl hi1N hBound64 ?_ ?_
    · simp [envGet, Val.as64, bv64_16_mul_add_24]
    prog_steps_block
    rw [bv64_16_mul_add_16, bv64_eq_zero_iff piv.2, bv64_eq_zero_iff b.2]
    by_cases ha0 : piv.2.toNat = 0
    · simp only [ha0, decide_true, ite_true]
      have hRes := bytesLt_of_zero_left reader hPivValid hValB ha0
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB44 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        exact hB44 true (by rw [hRes]; exact decide_eq_true hb0)
    · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      rw [bv64_eq_zero_iff b.2]
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB44 false (bytesLt_of_zero_right reader hValB hb0)
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        prog_enter; prog_steps_block
        rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
        have hStart := hLoop48 (piv.2.toNat - 1 - 0)
          [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (b.1 + BitVec.ofNat 64 0),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - 0)),
            .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - 0)),
            .int .w64 (piv.1 + BitVec.ofNat 64 0) ]
        simp only [BitVec.add_zero] at hStart
        refine Entails.trans ?_ hStart
        dsimp only [Inv48]
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
        · simp [SliceBytesReader.lexLt]
        · simp

/-- Inner backward scan `B54`–`B61`/`B53`: decrements `j` until `reader.lexLt piv ys[j'] = false`,
    guaranteed to terminate because `ys[0] = piv` and `reader.lexLt piv piv = false`. -/
private theorem wpPartLeft_B54_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {ys : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hBound64 : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, reader.valid x) (hPivValid : reader.valid piv)
    (h0 : 0 < ys.length) (hPiv0 : ys[0]'h0 = piv)
    (j : Nat) :
    0 < j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → reader.lexLt piv (ys[t]'ht) = true) →
    (∀ j' (hj' : j' < ys.length),
      j' < j →
      (∀ t (ht : t < ys.length), j' < t → reader.lexLt piv (ys[t]'ht) = true) →
      reader.lexLt piv (ys[j']'hj') = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab post 42
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * i))]) →
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk P ext onExit ab post 54
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hord := strictWeakOrder_lexLt reader
  induction j with
  | zero => intro hj0; omega
  | succ j' ih =>
    intro _ hjN hRight hCont
    have hj'N : j' < ys.length := by omega
    let b := ys[j']'hj'N
    have hValB : reader.valid b := hValid _ (List.getElem_mem hj'N)
    have hLenA : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivValid
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
        first + BitVec.ofNat 64 (16 * j') := by
      simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
    have hFalseNext : reader.lexLt piv b = false →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 42
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
      intro hCmp
      exact hCont j' hj'N (by omega) (fun t ht hlt => hRight t ht (by omega)) hCmp
    have hTrueNext : reader.lexLt piv b = true →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 54
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
      intro hCmp
      have hj'Pos : 0 < j' := by
        by_cases h0eq : j' = 0
        · exfalso; subst h0eq; simp only [b, hPiv0, hord.irrefl] at hCmp
          exact Bool.noConfusion hCmp
        · omega
      have hRight' : ∀ t (ht : t < ys.length), j' ≤ t → reader.lexLt piv (ys[t]'ht) = true := by
        intro t ht hge
        by_cases hteq : t = j'
        · subst hteq; exact hCmp
        · exact hRight t ht (by omega)
      exact ih hj'Pos (by omega) hRight' (fun j'' hj'' hlt hR hL =>
        hCont j'' hj'' (by omega) hR hL)
    have hB53 : ∀ (flag : Bool), reader.lexLt piv b = flag →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab post 53
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
      intro flag hEq
      prog_enter; prog_steps_block
      cases flag with
      | false =>
        have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hc]
        exact hFalseNext hEq
      | true =>
        have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = false := by decide
        simp only [↓reduceIte, hc, Bool.false_eq_true]
        exact hTrueNext hEq
    -- Inner byte comparison loop at B57
    let Inv57 : Nat → List Val → SepProp := fun remA args =>
      ∃ₛ (k : Nat),
        ⌜k < piv.2.toNat ∧ k < b.2.toNat ∧ remA = piv.2.toNat - 1 - k ∧
          reader.lexLt piv b = bytesLt ((reader.bytesOf piv).drop k) ((reader.bytesOf b).drop k) ∧
          args = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (b.1 + BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
            .int .w64 (first + BitVec.ofNat 64 (16 * i)),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
            .int .w64 (piv.1 + BitVec.ofNat 64 k) ]⌝ ∗
        (reader.mem ∗ ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0) .full tmpBs)
    have hLoop57 := wpBlockTerm_loop_gen (A := partLeftArch P ext onExit) (lm := .erased)
      (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartLeftPod16Lex_l2)
      (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
      57 Inv57 (fun remA args ih57 => by
      refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkB, hRem, hDrop, hArgs⟩ => ?_
      subst hArgs
      have hkA' : k < (reader.bytesOf piv).length := by omega
      have hkB' : k < (reader.bytesOf b).length := by omega
      prog_enter
      prog_pure_n 2
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := piv) (i := k)
        rfl hPivValid hkA ?_ ?_
      · rfl
      prog_pure_n 3
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := b) (i := k)
        rfl hValB hkB ?_ ?_
      · rfl
      prog_steps_block
      rw [bv8_zext32_ult]
      by_cases hlt : (reader.bytesOf piv)[k]'hkA' < (reader.bytesOf b)[k]'hkB'
      · simp only [hlt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt piv b = true := by
          rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkB' hlt
        exact Entails.trans (by sep_perm) (hTrueNext hRes)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hgt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkA'
        · simp only [hgt, decide_true, ↓reduceIte]
          have hRes : reader.lexLt piv b = false := by
            rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkB' hlt hgt
          exact Entails.trans (by sep_perm) (hFalseNext hRes)
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hDropNext : reader.lexLt piv b =
              bytesLt ((reader.bytesOf piv).drop (k + 1)) ((reader.bytesOf b).drop (k + 1)) := by
            rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkB' hlt hgt
          prog_enter; prog_steps_block
          have hEqA : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
              decide (piv.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
          have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
              decide (b.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
          rw [hEqA, hEqB]
          by_cases hAend : piv.2.toNat - 1 - k = 0
          · simp only [hAend, decide_true, ↓reduceIte]
            have hRes : reader.lexLt piv b = decide (k + 1 < b.2.toNat) := by
              rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · have hF : reader.lexLt piv b = false := by rw [hRes]; exact decide_eq_false (by omega)
              simp only [hBend, decide_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB53 false hF)
            · have hT : reader.lexLt piv b = true := by rw [hRes]; exact decide_eq_true (by omega)
              simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB53 true hT)
          · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block
            rw [bv64_bne_zero_ofNat (by have := b.2.isLt; omega)]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - k ≠ 0))]
              simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
              prog_enter; prog_steps_block
              have hF : reader.lexLt piv b = false := by
                rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
              exact Entails.trans (by sep_perm) (hFalseNext hF)
            · rw [decide_eq_true (by omega : b.2.toNat - 1 - k ≠ 0)]
              simp only [↓reduceIte]
              rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
                bv64_sub1_ofNat_pred hAend piv.2.isLt, bv64_sub1_ofNat_pred hBend b.2.isLt]
              refine Entails.trans ?_ (ih57 (piv.2.toNat - 1 - (k + 1)) _ (by omega))
              dsimp only [Inv57]
              refine Entails.trans ?_ (sepExists_intro _ (k + 1))
              exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
    )
    -- Step B54 -> B55 -> B56 -> B57
    prog_enter
    prog_pure_n 2
    refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := j')
      rfl hj'N hBound64 ?_ ?_
    · simp [envGet, Val.as64, hSubJ]
    prog_pure_n 2
    refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := j')
      rfl hj'N hBound64 ?_ ?_
    · simp [envGet, Val.as64, hSubJ]
    prog_steps_block
    rw [hSubJ, bv64_eq_zero_iff piv.2, bv64_eq_zero_iff b.2]
    by_cases ha0 : piv.2.toNat = 0
    · simp only [ha0, decide_true, ite_true]
      have hRes := bytesLt_of_zero_left reader hPivValid hValB ha0
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB53 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        exact hB53 true (by rw [hRes]; exact decide_eq_true hb0)
    · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      rw [bv64_eq_zero_iff b.2]
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB53 false (bytesLt_of_zero_right reader hValB hb0)
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        prog_enter; prog_steps_block
        rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
        have hStart := hLoop57 (piv.2.toNat - 1 - 0)
          [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (b.1 + BitVec.ofNat 64 0),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - 0)),
            .int .w64 (first + BitVec.ofNat 64 (16 * i)),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - 0)),
            .int .w64 (piv.1 + BitVec.ofNat 64 0) ]
        simp only [BitVec.add_zero] at hStart
        refine Entails.trans ?_ hStart
        dsimp only [Inv57]
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
        · simp [SliceBytesReader.lexLt]
        · simp

/-- Main Hoare swap loop `B42` → `B43` → `B45` → `B54` → `B42`, exiting to `B62`. -/
private theorem wpPartLeft_B42_loop
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {piv : Pod16}
    (hVaOrig : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ xs, reader.valid x)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPivValid : reader.valid piv)
    (gap : Nat) :
    ∀ (ys : List Pod16) (tmpBs : List (BitVec 8)) (i j : Nat),
      j - i ≤ gap →
      ys.Perm xs → tmpBs.length = 16 →
      (hi1 : 1 ≤ i) → (hiN : i < ys.length) → (hjN : j < ys.length) →
      ys[0]'(by omega) = piv →
      (∀ t (ht : t < ys.length), t < i → reader.lexLt piv (ys[t]'ht) = false) →
      reader.lexLt piv (ys[i]'hiN) = true →
      (∀ t (ht : t < ys.length), j < t → reader.lexLt piv (ys[t]'ht) = true) →
      reader.lexLt piv (ys[j]'hjN) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 42
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  induction gap with
  | zero =>
    intro ys tmpBs i j hgap hPerm hTmpLen hi1 hiN hjN hPiv0 hLeft hGtI hRight hLeJ
    have hLenEq : ys.length = xs.length := hPerm.length_eq
    have hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48 := by rw [hLenEq]; exact hVaOrig
    have hLe : j ≤ i := by omega
    prog_enter
    prog_steps_block
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hLe])]
    have hjLtI : j < i := by
      by_cases hij : j = i
      · exfalso; subst hij; rw [hGtI] at hLeJ; exact Bool.noConfusion hLeJ
      · omega
    exact wpPartLeft_B62_finish hVa hPerm hTmpLen hi1 (by omega) hPivOrig hPiv0 hLeft
      (fun t ht hti => hRight t ht (by omega))
  | succ gap' ih =>
    intro ys tmpBs i j hgap hPerm hTmpLen hi1 hiN hjN hPiv0 hLeft hGtI hRight hLeJ
    have hLenEq : ys.length = xs.length := hPerm.length_eq
    have hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48 := by rw [hLenEq]; exact hVaOrig
    have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
    prog_enter
    prog_steps_block
    by_cases hij : i < j
    · have hNotLe : ¬ (j ≤ i) := by omega
      rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hNotLe])]
      -- B43: swap ys[i] and ys[j] via [ab 0]
      prog_enter
      refine wpOps_load_pod16_v128 (A := partLeftArch P ext onExit) (i := i)
        rfl hiN hBound64 ?_ ?_
      · simp [envGet, Val.as64]
      prog_steps_block
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes ys) ∗
        (reader.mem ∗ ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN))))))
        (by sep_perm) ?_
      refine wpOps_load_pod16_v128 (A := partLeftArch P ext onExit) (i := j)
        rfl hjN hBound64 ?_ ?_
      · simp [envGet, Val.as64]
      refine wpOps_store_pod16_v128 (A := partLeftArch P ext onExit) (i := i)
        (v := ys[j]'hjN) rfl hiN hBound64 ?_ ?_ ?_
      · simp [envGet, Val.as64]
      · simp [envGet]
      prog_steps_block
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes (ys.set i (ys[j]'hjN))) ∗
        (reader.mem ∗ ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN))))))
        (by sep_perm) ?_
      refine wpOps_store_pod16_v128 (A := partLeftArch P ext onExit) (i := j)
        (v := ys[i]'hiN) rfl (by simp; omega) (by simp; omega) ?_ ?_ ?_
      · simp [envGet, Val.as64]
      · simp [envGet]
      rw [← listSwap_eq_set_set ys hiN hjN]
      have hEncLen : (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))).length = 16 := by
        simp [Val.encodeLE]
      prog_term
      let ys1 := listSwap ys i j
      have hPerm1 : ys1.Perm xs := (listSwap_perm ys i j).trans hPerm
      have hLen1 : ys1.length = ys.length := listSwap_length ys i j
      have hValid1 : ∀ x ∈ ys1, reader.valid x := valid_of_perm hValidOrig hPerm1
      have hBound1 : 16 * ys1.length ≤ 2 ^ 64 := by rw [hLen1]; exact hBound64
      have hPiv01 : ys1[0]'(by omega) = piv := by
        dsimp only [ys1]
        rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) (by omega)]
        exact hPiv0
      have hGtJ1 : reader.lexLt piv (ys1[j]'(by omega)) = true := by
        dsimp only [ys1]; rw [listSwap_getElem_right ys hiN hjN]; exact hGtI
      have hLeft1 : ∀ t (ht : t < ys1.length), t ≤ i → reader.lexLt piv (ys1[t]'ht) = false := by
        intro t ht hti
        dsimp only [ys1]
        by_cases hteq : t = i
        · subst hteq; rw [listSwap_getElem_left ys hiN hjN]; exact hLeJ
        · rw [listSwap_getElem_other ys hiN hjN (by omega) hteq (by omega)]
          exact hLeft t (by omega) (by omega)
      have hRight1 : ∀ t (ht : t < ys1.length), j ≤ t → reader.lexLt piv (ys1[t]'ht) = true := by
        intro t ht hjt
        dsimp only [ys1]
        by_cases hteq : t = j
        · subst hteq; rw [listSwap_getElem_right ys hiN hjN]; exact hGtI
        · rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) hteq]
          exact hRight t (by omega) (by omega)
      refine wpPartLeft_B45_scan hBound1 hValid1 hPivValid (by omega) hGtJ1 (j - i) i rfl hij hLeft1 ?_
      intro i' hi' hii' hi'j hLeft' hGtI'
      refine wpPartLeft_B54_scan hBound1 hValid1 hPivValid (by omega) hPiv01 j (by omega) (by omega) hRight1 ?_
      intro j' hj' hj'lt hRight' hLeJ'
      exact ih ys1 _ i' j' (by omega) hPerm1 hEncLen
        (by omega) hi' hj' hPiv01 hLeft' hGtI' hRight' hLeJ'
    · have hLe : j ≤ i := by omega
      rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hLe])]
      have hjLtI : j < i := by
        by_cases heq : j = i
        · exfalso; subst heq; rw [hGtI] at hLeJ; exact Bool.noConfusion hLeJ
        · omega
      exact wpPartLeft_B62_finish hVa hPerm hTmpLen hi1 (by omega) hPivOrig hPiv0 hLeft
        (fun t ht hti => hRight t ht (by omega))

/-! ## 4. Initial Backward Scan (`B32`–`B41`) & Join Blocks (`B31`, `B65`) -/

/-- Initial backward scan `B32`–`B41`: starts with `(b.1, b.2) = xs[j - 1]` already loaded,
    decrements `j` while `reader.lexLt piv xs[j - 1] = true`, then enters `B42`. -/
private theorem wpPartLeft_B32_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hPivValid : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i < xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), t < i → reader.lexLt piv (xs[t]'ht) = false)
    (hGtI : reader.lexLt piv (xs[i]'hiN) = true)
    (j : Nat) :
    (hj0 : 0 < j) → (hjN : j ≤ xs.length) →
    (∀ t (ht : t < xs.length), j ≤ t → reader.lexLt piv (xs[t]'ht) = true) →
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 32
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (xs[j - 1]'(by omega)).1, .int .w64 (xs[j - 1]'(by omega)).2,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hord := strictWeakOrder_lexLt reader
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction j with
  | zero => intro hj0; omega
  | succ j' ih =>
    intro _ hjN hRight
    have hj'N : j' < xs.length := by omega
    have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) - 16#64 =
        first + BitVec.ofNat 64 (16 * j') := by
      simpa [Nat.add_sub_cancel] using bv64_16_mul_sub_16 first (i := j' + 1) (by omega)
    let b := xs[j']'hj'N
    have hValB : reader.valid b := hValid _ (List.getElem_mem hj'N)
    have hLenA : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivValid
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hB41 : reader.lexLt piv b = false →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 41
            [.int .w64 first, .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 (first + BitVec.ofNat 64 (16 * j'))] := by
      intro hCmp
      prog_enter; prog_steps_block
      exact wpPartLeft_B42_loop hVa hValid (fun _ => hPiv0) hPivValid (j' - i)
        xs tmpBs i j' (Nat.le_refl _) (List.Perm.refl _) hTmpLen hi1 hiN hj'N hPiv0
        hLeft hGtI (fun t ht hlt => hRight t ht (by omega)) hCmp
    have hB40 : reader.lexLt piv b = true →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 40
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 (first + BitVec.ofNat 64 (16 * j'))] := by
      intro hCmp
      have hj'Pos : 0 < j' := by
        by_cases h0eq : j' = 0
        · exfalso; subst h0eq; simp only [b, hPiv0, hord.irrefl] at hCmp
          exact Bool.noConfusion hCmp
        · omega
      have hSub32 : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xffffffffffffffe0#64 =
          first + BitVec.ofNat 64 (16 * (j' - 1)) := by
        simpa [show j' + 1 - 2 = j' - 1 by omega] using
          bv64_16_mul_add_neg32 first (i := j' + 1) (by omega)
      prog_enter
      prog_pure_n 2
      refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := j' - 1)
        rfl (by omega) hBound64 ?_ ?_
      · simp [envGet, Val.as64, hSub32]
      prog_pure_n 2
      refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := j' - 1)
        rfl (by omega) hBound64 ?_ ?_
      · simp [envGet, Val.as64, hSub32]
      prog_steps_block
      have hRight' : ∀ t (ht : t < xs.length), j' ≤ t → reader.lexLt piv (xs[t]'ht) = true := by
        intro t ht hge
        by_cases hteq : t = j'
        · subst hteq; exact hCmp
        · exact hRight t ht (by omega)
      exact ih hj'Pos (by omega) hRight'
    have hB39 : ∀ (flag : Bool), reader.lexLt piv b = flag →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 39
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
             .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 (first + BitVec.ofNat 64 (16 * j'))] := by
      intro flag hEq
      prog_enter; prog_steps_block
      cases flag with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        exact hB41 hEq
      | true =>
        have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
        simp only [↓reduceIte, hc, Bool.false_eq_true]
        exact hB40 hEq
    -- Inner byte comparison loop at B35
    let Inv35 : Nat → List Val → SepProp := fun remA args =>
      ∃ₛ (k : Nat),
        ⌜k < piv.2.toNat ∧ k < b.2.toNat ∧ remA = piv.2.toNat - 1 - k ∧
          reader.lexLt piv b = bytesLt ((reader.bytesOf piv).drop k) ((reader.bytesOf b).drop k) ∧
          args = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (b.1 + BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
            .int .w64 (first + BitVec.ofNat 64 (16 * i)),
            .int .w64 (first + BitVec.ofNat 64 (16 * j')),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
            .int .w64 (piv.1 + BitVec.ofNat 64 k) ]⌝ ∗
        (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
    have hLoop35 := wpBlockTerm_loop_gen (A := partLeftArch P ext onExit) (lm := .erased)
      (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartLeftPod16Lex_l2)
      (ab := ab) (post := partLeftRetPost reader xs first ab)
      (tailPost := partLeftRetPost reader xs first ab) (onExit := fun o _ => onExit o)
      35 Inv35 (fun remA args ih35 => by
      refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkB, hRem, hDrop, hArgs⟩ => ?_
      subst hArgs
      have hkA' : k < (reader.bytesOf piv).length := by omega
      have hkB' : k < (reader.bytesOf b).length := by omega
      prog_enter
      prog_pure_n 2
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := piv) (i := k)
        rfl hPivValid hkA ?_ ?_
      · rfl
      prog_pure_n 3
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := b) (i := k)
        rfl hValB hkB ?_ ?_
      · rfl
      prog_steps_block
      rw [bv8_zext32_ult]
      by_cases hlt : (reader.bytesOf piv)[k]'hkA' < (reader.bytesOf b)[k]'hkB'
      · simp only [hlt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt piv b = true := by
          rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkB' hlt
        exact Entails.trans (by sep_perm) (hB40 hRes)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hgt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkA'
        · simp only [hgt, decide_true, ↓reduceIte]
          have hRes : reader.lexLt piv b = false := by
            rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkB' hlt hgt
          exact Entails.trans (by sep_perm) (hB41 hRes)
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hDropNext : reader.lexLt piv b =
              bytesLt ((reader.bytesOf piv).drop (k + 1)) ((reader.bytesOf b).drop (k + 1)) := by
            rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkB' hlt hgt
          prog_enter; prog_steps_block
          have hEqA : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
              decide (piv.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
          have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
              decide (b.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
          rw [hEqA, hEqB]
          by_cases hAend : piv.2.toNat - 1 - k = 0
          · simp only [hAend, decide_true, ↓reduceIte]
            have hRes : reader.lexLt piv b = decide (k + 1 < b.2.toNat) := by
              rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · have hF : reader.lexLt piv b = false := by rw [hRes]; exact decide_eq_false (by omega)
              simp only [hBend, decide_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB39 false hF)
            · have hT : reader.lexLt piv b = true := by rw [hRes]; exact decide_eq_true (by omega)
              simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB39 true hT)
          · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block
            rw [bv64_bne_zero_ofNat (by have := b.2.isLt; omega)]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - k ≠ 0))]
              simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
              have hF : reader.lexLt piv b = false := by
                rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
              exact Entails.trans (by sep_perm) (hB39 false hF)
            · rw [decide_eq_true (by omega : b.2.toNat - 1 - k ≠ 0)]
              simp only [↓reduceIte]
              rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
                bv64_sub1_ofNat_pred hAend piv.2.isLt, bv64_sub1_ofNat_pred hBend b.2.isLt]
              refine Entails.trans ?_ (ih35 (piv.2.toNat - 1 - (k + 1)) _ (by omega))
              dsimp only [Inv35]
              refine Entails.trans ?_ (sepExists_intro _ (k + 1))
              exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
    )
    -- Step B32 -> B33 -> B34 -> B35
    prog_enter; prog_steps_block
    simp only [Nat.add_sub_cancel]
    rw [hSubJ, bv64_eq_zero_iff piv.2, bv64_eq_zero_iff b.2]
    by_cases ha0 : piv.2.toNat = 0
    · simp only [ha0, decide_true, ite_true]
      have hRes := bytesLt_of_zero_left reader hPivValid hValB ha0
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB39 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        exact hB39 true (by rw [hRes]; exact decide_eq_true hb0)
    · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      rw [bv64_eq_zero_iff b.2]
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB39 false (bytesLt_of_zero_right reader hValB hb0)
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        prog_enter; prog_steps_block
        rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
        have hStart := hLoop35 (piv.2.toNat - 1 - 0)
          [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (b.1 + BitVec.ofNat 64 0),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - 0)),
            .int .w64 (first + BitVec.ofNat 64 (16 * i)),
            .int .w64 (first + BitVec.ofNat 64 (16 * j')),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - 0)),
            .int .w64 (piv.1 + BitVec.ofNat 64 0) ]
        simp only [BitVec.add_zero] at hStart
        refine Entails.trans ?_ hStart
        dsimp only [Inv35]
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
        · simp [SliceBytesReader.lexLt]
        · simp

/-- Join block `B31` after initial forward scan: exits to `B42` → `B62` if `i = xs.length`,
    otherwise starts initial backward scan at `B32`. -/
private theorem wpPartLeft_B31_join
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hPivValid : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), t < i → reader.lexLt piv (xs[t]'ht) = false)
    (hGtIfLt : ∀ hi' : i < xs.length, reader.lexLt piv (xs[i]'hi') = true) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 31
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
         .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  prog_enter; prog_steps_block
  by_cases hiEqN : xs.length ≤ i
  · have hEq : i = xs.length := by omega
    subst hEq
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    prog_enter; prog_steps_block
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    exact wpPartLeft_B62_finish hVa (List.Perm.refl _) hTmpLen hi1 (Nat.le_refl _)
      (fun _ => hPiv0) hPiv0 hLeft (fun t ht hge => by omega)
  · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) hiN]; simp [hiEqN])]
    have hiLtN : i < xs.length := by omega
    exact wpPartLeft_B32_scan hVa hValid hPivValid hTmpLen hi1 hiLtN hPiv0 hLeft
      (hGtIfLt hiLtN) xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)

/-- Join block `B65` (entered from guarded scan `B27`): mirrors `B31`. -/
private theorem wpPartLeft_B65_join
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hPivValid : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), t < i → reader.lexLt piv (xs[t]'ht) = false)
    (hGtIfLt : ∀ hi' : i < xs.length, reader.lexLt piv (xs[i]'hi') = true) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 65
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
         .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  prog_enter; prog_steps_block
  by_cases hiEqN : xs.length ≤ i
  · have hEq : i = xs.length := by omega
    subst hEq
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    prog_enter; prog_steps_block
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    exact wpPartLeft_B62_finish hVa (List.Perm.refl _) hTmpLen hi1 (Nat.le_refl _)
      (fun _ => hPiv0) hPiv0 hLeft (fun t ht hge => by omega)
  · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) hiN]; simp [hiEqN])]
    prog_enter; prog_term
    have hiLtN : i < xs.length := by omega
    exact wpPartLeft_B32_scan hVa hValid hPivValid hTmpLen hi1 hiLtN hPiv0 hLeft
      (hGtIfLt hiLtN) xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)

/-! ## 5. Initial Forward Scans (`B8`–`B17` Unguarded, `B18`–`B30` Guarded) -/

/-- Unguarded initial forward scan `B10`–`B17`/`B9` (entered when `reader.lexLt piv xs[n - 1] = true`). -/
private theorem wpPartLeft_B10_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hPivValid : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 1 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (hGtLast : reader.lexLt piv (xs[xs.length - 1]'(by omega)) = true)
    (rem : Nat) :
    ∀ (i : Nat),
      (xs.length - 1) - i = rem → i < xs.length - 1 →
      (∀ t (ht : t < xs.length), t ≤ i → reader.lexLt piv (xs[t]'ht) = false) →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 10
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction rem with
  | zero => intro i hrem hilt; omega
  | succ rem' ih =>
    intro i hrem hilt hLeft
    have hi1N : i + 1 < xs.length := by omega
    let b := xs[i + 1]'hi1N
    have hValB : reader.valid b := hValid _ (List.getElem_mem hi1N)
    have hLenA : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivValid
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hFalseNext : reader.lexLt piv b = false →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 10
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
             .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1)))] := by
      intro hCmp
      have hilt1 : i + 1 < xs.length - 1 := by
        by_cases hEq : i + 1 = xs.length - 1
        · exfalso; simp only [b, hEq] at hCmp; rw [hCmp] at hGtLast; exact Bool.noConfusion hGtLast
        · omega
      have hLeft1 : ∀ t (ht : t < xs.length), t ≤ i + 1 → reader.lexLt piv (xs[t]'ht) = false := by
        intro t ht hti
        by_cases hteq : t = i + 1
        · subst hteq; exact hCmp
        · exact hLeft t ht (by omega)
      exact ih (i + 1) (by omega) hilt1 hLeft1
    have hTrueNext : reader.lexLt piv b = true →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 31
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
             .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1)))] := by
      intro hCmp
      exact wpPartLeft_B31_join hVa hValid hPivValid hTmpLen (by omega) (by omega) hPiv0
        (fun t ht hti => hLeft t ht (by omega)) (fun _ => hCmp)
    have hB9 : ∀ (flag : Bool), reader.lexLt piv b = flag →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 9
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
             .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
             .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
      intro flag hEq
      prog_enter; prog_steps_block
      cases flag with
      | false =>
        have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = false := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hc]
        exact hFalseNext hEq
      | true =>
        have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = true := by decide
        simp only [↓reduceIte, hc]
        exact hTrueNext hEq
    -- Inner byte comparison loop at B13
    let Inv13 : Nat → List Val → SepProp := fun remA args =>
      ∃ₛ (k : Nat),
        ⌜k < piv.2.toNat ∧ k < b.2.toNat ∧ remA = piv.2.toNat - 1 - k ∧
          reader.lexLt piv b = bytesLt ((reader.bytesOf piv).drop k) ((reader.bytesOf b).drop k) ∧
          args = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
            .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
            .int .w64 (b.1 + BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
            .int .w64 (piv.1 + BitVec.ofNat 64 k) ]⌝ ∗
        (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
    have hLoop13 := wpBlockTerm_loop_gen (A := partLeftArch P ext onExit) (lm := .erased)
      (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartLeftPod16Lex_l2)
      (ab := ab) (post := partLeftRetPost reader xs first ab)
      (tailPost := partLeftRetPost reader xs first ab) (onExit := fun o _ => onExit o)
      13 Inv13 (fun remA args ih13 => by
      refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkB, hRem, hDrop, hArgs⟩ => ?_
      subst hArgs
      have hkA' : k < (reader.bytesOf piv).length := by omega
      have hkB' : k < (reader.bytesOf b).length := by omega
      prog_enter
      prog_pure_n 2
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := piv) (i := k)
        rfl hPivValid hkA ?_ ?_
      · rfl
      prog_pure_n 3
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := b) (i := k)
        rfl hValB hkB ?_ ?_
      · rfl
      prog_steps_block
      rw [bv8_zext32_ult]
      by_cases hlt : (reader.bytesOf piv)[k]'hkA' < (reader.bytesOf b)[k]'hkB'
      · simp only [hlt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt piv b = true := by
          rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkB' hlt
        exact Entails.trans (by sep_perm) (hTrueNext hRes)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hgt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkA'
        · simp only [hgt, decide_true, ↓reduceIte]
          have hRes : reader.lexLt piv b = false := by
            rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkB' hlt hgt
          exact Entails.trans (by sep_perm) (hFalseNext hRes)
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hDropNext : reader.lexLt piv b =
              bytesLt ((reader.bytesOf piv).drop (k + 1)) ((reader.bytesOf b).drop (k + 1)) := by
            rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkB' hlt hgt
          prog_enter; prog_steps_block
          have hEqA : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
              decide (piv.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
          have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
              decide (b.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
          rw [hEqA, hEqB]
          by_cases hAend : piv.2.toNat - 1 - k = 0
          · simp only [hAend, decide_true, ↓reduceIte]
            have hRes : reader.lexLt piv b = decide (k + 1 < b.2.toNat) := by
              rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · have hF : reader.lexLt piv b = false := by rw [hRes]; exact decide_eq_false (by omega)
              simp only [hBend, decide_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB9 false hF)
            · have hT : reader.lexLt piv b = true := by rw [hRes]; exact decide_eq_true (by omega)
              simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB9 true hT)
          · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block
            rw [bv64_bne_zero_ofNat (by have := b.2.isLt; omega)]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - k ≠ 0))]
              simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
              prog_enter; prog_steps_block
              have hF : reader.lexLt piv b = false := by
                rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
              exact Entails.trans (by sep_perm) (hFalseNext hF)
            · rw [decide_eq_true (by omega : b.2.toNat - 1 - k ≠ 0)]
              simp only [↓reduceIte]
              rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
                bv64_sub1_ofNat_pred hAend piv.2.isLt, bv64_sub1_ofNat_pred hBend b.2.isLt]
              refine Entails.trans ?_ (ih13 (piv.2.toNat - 1 - (k + 1)) _ (by omega))
              dsimp only [Inv13]
              refine Entails.trans ?_ (sepExists_intro _ (k + 1))
              exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
    )
    -- Step B10 -> B11 -> B12 -> B13
    prog_enter
    prog_pure_n 2
    refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := i + 1)
      rfl hi1N hBound64 ?_ ?_
    · simp [envGet, Val.as64, bv64_16_mul_add_16]
    prog_pure_n 2
    refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := i + 1)
      rfl hi1N hBound64 ?_ ?_
    · simp [envGet, Val.as64, bv64_16_mul_add_24]
    prog_steps_block
    rw [bv64_16_mul_add_16, bv64_eq_zero_iff piv.2, bv64_eq_zero_iff b.2]
    by_cases ha0 : piv.2.toNat = 0
    · simp only [ha0, decide_true, ite_true]
      have hRes := bytesLt_of_zero_left reader hPivValid hValB ha0
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB9 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        exact hB9 true (by rw [hRes]; exact decide_eq_true hb0)
    · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      rw [bv64_eq_zero_iff b.2]
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB9 false (bytesLt_of_zero_right reader hValB hb0)
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        prog_enter; prog_steps_block
        rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
        have hStart := hLoop13 (piv.2.toNat - 1 - 0)
          [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - 0)),
            .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
            .int .w64 (b.1 + BitVec.ofNat 64 0),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - 0)),
            .int .w64 (piv.1 + BitVec.ofNat 64 0) ]
        simp only [BitVec.add_zero] at hStart
        refine Entails.trans ?_ hStart
        dsimp only [Inv13]
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
        · simp [SliceBytesReader.lexLt]
        · simp

/-- Guarded initial forward scan `B20`–`B30` (entered when `reader.lexLt piv xs[n - 1] = false`
    and `2 ≤ xs.length`). -/
private theorem wpPartLeft_B20_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hPivValid : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 1 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (rem : Nat) :
    ∀ (i : Nat),
      xs.length - i = rem → 1 ≤ i → i < xs.length →
      (∀ t (ht : t < xs.length), t < i → reader.lexLt piv (xs[t]'ht) = false) →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 20
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1)))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction rem with
  | zero => intro i hrem hi1 hiN; omega
  | succ rem' ih =>
    intro i hrem hi1 hiN hLeft
    let b := xs[i]'hiN
    have hValB : reader.valid b := hValid _ (List.getElem_mem hiN)
    have hLenA : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivValid
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hB28 : reader.lexLt piv b = false →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 28
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
             .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
      intro hCmp
      have hLeft1 : ∀ t (ht : t < xs.length), t < i + 1 → reader.lexLt piv (xs[t]'ht) = false := by
        intro t ht hti
        by_cases hteq : t = i
        · subst hteq; exact hCmp
        · exact hLeft t ht (by omega)
      prog_enter; prog_steps_block
      rw [bv64_16_mul_add_16, bv64_ptr_ult_iff_16 hVa (by omega) (Nat.le_refl _)]
      by_cases hi1Lt : i + 1 < xs.length
      · simp only [hi1Lt, decide_true, ↓reduceIte]
        simpa [Nat.add_sub_cancel] using ih (i + 1) (by omega) (by omega) hi1Lt hLeft1
      · simp only [hi1Lt, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_term
        exact wpPartLeft_B31_join hVa hValid hPivValid hTmpLen (by omega) (by omega) hPiv0
          hLeft1 (fun h => by omega)
    have hB30 : reader.lexLt piv b = true →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 30
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
             .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
      intro hCmp
      prog_enter; prog_steps_block
      exact wpPartLeft_B31_join hVa hValid hPivValid hTmpLen hi1 (by omega) hPiv0
        hLeft (fun _ => hCmp)
    have hB27 : ∀ (flag : Bool), reader.lexLt piv b = flag →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 27
            [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 piv.2, .int .w64 piv.1,
             .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
             .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
      intro flag hEq
      prog_enter; prog_steps_block
      cases flag with
      | false =>
        have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = false := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hc]
        exact hB28 hEq
      | true =>
        have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = true := by decide
        simp only [↓reduceIte, hc]
        exact wpPartLeft_B65_join hVa hValid hPivValid hTmpLen hi1 (by omega) hPiv0
          hLeft (fun _ => hEq)
    -- Inner byte comparison loop at B23
    let Inv23 : Nat → List Val → SepProp := fun remA args =>
      ∃ₛ (k : Nat),
        ⌜k < piv.2.toNat ∧ k < b.2.toNat ∧ remA = piv.2.toNat - 1 - k ∧
          reader.lexLt piv b = bytesLt ((reader.bytesOf piv).drop k) ((reader.bytesOf b).drop k) ∧
          args = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
            .int .w64 (piv.1 + BitVec.ofNat 64 k),
            .int .w64 (b.1 + BitVec.ofNat 64 k),
            .int .w64 (first + BitVec.ofNat 64 (16 * i)),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)) ]⌝ ∗
        (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
    have hLoop23 := wpBlockTerm_loop_gen (A := partLeftArch P ext onExit) (lm := .erased)
      (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartLeftPod16Lex_l2)
      (ab := ab) (post := partLeftRetPost reader xs first ab)
      (tailPost := partLeftRetPost reader xs first ab) (onExit := fun o _ => onExit o)
      23 Inv23 (fun remA args ih23 => by
      refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkB, hRem, hDrop, hArgs⟩ => ?_
      subst hArgs
      have hkA' : k < (reader.bytesOf piv).length := by omega
      have hkB' : k < (reader.bytesOf b).length := by omega
      prog_enter
      prog_pure_n 2
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := piv) (i := k)
        rfl hPivValid hkA ?_ ?_
      · rfl
      prog_pure_n 3
      refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := b) (i := k)
        rfl hValB hkB ?_ ?_
      · rfl
      prog_steps_block
      rw [bv8_zext32_ult]
      by_cases hlt : (reader.bytesOf piv)[k]'hkA' < (reader.bytesOf b)[k]'hkB'
      · simp only [hlt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt piv b = true := by
          rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkB' hlt
        exact Entails.trans (by sep_perm) (hB30 hRes)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hgt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkA'
        · simp only [hgt, decide_true, ↓reduceIte]
          have hRes : reader.lexLt piv b = false := by
            rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkB' hlt hgt
          exact Entails.trans (by sep_perm) (hB28 hRes)
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hDropNext : reader.lexLt piv b =
              bytesLt ((reader.bytesOf piv).drop (k + 1)) ((reader.bytesOf b).drop (k + 1)) := by
            rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkB' hlt hgt
          prog_enter; prog_steps_block
          have hEqA : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
              decide (piv.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
          have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
              decide (b.2.toNat - 1 - k = 0) :=
            bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
          rw [hEqA, hEqB]
          by_cases hAend : piv.2.toNat - 1 - k = 0
          · simp only [hAend, decide_true, ↓reduceIte]
            have hRes : reader.lexLt piv b = decide (k + 1 < b.2.toNat) := by
              rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · have hF : reader.lexLt piv b = false := by rw [hRes]; exact decide_eq_false (by omega)
              simp only [hBend, decide_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB27 false hF)
            · have hT : reader.lexLt piv b = true := by rw [hRes]; exact decide_eq_true (by omega)
              simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Entails.trans (by sep_perm) (hB27 true hT)
          · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block
            rw [bv64_bne_zero_ofNat (by have := b.2.isLt; omega)]
            by_cases hBend : b.2.toNat - 1 - k = 0
            · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - k ≠ 0))]
              simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
              have hF : reader.lexLt piv b = false := by
                rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
              exact Entails.trans (by sep_perm) (hB27 false hF)
            · rw [decide_eq_true (by omega : b.2.toNat - 1 - k ≠ 0)]
              simp only [↓reduceIte]
              rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
                bv64_sub1_ofNat_pred hAend piv.2.isLt, bv64_sub1_ofNat_pred hBend b.2.isLt]
              refine Entails.trans ?_ (ih23 (piv.2.toNat - 1 - (k + 1)) _ (by omega))
              dsimp only [Inv23]
              refine Entails.trans ?_ (sepExists_intro _ (k + 1))
              exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
    )
    -- Step B20 -> B21 -> B22 -> B23
    have hPrev24 : first + BitVec.ofNat 64 (16 * (i - 1)) + 24#64 =
        first + BitVec.ofNat 64 (16 * i) + 8#64 := by
      simpa [show i - 1 + 1 = i by omega] using bv64_16_mul_add_24 first (i - 1)
    have hPrev16 : first + BitVec.ofNat 64 (16 * (i - 1)) + 16#64 =
        first + BitVec.ofNat 64 (16 * i) := by
      simpa [show i - 1 + 1 = i by omega] using bv64_16_mul_add_16 first (i - 1)
    prog_enter
    prog_pure_n 2
    refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := i)
      rfl hiN hBound64 ?_ ?_
    · simp [envGet, Val.as64, hPrev24]
    prog_steps_block
    rw [bv64_eq_zero_iff piv.2, bv64_eq_zero_iff b.2]
    by_cases ha0 : piv.2.toNat = 0
    · simp only [ha0, decide_true, ite_true]
      have hRes := bytesLt_of_zero_left reader hPivValid hValB ha0
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB27 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        exact hB27 true (by rw [hRes]; exact decide_eq_true hb0)
    · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      rw [bv64_eq_zero_iff b.2]
      by_cases hb0 : b.2.toNat = 0
      · simp only [hb0, decide_true, ite_true]
        exact hB27 false (bytesLt_of_zero_right reader hValB hb0)
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        prog_enter
        prog_pure_n 2
        refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := i)
          rfl hiN hBound64 ?_ ?_
        · simp [envGet, Val.as64, hPrev16]
        prog_steps_block
        rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
        have hStart := hLoop23 (piv.2.toNat - 1 - 0)
          [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
            .int .w64 piv.2, .int .w64 piv.1,
            .int .w64 (xs[xs.length - 1]'(by omega)).1, .int .w64 (xs[xs.length - 1]'(by omega)).2,
            .int .w64 (piv.1 + BitVec.ofNat 64 0),
            .int .w64 (b.1 + BitVec.ofNat 64 0),
            .int .w64 (first + BitVec.ofNat 64 (16 * i)),
            .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - 0)),
            .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - 0)) ]
        simp only [BitVec.add_zero] at hStart
        refine Entails.trans ?_ hStart
        dsimp only [Inv23]
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
        · simp [SliceBytesReader.lexLt]
        · simp

/-! ## 6. Entry Comparison (`B0`–`B7`) & Exported `FnSpecAt` / `AbiCallOk` -/

private theorem wpPartLeft_entry
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first compArg : BitVec 64} {ab : AllocaId → BitVec 64}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hLen : 1 ≤ xs.length)
    (hValid : ∀ x ∈ xs, reader.valid x) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsToUninit (ab 0) 16) ⊢
      wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 0
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
         .int .w64 compArg] := by
  have hord := strictWeakOrder_lexLt reader
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  let piv := xs[0]'(by omega)
  let lastElem := xs[xs.length - 1]'(by omega)
  have hPivValid : reader.valid piv := hValid _ (List.getElem_mem (by omega))
  have hLastValid : reader.valid lastElem := hValid _ (List.getElem_mem (by omega))
  have hLenA : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivValid
  have hLenB : (reader.bytesOf lastElem).length = lastElem.2.toNat := reader.len_eq lastElem hLastValid
  prog_enter
  prog_pure_n 2
  refine Entails.trans (Q := ptsToUninit (ab 0) 16 ∗
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)) (by sep_perm) ?_
  refine (instElimUninitArm64ProgWpOpsLoad P ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
    _ _ _ _ _).elim_uninit (ab 0) 16 _ ?_
  intro tmpBs hTmpLen
  refine Entails.trans (P := ptsTo (ab 0) .full tmpBs ∗
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem))
    (Q := ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗
      ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
  have hB8 : reader.lexLt piv lastElem = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 8
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 lastElem.1, .int .w64 lastElem.2] := by
    intro hCmp
    prog_enter; prog_steps_block
    have hGt1 : 0 < xs.length - 1 := by
      by_cases h1 : xs.length = 1
      · exfalso
        have h0eq : xs.length - 1 = 0 := by omega
        have hEq : lastElem = piv := by simp only [lastElem, piv, h0eq]
        rw [hEq, hord.irrefl] at hCmp
        exact Bool.noConfusion hCmp
      · omega
    have h10 := wpPartLeft_B10_scan (P := P) (ext := ext) (onExit := onExit) (ab := ab)
      hVa hValid hPivValid hTmpLen hLen rfl hCmp (xs.length - 1) 0 (by omega) hGt1
      (fun t ht hle => by
        have ht0 : t = 0 := by omega
        subst ht0; exact hord.irrefl _)
    have hZero : first + BitVec.ofNat 64 (16 * 0) = first := by simp
    rw [hZero] at h10
    exact h10
  have hB18 : reader.lexLt piv lastElem = false →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 18
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 lastElem.1, .int .w64 lastElem.2] := by
    intro _
    have hLeft1 : ∀ t (ht : t < xs.length), t < 1 → reader.lexLt piv (xs[t]'ht) = false := by
      intro t ht hlt
      have ht0 : t = 0 := by omega
      subst ht0; exact hord.irrefl _
    prog_enter; prog_steps_block
    have hFirst16 : first + 16#64 = first + BitVec.ofNat 64 (16 * 1) := by simp
    rw [hFirst16, bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) hLen]
    by_cases hLen1 : xs.length ≤ 1
    · simp only [hLen1, decide_true, ↓reduceIte]
      exact wpPartLeft_B31_join hVa hValid hPivValid hTmpLen (Nat.le_refl 1) hLen rfl
        hLeft1 (fun h => by omega)
    · simp only [hLen1, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have h20 := wpPartLeft_B20_scan (P := P) (ext := ext) (onExit := onExit) (ab := ab)
        hVa hValid hPivValid hTmpLen hLen rfl (xs.length - 1) 1 rfl (Nat.le_refl 1) (by omega) hLeft1
      have hZero : first + BitVec.ofNat 64 (16 * (1 - 1)) = first := by simp
      rw [hZero] at h20
      exact h20
  have hB7 : ∀ (flag : Bool), reader.lexLt piv lastElem = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk P ext onExit ab (partLeftRetPost reader xs first ab) 7
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 lastElem.1, .int .w64 lastElem.2,
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact hB18 hEq
    | true =>
      have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hB8 hEq
  -- Inner byte comparison loop at B3
  let Inv3 : Nat → List Val → SepProp := fun remA args =>
    ∃ₛ (k : Nat),
      ⌜k < piv.2.toNat ∧ k < lastElem.2.toNat ∧ remA = piv.2.toNat - 1 - k ∧
        reader.lexLt piv lastElem =
          bytesLt ((reader.bytesOf piv).drop k) ((reader.bytesOf lastElem).drop k) ∧
        args = [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
          .int .w64 piv.2, .int .w64 piv.1,
          .int .w64 lastElem.1, .int .w64 lastElem.2,
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
          .int .w64 (BitVec.ofNat 64 (lastElem.2.toNat - 1 - k)),
          .int .w64 (piv.1 + BitVec.ofNat 64 k),
          .int .w64 (lastElem.1 + BitVec.ofNat 64 k) ]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
  have hLoop3 := wpBlockTerm_loop_gen (A := partLeftArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartLeftPod16Lex_l2)
    (ab := ab) (post := partLeftRetPost reader xs first ab)
    (tailPost := partLeftRetPost reader xs first ab) (onExit := fun o _ => onExit o)
    3 Inv3 (fun remA args ih3 => by
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkB, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hkA' : k < (reader.bytesOf piv).length := by omega
    have hkB' : k < (reader.bytesOf lastElem).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := piv) (i := k)
      rfl hPivValid hkA ?_ ?_
    · rfl
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := partLeftArch P ext onExit) (s := lastElem) (i := k)
      rfl hLastValid hkB ?_ ?_
    · rfl
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf piv)[k]'hkA' < (reader.bytesOf lastElem)[k]'hkB'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt piv lastElem = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkB' hlt
      exact Entails.trans (by sep_perm) (hB8 hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf lastElem)[k]'hkB' < (reader.bytesOf piv)[k]'hkA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt piv lastElem = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkB' hlt hgt
        exact Entails.trans (by sep_perm) (hB18 hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt piv lastElem =
            bytesLt ((reader.bytesOf piv).drop (k + 1)) ((reader.bytesOf lastElem).drop (k + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkB' hlt hgt
        prog_enter; prog_steps_block
        have hEqA : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
            decide (piv.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
        have hEqB : (BitVec.ofNat 64 (lastElem.2.toNat - 1 - k) == 0#64) =
            decide (lastElem.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := lastElem.2.isLt; omega)
        rw [hEqA, hEqB]
        by_cases hAend : piv.2.toNat - 1 - k = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt piv lastElem = decide (k + 1 < lastElem.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
          by_cases hBend : lastElem.2.toNat - 1 - k = 0
          · have hF : reader.lexLt piv lastElem = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hBend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB7 false hF)
          · have hT : reader.lexLt piv lastElem = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB7 true hT)
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := lastElem.2.isLt; omega)]
          by_cases hBend : lastElem.2.toNat - 1 - k = 0
          · rw [decide_eq_false (by omega : ¬(lastElem.2.toNat - 1 - k ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
            have hF : reader.lexLt piv lastElem = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB7 false hF)
          · rw [decide_eq_true (by omega : lastElem.2.toNat - 1 - k ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hAend piv.2.isLt, bv64_sub1_ofNat_pred hBend lastElem.2.isLt]
            refine Entails.trans ?_ (ih3 (piv.2.toNat - 1 - (k + 1)) _ (by omega))
            dsimp only [Inv3]
            refine Entails.trans ?_ (sepExists_intro _ (k + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Step B0 -> B1 -> B2 -> B3
  have hSubLast := bv64_16_mul_add_neg16 first (i := xs.length) (by omega)
  refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := xs.length - 1)
    rfl (by omega) hBound64 ?_ ?_
  · simp [envGet, Val.as64, hSubLast]
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := xs.length - 1)
    rfl (by omega) hBound64 ?_ ?_
  · simp [envGet, Val.as64, hSubLast]
  refine wpOps_load_pod16_lo (A := partLeftArch P ext onExit) (i := 0)
    rfl (by omega) hBound64 ?_ ?_
  · simp [envGet, Val.as64]
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partLeftArch P ext onExit) (i := 0)
    rfl (by omega) hBound64 ?_ ?_
  · simp [envGet, Val.as64]
  prog_steps_block
  rw [bv64_eq_zero_iff piv.2, bv64_eq_zero_iff lastElem.2]
  by_cases ha0 : piv.2.toNat = 0
  · simp only [ha0, decide_true, ite_true]
    have hRes := bytesLt_of_zero_left reader hPivValid hLastValid ha0
    by_cases hb0 : lastElem.2.toNat = 0
    · simp only [hb0, decide_true, ite_true]
      exact hB7 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
    · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
      exact hB7 true (by rw [hRes]; exact decide_eq_true hb0)
  · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
    prog_enter; prog_steps_block
    rw [bv64_eq_zero_iff lastElem.2]
    by_cases hb0 : lastElem.2.toNat = 0
    · simp only [hb0, decide_true, ite_true]
      exact hB7 false (bytesLt_of_zero_right reader hLastValid hb0)
    · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
      have hStart := hLoop3 (piv.2.toNat - 1 - 0)
        [ .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
          .int .w64 piv.2, .int .w64 piv.1,
          .int .w64 lastElem.1, .int .w64 lastElem.2,
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - 0)),
          .int .w64 (BitVec.ofNat 64 (lastElem.2.toNat - 1 - 0)),
          .int .w64 (piv.1 + BitVec.ofNat 64 0),
          .int .w64 (lastElem.1 + BitVec.ofNat 64 0) ]
      simp only [BitVec.add_zero] at hStart
      refine Entails.trans ?_ hStart
      dsimp only [Inv3]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
      · simp [SliceBytesReader.lexLt]
      · simp

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val) (k : List (BitVec 64) → SepProp),
    matchGprList n args k ⊢
      ∃ₛ xs : List (BitVec 64), ⌜xs.length = n ∧ args = xs.map (Val.int .w64)⌝ ∗ k xs
  | 0, [], k => by
    refine Entails.trans ?_ (sepExists_intro _ [])
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)
  | 0, _ :: _, _ => pure_elim False.elim
  | _ + 1, [], _ => pure_elim False.elim
  | n + 1, .int .w64 a :: rest, k => by
    dsimp only [matchGprList]
    refine Entails.trans (matchGprList_elim n rest (fun xs => k (a :: xs))) ?_
    refine sepExists_elim fun xs => pure_sepConj_elim_left fun ⟨hlen, hrest⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (a :: xs))
    exact pure_sepConj_intro_left ⟨by simp [hlen], by simp [hrest]⟩ (Entails.refl _)
  | _ + 1, .int .w8 _ :: _, _ => pure_elim False.elim
  | _ + 1, .int .w16 _ :: _, _ => pure_elim False.elim
  | _ + 1, .int .w32 _ :: _, _ => pure_elim False.elim
  | _ + 1, .bool _ :: _, _ => pure_elim False.elim
  | _ + 1, .v128 _ :: _, _ => pure_elim False.elim

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__partition_with_equals_on_left<..., Slice16*, __less<void, void>&>`
    on an abstract `SliceBytesReader`. -/
theorem libcxx_std_part_left_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdPartLeftPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (stdPartLeftPod16LexSpec reader xs) := by
  have hM : real.bytes = stdPartLeftPod16LexCanonAtom.bytes ∧
      real.relocs = [] ∧ Nat.max real.align 4 % 4 = 0 := by
    unfold isStdPartLeftPod16LexAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortIdMap1 canonStdPartLeftPod16LexId real.id) id
  have hCanonId : stdPartLeftPod16LexCanonAtom.id = canonStdPartLeftPod16LexId := rfl
  have hCanonRel : stdPartLeftPod16LexCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdPartLeftPod16LexCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdPartLeftPod16LexCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := sortIdMap1 canonStdPartLeftPod16LexId real.id) (symMap := id)
      (by rw [hCanonId]; simp [sortIdMap1])
      rfl hM.2.2 hM.1 (by rw [hCanonRel, hM.2.1]; rfl) rfl)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdPartLeftPod16LexCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs hCanonRel)
  refine fnSpecAt_of_midFn_ext
    (ccTable := stdPartLeftPod16Lex_ccTable)
    (sym := 0) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := 16)
    (abPred := FrameChunksAbLayout stdPartLeftPod16Lex_hints.frameSize stdPartLeftPod16Lex_hints.chunks)
    stdPartLeftPod16Lex_l2 [] 16 rfl ?_ ?_
  · intro envCtx _ _ _ _
    have hL := stdPartLeftPod16Lex_lowerSoundWith onExit pl' ctx envCtx hCodeCanon hVenCanon
    rw [hAddr] at hL
    exact hL
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, stdPartLeftPod16LexSpec, CallSpec.fn3, mkV4GprSpec]
    refine Entails.trans (sepConj_mono (Entails.refl ctx) (matchGprList_elim 3 args _)) ?_
    refine Entails.trans (Q := ∃ₛ gprs : List (BitVec 64),
      ⌜gprs.length = 3 ∧ args = gprs.map (Val.int .w64)⌝ ∗
      (⌜CallSpec.a64 (gprs.map AbiVal.gpr) 1 =
            CallSpec.a64 (gprs.map AbiVal.gpr) 0 + BitVec.ofNat 64 (16 * xs.length) ∧
          1 ≤ xs.length ∧ (∀ x ∈ xs, reader.valid x)⌝ ∗
        ptsTo (CallSpec.a64 (gprs.map AbiVal.gpr) 0) .full (pod16ListBytes xs) ∗ reader.mem)) ?_ ?_
    · refine Entails.trans (sepConj_elim_right ctx _) (Entails.refl _)
    refine sepExists_elim fun gprs => pure_sepConj_elim_left fun ⟨hgLen, hArgsEq⟩ => ?_
    rcases gprs with _ | ⟨first, _ | ⟨last, _ | ⟨compArg, _ | _⟩⟩⟩ <;>
      simp at hgLen
    subst hArgsEq
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList]
    refine pure_sepConj_elim_left fun ⟨hLast, hLen, hValid⟩ => ?_
    have hNe : xs ≠ [] := by intro h; subst h; simp at hLen
    refine Entails.trans (Q := ⌜first.toNat + 16 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)) ?_ ?_
    · refine Entails.trans (sepConj_mono (ptsTo_pod16List_va_bound_full first .full xs hNe) (Entails.refl _)) ?_
      sep_perm
    refine pure_sepConj_elim_left fun hVa => ?_
    subst hLast
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [16]
    refine Entails.trans (Q := ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗
      ptsToUninit (ab 0) 16) ?_ ?_
    · ipm enter as [hArr, hMem, hU, hEmp]
      ipm frame!
    change _ ⊢ wpPartLeftBlk _ _ onExit ab (partLeftRetPost reader xs first ab) 0 _
    exact wpPartLeft_entry hVa hLen hValid

/-- Placement-generic `AbiCallOk` for `std::__1::__partition_with_equals_on_left<..., Slice16*, __less<void, void>&>`
    on an abstract `SliceBytesReader`. -/
theorem libcxx_std_part_left_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdPartLeftPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdPartLeftPod16LexSpec reader xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_part_left_pod16_lex_fnSpecAt reader xs hMatch hCode)

end

end VerifiedLibraries.Libcxx.Sort
