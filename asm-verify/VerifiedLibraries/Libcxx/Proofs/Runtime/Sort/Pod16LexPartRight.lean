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
import VerifiedLibraries.Libcxx.Generated.StdPartRightPod16LexDecomp

/-!
# ProofLib V5 Verification of `std::__1::__partition_with_equals_on_right` (16-Byte Lexicographical Slice Family)

Proves functional correctness (`FnSpecAt` and `AbiCallOk`) of LLVM 22 `libc++`'s
`std::__1::__partition_with_equals_on_right<..., Slice16*, __less<void, void>&>`
(`153` insns, `0` relocs, `0` calls, `frameSize = 16`) on ProofLib V5 Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdPartRightPod16LexDecomp

/-! ## 1. Bitvector, Byte-Order, & Alloca Helpers -/

private theorem bv64_ptr_eq_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i) == base + BitVec.ofNat 64 (16 * j)) = decide (i = j) := by
  have hi' := bv64_ptr_toNat_16 hva hi
  have hj' := bv64_ptr_toNat_16 hva hj
  by_cases h : i = j
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [hi', hj'] at hnat
    omega

private theorem bv64_ptr_ne_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i) != base + BitVec.ofNat 64 (16 * j)) = decide (i ≠ j) := by
  simp only [bne, bv64_ptr_eq_iff_16 hva hi hj]
  by_cases h : i = j <;> simp [h]

private theorem bv64_ptr_ult_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).ult (base + BitVec.ofNat 64 (16 * j)) = decide (i < j) := by
  simp only [BitVec.ult, bv64_ptr_toNat_16 hva hi, bv64_ptr_toNat_16 hva hj]
  by_cases h : i < j <;> simp [h] <;> omega

private theorem bv64_ptr_ule_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).ule (base + BitVec.ofNat 64 (16 * j)) = decide (i ≤ j) := by
  simp only [BitVec.ule, bv64_ptr_toNat_16 hva hi, bv64_ptr_toNat_16 hva hj]
  by_cases h : i ≤ j <;> simp [h] <;> omega

private theorem bv64_16_mul_add_24 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 24#64 = base + BitVec.ofNat 64 (16 * (i + 1)) + 8#64 := by
  have h : BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (16 * i) + 16#64 := by bv_omega
  rw [h]; bv_omega

private theorem bv64_16_mul_add_neg16 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 =
      base + BitVec.ofNat 64 (16 * (i - 1)) := by
  have h : 0xfffffffffffffff0#64 = -(16#64) := by decide
  rw [h, ← BitVec.sub_eq_add_neg]
  exact bv64_16_mul_sub_16 base hi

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

private theorem bv64_sub1_ofNat_pred {n i : Nat} (hi : ¬ n - 1 - i = 0) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (n - 1 - i) - 1#64 = BitVec.ofNat 64 (n - 1 - (i + 1)) := by
  have h1 := bv64_ofNat_sub (a := n - 1 - i) (b := 1) (by omega) (by omega)
  simpa [show n - 1 - i - 1 = n - 1 - (i + 1) by omega] using h1

private theorem bv64_sub1_init {x : BitVec 64} (hx : x.toNat ≠ 0) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1 - 0) := by
  have h := bv64_ofNat_sub (a := x.toNat) (b := 1) (by omega) x.isLt
  simpa [BitVec.ofNat_toNat] using h

private theorem bv64_bne_zero_ofNat {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a != 0#64) = decide (a ≠ 0) := by
  simp only [bne, bv64_ofNat_eq_zero ha]
  by_cases h : a = 0 <;> simp [h]

private def pivFlag (piv : Pod16) : BitVec 64 :=
  (if piv.2.ult 1#64 then (0#32 : BitVec 32) else 1#32).zeroExtend 64

private theorem pivFlag_eq_zero (piv : Pod16) (h : piv.2.toNat = 0) :
    pivFlag piv = (0#32 : BitVec 32).zeroExtend 64 := by
  unfold pivFlag
  have hu : piv.2.ult 1#64 = true := by simp [BitVec.ult, h]
  simp [hu]

private theorem pivFlag_eq_one (piv : Pod16) (h : piv.2.toNat ≠ 0) :
    pivFlag piv = (1#32 : BitVec 32).zeroExtend 64 := by
  unfold pivFlag
  have hu : piv.2.ult 1#64 = false := by simp [BitVec.ult]; omega
  simp [hu]

private theorem pivFlag_trunc_zext (piv : Pod16) :
    ((pivFlag piv).truncate 32).zeroExtend 64 = pivFlag piv := by
  unfold pivFlag
  cases piv.2.ult 1#64 <;> decide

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

/-! ## 2. `MidProg` Shorthand & Epilogue (`B54`–`B56`) -/

private abbrev partArch (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) :
    V4Arch SepProp :=
  progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev wpPartBlk (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (partArch P ext onExit) .erased ext { tlsBase := 0#64 }
    stdPartRightPod16Lex_l2 ab post post (fun o _ => onExit o) blkId args

private abbrev partRightRetPost (reader : SliceBytesReader) (xs : List Pod16)
    (first : BitVec 64) (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes «IPM».instIpmLogicAtomSep stdPartRightPod16Lex_l2.allocas ab ∗
    matchGprList 2 rets fun rs =>
      ∃ₛ (xs' : List Pod16) (k : Nat) (alreadyPart : Bool),
        ⌜k < xs'.length ∧
          CallSpec.a64 (rs.map AbiVal.gpr) 0 = first + BitVec.ofNat 64 (16 * k) ∧
          CallSpec.a64 (rs.map AbiVal.gpr) 1 = (if alreadyPart then 1#64 else 0#64) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hk : k < xs'.length),
            xs'[k]'hk = xs[0]'h0 ∧ IsPartRightResult reader.lexLt xs' (xs[0]'h0) k)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- Epilogue `B54`–`B56`: places `piv = ys[0]` at `i - 1` (swapping with `ys[i - 1]` if `i ≥ 2`)
    and returns `(first + 16 * (i - 1), if ¬(i0Ptr < j0Ptr) then 1 else 0)`. -/
private theorem wpPartRight_B54_finish
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs ys : List Pod16}
    {first i0Ptr j0Ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48)
    (hPerm : ys.Perm xs) (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ ys.length)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPiv0 : ys[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < ys.length), 1 ≤ t → t < i → reader.lexLt (ys[t]'ht) piv = true)
    (hRight : ∀ t (ht : t < ys.length), i ≤ t → reader.lexLt (ys[t]'ht) piv = false) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab (partRightRetPost reader xs first ab) 54
        [.int .w64 first, .int .w64 j0Ptr, .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 i0Ptr, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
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
    refine wpOps_store_pod16_lo (A := partArch P ext onExit) (i := 0) (lo' := piv.1)
      rfl (by omega) hBound64 (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    prog_steps_block
    refine wpOps_store_pod16_hi (A := partArch P ext onExit) (i := 0) (hi' := piv.2)
      rfl (by simp; omega) (by simp; omega) (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    rw [list_set_pod16_pair ys (by omega) piv, ← hPiv0, List.set_getElem_self]
    prog_steps_block
    dsimp only [partRightRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ∗
      ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ (!i0Ptr.ult j0Ptr))
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    refine ⟨by omega, by simp [hSubM], ?_, hPerm, fun h0 hk => ?_⟩
    · cases i0Ptr.ult j0Ptr <;> decide
    · rw [hPivOrig h0]
      refine ⟨hPiv0, by omega, fun t ht hlt => by omega, fun t ht hge => ?_⟩
      by_cases ht0 : t = 0
      · subst ht0; rw [hPiv0]; exact hord.irrefl piv
      · exact hRight t ht (by omega)
  · have hNe : (first == first + BitVec.ofNat 64 (16 * i) - 16#64) = false := by
      rw [hSubM]
      have h0 := bv64_ptr_eq_iff_16 hVa (Nat.zero_le _) (show i - 1 ≤ ys.length by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0]; simp [show 0 ≠ i - 1 by omega]
    rw [ite_f hNe]
    prog_enter
    refine wpOps_load_pod16_v128 (A := partArch P ext onExit) (i := i - 1)
      rfl (by omega) hBound64 (by simp [envGet, Val.as64, hSubM]) ?_
    refine wpOps_store_pod16_v128 (A := partArch P ext onExit) (i := 0) (v := ys[i - 1]'(by omega))
      rfl (by omega) hBound64 (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    prog_steps_block
    refine wpOps_store_pod16_lo (A := partArch P ext onExit) (i := i - 1) (lo' := piv.1)
      rfl (by simp; omega) (by simp; omega) (by simp [envGet, Val.as64, hSub]) (by simp [envGet]) ?_
    prog_steps_block
    refine wpOps_store_pod16_hi (A := partArch P ext onExit) (i := i - 1) (hi' := piv.2)
      rfl (by simp; omega) (by simp; omega) (by simp [envGet, Val.as64, hSub]) (by simp [envGet]) ?_
    rw [list_set_pod16_pair (ys.set 0 (ys[i - 1]'(by omega))) (by simp; omega) piv]
    have hSwapEq : (ys.set 0 (ys[i - 1]'(by omega))).set (i - 1) piv = listSwap ys 0 (i - 1) := by
      rw [listSwap_eq_set_set ys (by omega) (by omega), hPiv0]
    rw [hSwapEq]
    prog_steps_block
    dsimp only [partRightRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes (listSwap ys 0 (i - 1))) ∗ reader.mem) ∗
      ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ (listSwap ys 0 (i - 1)))
    refine Entails.trans ?_ (sepExists_intro _ (i - 1))
    refine Entails.trans ?_ (sepExists_intro _ (!i0Ptr.ult j0Ptr))
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    have hSwapLen : (listSwap ys 0 (i - 1)).length = ys.length := listSwap_length ys 0 (i - 1)
    refine ⟨by rw [hSwapLen]; omega, by simp [hSubM], ?_,
      (listSwap_perm ys 0 (i - 1)).trans hPerm, fun h0 hk => ?_⟩
    · cases i0Ptr.ult j0Ptr <;> decide
    · rw [hPivOrig h0]
      refine ⟨?_, by rw [hSwapLen]; omega, ?_, ?_⟩
      · rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
      · intro t ht hlt
        by_cases ht0 : t = 0
        · subst ht0; rw [listSwap_getElem_left ys (by omega) (by omega)]
          exact hLeft (i - 1) (by omega) (by omega) (by omega)
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) ht0 (by omega)]
          exact hLeft t (by omega) (by omega) (by omega)
      · intro t ht hge
        by_cases htm : t = i - 1
        · subst htm; rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
          exact hord.irrefl piv
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) (by omega) htm]
          exact hRight t (by omega) (by omega)

/-! ## 3. Inner Hoare Swap Loop (`B32`–`B53`) -/

/-- Single step of inner forward scan (`B37`–`B44`, `B36`): advances `i` to `i + 1`,
    compares `ys[i + 1]` against `piv`, and jumps to `B37` (`<`) or `B46` (`≥`). -/
private theorem wpPartRight_B37_cmp
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first i0Ptr j0Ptr : BitVec 64}
    {ys : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {i j : Nat}
    (hBound : 16 * ys.length ≤ 2 ^ 64)
    (hi1N : i + 1 < ys.length)
    (hValA : reader.valid (ys[i + 1]'hi1N)) (hValPiv : reader.valid piv)
    (hLt : reader.lexLt (ys[i + 1]'hi1N) piv = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 37
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))])
    (hGe : reader.lexLt (ys[i + 1]'hi1N) piv = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 46
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))]) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab post 37
        [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
         .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
         .int .w64 (first + BitVec.ofNat 64 (16 * i)),
         .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  let a := ys[i + 1]'hi1N
  have hB36 : ∀ (flag : Bool), reader.lexLt a piv = flag →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 36
          [.int .w64 first, .int .w64 j0Ptr,
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, hc]
      exact hGe hEq
    | true =>
      have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hLt hEq
  let Inv40 : Nat → List Val → SepProp := fun remA args =>
    ∃ₛ (k : Nat),
      ⌜k < a.2.toNat ∧ k < piv.2.toNat ∧ remA = a.2.toNat - 1 - k ∧
        reader.lexLt a piv = bytesLt ((reader.bytesOf a).drop k) ((reader.bytesOf piv).drop k) ∧
        args = [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
          .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
          .int .w64 (first + BitVec.ofNat 64 (16 * (i + 1))),
          .int .w64 (piv.1 + BitVec.ofNat 64 k),
          .int .w64 (first + BitVec.ofNat 64 (16 * j)),
          .int .w64 (a.1 + BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (a.2.toNat - 1 - k)),
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k))]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0) .full tmpBs)
  have hLoop40 := wpBlockTerm_loop_gen (A := partArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartRightPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    40 Inv40 (fun remA args ih => by
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkA, hkP, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenA : (reader.bytesOf a).length = a.2.toNat := reader.len_eq a hValA
    have hLenP : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hValPiv
    have hkA' : k < (reader.bytesOf a).length := by omega
    have hkP' : k < (reader.bytesOf piv).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := a) (i := k) rfl hValA hkA
      (by rfl) ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := piv) (i := k) rfl hValPiv hkP
      (by rfl) ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a)[k]'hkA' < (reader.bytesOf piv)[k]'hkP'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a piv = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hkA' hkP' hlt
      exact Entails.trans (by sep_perm) (hLt hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf piv)[k]'hkP' < (reader.bytesOf a)[k]'hkA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a piv = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hkA' hkP' hlt hgt
        exact Entails.trans (by sep_perm) (hGe hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a piv =
            bytesLt ((reader.bytesOf a).drop (k + 1)) ((reader.bytesOf piv).drop (k + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hkA' hkP' hlt hgt
        prog_enter; prog_steps_block
        have hEqA : (BitVec.ofNat 64 (a.2.toNat - 1 - k) == 0#64) =
            decide (a.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := a.2.isLt; omega)
        have hEqP : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
            decide (piv.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
        rw [hEqA, hEqP]
        by_cases hAend : a.2.toNat - 1 - k = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a piv = decide (k + 1 < piv.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenP]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · have hF : reader.lexLt a piv = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hPend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB36 false hF)
          · have hT : reader.lexLt a piv = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hPend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB36 true hT)
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := piv.2.isLt; omega)]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · rw [decide_eq_false (by omega : ¬(piv.2.toNat - 1 - k ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hPend, decide_true]
            prog_enter; prog_steps_block
            have hF : reader.lexLt a piv = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
            rw [ite_t hc]
            exact Entails.trans (by sep_perm) (hGe hF)
          · rw [decide_eq_true (by omega : piv.2.toNat - 1 - k ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hAend a.2.isLt, bv64_sub1_ofNat_pred hPend piv.2.isLt]
            refine Entails.trans ?_ (ih (a.2.toNat - 1 - (k + 1)) _ (by omega))
            dsimp only [Inv40]
            refine Entails.trans ?_ (sepExists_intro _ (k + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B37 → B38 → B39 → B40
  prog_enter
  prog_pure_n 2
  refine wpOps_load_pod16_lo (A := partArch P ext onExit) (i := i + 1) rfl hi1N hBound
    (by simp [envGet, Val.as64, bv64_16_mul_add_16]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partArch P ext onExit) (i := i + 1) rfl hi1N hBound
    (by simp [envGet, Val.as64, bv64_16_mul_add_24]) ?_
  prog_steps_block
  rw [bv64_16_mul_add_16, pivFlag_trunc_zext, bv64_eq_zero_iff a.2]
  by_cases ha0 : a.2.toNat = 0
  · simp only [ha0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValA hValPiv ha0
    by_cases hp0 : piv.2.toNat = 0
    · have hPf := pivFlag_eq_zero piv hp0
      have h := hB36 false (by rw [hRes]; exact decide_eq_false (fun h => h hp0))
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · have hPf := pivFlag_eq_one piv hp0
      have h := hB36 true (by rw [hRes]; exact decide_eq_true hp0)
      simp only [hPf, ↓reduceIte] at h ⊢
      exact h
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [pivFlag_trunc_zext, bv64_eq_zero_iff piv.2]
    by_cases hp0 : piv.2.toNat = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      have hPf := pivFlag_eq_zero piv hp0
      have h := hB36 false (bytesLt_of_zero_right reader hValPiv hp0)
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init ha0, bv64_sub1_init hp0]
      refine Entails.trans ?_ (hLoop40 (a.2.toNat - 1 - 0) _)
      dsimp only [Inv40]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [a, bv64_sub1_init hp0]

/-- Inner unguarded forward scan (`B37` loop): increments `i` until `lexLt ys[i'] piv = false`. -/
private theorem wpPartRight_B37_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first i0Ptr j0Ptr : BitVec 64}
    {ys : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {j : Nat}
    (hBound : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, reader.valid x) (hValPiv : reader.valid piv)
    (hjN : j < ys.length) (hGeJ : reader.lexLt (ys[j]'hjN) piv = false)
    (rem : Nat) :
    ∀ (i : Nat),
      j - i = rem → 1 ≤ i → i < j →
      (∀ t (ht : t < ys.length), 1 ≤ t → t ≤ i → reader.lexLt (ys[t]'ht) piv = true) →
      (∀ i' (hi' : i' < ys.length),
        i < i' → i' ≤ j →
        (∀ t (ht : t < ys.length), 1 ≤ t → t < i' → reader.lexLt (ys[t]'ht) piv = true) →
        reader.lexLt (ys[i']'hi') piv = false →
        (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
          wpPartBlk P ext onExit ab post 46
            [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
             .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
             .int .w64 (first + BitVec.ofNat 64 (16 * i')),
             .int .w64 (first + BitVec.ofNat 64 (16 * j))]) →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 37
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  induction rem with
  | zero => intro i hrem _ hij; omega
  | succ rem' ih =>
    intro i hrem hi1 hij hLeft hCont
    have hi1N : i + 1 < ys.length := by omega
    refine wpPartRight_B37_cmp hBound hi1N (hValid _ (List.getElem_mem hi1N)) hValPiv ?_ ?_
    · intro hCmp
      have hij1 : i + 1 < j := by
        by_cases hEq : i + 1 = j
        · exfalso; subst hEq; rw [hCmp] at hGeJ; exact Bool.noConfusion hGeJ
        · omega
      have hLeft1 : ∀ t (ht : t < ys.length), 1 ≤ t → t ≤ i + 1 →
          reader.lexLt (ys[t]'ht) piv = true := by
        intro t ht h1 hti
        by_cases hteq : t = i + 1
        · subst hteq; exact hCmp
        · exact hLeft t ht h1 (by omega)
      exact ih (i + 1) (by omega) (by omega) hij1 hLeft1
        (fun i' hi' hlt hle hL hG => hCont i' hi' (by omega) hle hL hG)
    · intro hCmp
      exact hCont (i + 1) hi1N (by omega) (by omega)
        (fun t ht h1 hlt => hLeft t ht h1 (by omega)) hCmp

/-- Single step of inner backward scan (`B46`–`B53`, `B45`): decrements `j` to `j - 1`,
    compares `ys[j - 1]` against `piv`, and jumps to `B34` (`<`) or `B46` (`≥`). -/
private theorem wpPartRight_B46_cmp
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first i0Ptr j0Ptr : BitVec 64}
    {ys : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {i j' : Nat}
    (hBound : 16 * ys.length ≤ 2 ^ 64)
    (hj'N : j' < ys.length)
    (hValB : reader.valid (ys[j']'hj'N)) (hValPiv : reader.valid piv)
    (hLt : reader.lexLt (ys[j']'hj'N) piv = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 34
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j'))])
    (hGe : reader.lexLt (ys[j']'hj'N) piv = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 46
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j'))]) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab post 46
        [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
         .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
         .int .w64 (first + BitVec.ofNat 64 (16 * i)),
         .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1)))] := by
  let b := ys[j']'hj'N
  have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * j') := by
    simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
  have hB45 : ∀ (flag : Bool), reader.lexLt b piv = flag →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 45
          [.int .w64 first, .int .w64 j0Ptr,
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j'))] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | true =>
      simp only [↓reduceIte]
      exact hLt hEq
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hGe hEq
  let Inv49 : Nat → List Val → SepProp := fun remB args =>
    ∃ₛ (k : Nat),
      ⌜k < b.2.toNat ∧ k < piv.2.toNat ∧ remB = b.2.toNat - 1 - k ∧
        reader.lexLt b piv = bytesLt ((reader.bytesOf b).drop k) ((reader.bytesOf piv).drop k) ∧
        args = [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
          .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
          .int .w64 (first + BitVec.ofNat 64 (16 * i)),
          .int .w64 (piv.1 + BitVec.ofNat 64 k),
          .int .w64 (first + BitVec.ofNat 64 (16 * j')),
          .int .w64 (b.1 + BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k))]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (ab 0) .full tmpBs)
  have hLoop49 := wpBlockTerm_loop_gen (A := partArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartRightPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    49 Inv49 (fun remB args ih => by
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkB, hkP, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hLenP : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hValPiv
    have hkB' : k < (reader.bytesOf b).length := by omega
    have hkP' : k < (reader.bytesOf piv).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := b) (i := k) rfl hValB hkB
      (by rfl) ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := piv) (i := k) rfl hValPiv hkP
      (by rfl) ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkP'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt b piv = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hkB' hkP' hlt
      exact Entails.trans (by sep_perm) (hLt hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf piv)[k]'hkP' < (reader.bytesOf b)[k]'hkB'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt b piv = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hkB' hkP' hlt hgt
        exact Entails.trans (by sep_perm) (hGe hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt b piv =
            bytesLt ((reader.bytesOf b).drop (k + 1)) ((reader.bytesOf piv).drop (k + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hkB' hkP' hlt hgt
        prog_enter; prog_steps_block
        have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
            decide (b.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
        have hEqP : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
            decide (piv.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
        rw [hEqB, hEqP]
        by_cases hBend : b.2.toNat - 1 - k = 0
        · simp only [hBend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt b piv = decide (k + 1 < piv.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenP]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · have hF : reader.lexLt b piv = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hPend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB45 false hF)
          · have hT : reader.lexLt b piv = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hPend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB45 true hT)
        · simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := piv.2.isLt; omega)]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · rw [decide_eq_false (by omega : ¬(piv.2.toNat - 1 - k ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hPend, decide_true]
            prog_enter; prog_steps_block
            have hF : reader.lexLt b piv = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hGe hF)
          · rw [decide_eq_true (by omega : piv.2.toNat - 1 - k ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hBend b.2.isLt, bv64_sub1_ofNat_pred hPend piv.2.isLt]
            refine Entails.trans ?_ (ih (b.2.toNat - 1 - (k + 1)) _ (by omega))
            dsimp only [Inv49]
            refine Entails.trans ?_ (sepExists_intro _ (k + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B46 → B47 → B48 → B49
  prog_enter
  prog_pure_n 2
  refine wpOps_load_pod16_lo (A := partArch P ext onExit) (i := j') rfl hj'N hBound
    (by simp [envGet, Val.as64, hSubJ]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partArch P ext onExit) (i := j') rfl hj'N hBound
    (by simp [envGet, Val.as64, hSubJ]) ?_
  prog_steps_block
  rw [hSubJ, pivFlag_trunc_zext, bv64_eq_zero_iff b.2]
  by_cases hb0 : b.2.toNat = 0
  · simp only [hb0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValB hValPiv hb0
    by_cases hp0 : piv.2.toNat = 0
    · have hPf := pivFlag_eq_zero piv hp0
      have h := hB45 false (by rw [hRes]; exact decide_eq_false (fun h => h hp0))
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · have hPf := pivFlag_eq_one piv hp0
      have h := hB45 true (by rw [hRes]; exact decide_eq_true hp0)
      simp only [hPf, ↓reduceIte] at h ⊢
      exact h
  · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [pivFlag_trunc_zext, bv64_eq_zero_iff piv.2]
    by_cases hp0 : piv.2.toNat = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      have hPf := pivFlag_eq_zero piv hp0
      have h := hB45 false (bytesLt_of_zero_right reader hValPiv hp0)
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init hb0, bv64_sub1_init hp0]
      refine Entails.trans ?_ (hLoop49 (b.2.toNat - 1 - 0) _)
      dsimp only [Inv49]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [b, bv64_sub1_init hp0]

/-- Inner unguarded backward scan (`B46` loop): decrements `j` until `lexLt ys[j'] piv = true`. -/
private theorem wpPartRight_B46_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first i0Ptr j0Ptr : BitVec 64}
    {ys : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {i guard : Nat}
    (hBound : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, reader.valid x) (hValPiv : reader.valid piv)
    (hGuardN : guard < ys.length) (hGuard1 : 1 ≤ guard)
    (hGuardLt : reader.lexLt (ys[guard]'hGuardN) piv = true)
    (j : Nat) :
    guard < j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → reader.lexLt (ys[t]'ht) piv = false) →
    (∀ j' (hj' : j' < ys.length),
      guard ≤ j' → j' < j →
      (∀ t (ht : t < ys.length), j' < t → reader.lexLt (ys[t]'ht) piv = false) →
      reader.lexLt (ys[j']'hj') piv = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 34
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j'))]) →
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab post 46
        [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
         .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
         .int .w64 (first + BitVec.ofNat 64 (16 * i)),
         .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  induction j with
  | zero => intro hgj; omega
  | succ j' ih =>
    intro hgj hjN hRight hCont
    have hj'N : j' < ys.length := by omega
    refine wpPartRight_B46_cmp hBound hj'N (hValid _ (List.getElem_mem hj'N)) hValPiv ?_ ?_
    · intro hCmp
      exact hCont j' hj'N (by omega) (by omega)
        (fun t ht hlt => hRight t ht (by omega)) hCmp
    · intro hCmp
      have hgt : guard < j' := by
        by_cases hEq : j' = guard
        · exfalso; subst hEq; rw [hCmp] at hGuardLt; exact Bool.noConfusion hGuardLt
        · omega
      have hRight' : ∀ t (ht : t < ys.length), j' ≤ t → reader.lexLt (ys[t]'ht) piv = false := by
        intro t ht hge
        by_cases hteq : t = j'
        · subst hteq; exact hCmp
        · exact hRight t ht (by omega)
      exact ih hgt (by omega) hRight' (fun j'' hj'' hge hlt hR hL =>
        hCont j'' hj'' hge (by omega) hR hL)

/-- Main Hoare swap loop `B35` → `B37` → `B46` → `B34` → `B35`, exiting to `B54`. -/
private theorem wpPartRight_B35_loop
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first i0Ptr j0Ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    {piv : Pod16}
    (hVaOrig : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ xs, reader.valid x)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hValPiv : reader.valid piv)
    (gap : Nat) :
    ∀ (ys : List Pod16) (tmpBs : List (BitVec 8)) (i j : Nat),
      j - i ≤ gap →
      ys.Perm xs → tmpBs.length = 16 →
      (hi1 : 1 ≤ i) → (hij : i < j) → (hjN : j < ys.length) →
      ys[0]'(by omega) = piv →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i → reader.lexLt (ys[t]'ht) piv = true) →
      reader.lexLt (ys[i]'(by omega)) piv = false →
      (∀ t (ht : t < ys.length), j < t → reader.lexLt (ys[t]'ht) piv = false) →
      reader.lexLt (ys[j]'hjN) piv = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab (partRightRetPost reader xs first ab) 35
          [.int .w64 first, .int .w64 j0Ptr, .int .w64 (piv.2 - 1#64), .int .w64 piv.2,
           .int .w64 piv.1, .int .w64 i0Ptr, .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  induction gap with
  | zero => intro ys tmpBs i j hgap _ _ _ hij; omega
  | succ gap' ih =>
    intro ys tmpBs i j hgap hPerm hTmpLen hi1 hij hjN hPiv0 hLeft hGeI hRight hLtJ
    have hiN : i < ys.length := by omega
    have hLenEq : ys.length = xs.length := hPerm.length_eq
    have hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48 := by rw [hLenEq]; exact hVaOrig
    have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
    -- B35: swap ys[i] and ys[j] via [ab 0]
    prog_enter
    refine wpOps_load_pod16_v128 (A := partArch P ext onExit) (i := i) rfl hiN hBound64
      (by simp [envGet, Val.as64]) ?_
    prog_steps_block
    refine Entails.trans (Q := ptsTo first .full (pod16ListBytes ys) ∗
      (reader.mem ∗ ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN))))))
      (by sep_perm) ?_
    refine wpOps_load_pod16_v128 (A := partArch P ext onExit) (i := j) rfl hjN hBound64
      (by simp [envGet, Val.as64]) ?_
    refine wpOps_store_pod16_v128 (A := partArch P ext onExit) (i := i) (v := ys[j]'hjN)
      rfl hiN hBound64 (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    refine wpOps_store_pod16_v128 (A := partArch P ext onExit) (i := j) (v := ys[i]'hiN)
      rfl (by simp; omega) (by simp; omega) (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    rw [← listSwap_eq_set_set ys hiN hjN]
    have hEncLen : (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))).length = 16 := by
      simp [Val.encodeLE]
    prog_term; prog_term
    let ys1 := listSwap ys i j
    have hPerm1 : ys1.Perm xs := (listSwap_perm ys i j).trans hPerm
    have hLen1 : ys1.length = ys.length := listSwap_length ys i j
    have hValid1 : ∀ x ∈ ys1, reader.valid x := valid_of_perm hValidOrig hPerm1
    have hBound1 : 16 * ys1.length ≤ 2 ^ 64 := by rw [hLen1]; exact hBound64
    have hVa1 : first.toNat + 16 * ys1.length ≤ 2 ^ 48 := by rw [hLen1]; exact hVa
    have hPiv01 : ys1[0]'(by omega) = piv := by
      dsimp only [ys1]
      rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) (by omega)]
      exact hPiv0
    have hGeJ1 : reader.lexLt (ys1[j]'(by omega)) piv = false := by
      dsimp only [ys1]; rw [listSwap_getElem_right ys hiN hjN]; exact hGeI
    have hLtI1 : reader.lexLt (ys1[i]'(by omega)) piv = true := by
      dsimp only [ys1]; rw [listSwap_getElem_left ys hiN hjN]; exact hLtJ
    have hLeft1 : ∀ t (ht : t < ys1.length), 1 ≤ t → t ≤ i →
        reader.lexLt (ys1[t]'ht) piv = true := by
      intro t ht h1 hti
      dsimp only [ys1]
      by_cases hteq : t = i
      · subst hteq; rw [listSwap_getElem_left ys hiN hjN]; exact hLtJ
      · rw [listSwap_getElem_other ys hiN hjN (by omega) hteq (by omega)]
        exact hLeft t (by omega) h1 (by omega)
    have hRight1 : ∀ t (ht : t < ys1.length), j ≤ t →
        reader.lexLt (ys1[t]'ht) piv = false := by
      intro t ht hjt
      dsimp only [ys1]
      by_cases hteq : t = j
      · subst hteq; rw [listSwap_getElem_right ys hiN hjN]; exact hGeI
      · rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) hteq]
        exact hRight t (by omega) (by omega)
    refine wpPartRight_B37_scan hBound1 hValid1 hValPiv (by omega) hGeJ1 (j - i) i rfl hi1 hij hLeft1 ?_
    intro i' hi' hii' hi'j hLeft' hGeI'
    refine wpPartRight_B46_scan hBound1 hValid1 hValPiv (by omega) hi1 hLtI1 j hij (by omega) hRight1 ?_
    intro j' hj' _ hj'lt hRight' hLtJ'
    -- B34: check i' ≥ j'
    prog_enter; prog_steps_block
    by_cases hge : j' ≤ i'
    · rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa1 (by omega) (by omega)]; simp [hge])]
      have hj'LtI' : j' < i' := by
        by_cases heq : j' = i'
        · exfalso; subst heq; rw [hGeI'] at hLtJ'; exact Bool.noConfusion hLtJ'
        · omega
      exact wpPartRight_B54_finish hVa1 hPerm1 hEncLen (by omega) (by omega) hPivOrig hPiv01
        hLeft' (fun t ht hti => hRight' t ht (by omega))
    · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa1 (by omega) (by omega)]; simp [hge])]
      exact ih ys1 _ i' j' (by omega) hPerm1 hEncLen (by omega) (by omega) hj' hPiv01
        hLeft' hGeI' hRight' hLtJ'

/-- Join block `B32` (+ `B33`) after the initial forward and backward scans. -/
private theorem wpPartRight_B32_join
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i j : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hValPiv : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i < xs.length) (hjN : j < xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), 1 ≤ t → t < i → reader.lexLt (xs[t]'ht) piv = true)
    (hGeI : reader.lexLt (xs[i]'hiN) piv = false)
    (hRight : ∀ t (ht : t < xs.length), j < t → reader.lexLt (xs[t]'ht) piv = false)
    (hLtJIf : i < j → reader.lexLt (xs[j]'hjN) piv = true) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab (partRightRetPost reader xs first ab) 32
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv)] := by
  prog_enter; prog_steps_block
  by_cases hji : j ≤ i
  · rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hji])]
    have hRightAll : ∀ t (ht : t < xs.length), i ≤ t → reader.lexLt (xs[t]'ht) piv = false := by
      intro t ht hti
      by_cases hti' : t = i
      · subst hti'; exact hGeI
      · exact hRight t ht (by omega)
    exact wpPartRight_B54_finish hVa (List.Perm.refl xs) hTmpLen hi1 (by omega)
      (fun _ => hPiv0) hPiv0 hLeft hRightAll
  · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hji])]
    prog_enter; prog_steps_block
    exact wpPartRight_B35_loop hVa hValid (fun _ => hPiv0) hValPiv (j - i)
      xs tmpBs i j (Nat.le_refl _) (List.Perm.refl xs) hTmpLen hi1 (by omega) hjN
      hPiv0 hLeft hGeI hRight (hLtJIf (by omega))

/-! ## 4. Initial Backward & Forward Scans (`B1`–`B31`) -/

/-- Single step of unguarded initial backward scan (`B13`–`B20`, `B12`): decrements `j` to `j'`,
    compares `xs[j']` against `piv`, and jumps to `B32` (`<`) or `B13` (`≥`). -/
private theorem wpPartRight_B13_cmp
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64}
    {xs : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {i j' : Nat}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hj'N : j' < xs.length)
    (hValB : reader.valid (xs[j']'hj'N)) (hValPiv : reader.valid piv)
    (hLt : reader.lexLt (xs[j']'hj'N) piv = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 32
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv)])
    (hGe : reader.lexLt (xs[j']'hj'N) piv = false →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 13
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv)]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab post 13
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
         .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv)] := by
  let b := xs[j']'hj'N
  have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * j') := by
    simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
  have hB12 : ∀ (flag : Bool), reader.lexLt b piv = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 12
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv),
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | true => simp only [↓reduceIte]; exact hLt hEq
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hGe hEq
  let Inv16 : Nat → List Val → SepProp := fun remB args =>
    ∃ₛ (k : Nat),
      ⌜k < b.2.toNat ∧ k < piv.2.toNat ∧ remB = b.2.toNat - 1 - k ∧
        reader.lexLt b piv = bytesLt ((reader.bytesOf b).drop k) ((reader.bytesOf piv).drop k) ∧
        args = [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
          .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
          .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv),
          .int .w64 (b.1 + BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
          .int .w64 (piv.1 + BitVec.ofNat 64 k)]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
  have hLoop16 := wpBlockTerm_loop_gen (A := partArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartRightPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    16 Inv16 (fun remB args ih => by
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkB, hkP, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hLenP : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hValPiv
    have hkB' : k < (reader.bytesOf b).length := by omega
    have hkP' : k < (reader.bytesOf piv).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := b) (i := k) rfl hValB hkB
      (by rfl) ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := piv) (i := k) rfl hValPiv hkP
      (by rfl) ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkP'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt b piv = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hkB' hkP' hlt
      exact Entails.trans (by sep_perm) (hLt hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf piv)[k]'hkP' < (reader.bytesOf b)[k]'hkB'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt b piv = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hkB' hkP' hlt hgt
        exact Entails.trans (by sep_perm) (hGe hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt b piv =
            bytesLt ((reader.bytesOf b).drop (k + 1)) ((reader.bytesOf piv).drop (k + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hkB' hkP' hlt hgt
        prog_enter; prog_steps_block
        have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
            decide (b.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
        have hEqP : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
            decide (piv.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
        rw [hEqB, hEqP]
        by_cases hBend : b.2.toNat - 1 - k = 0
        · simp only [hBend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt b piv = decide (k + 1 < piv.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenP]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · have hF : reader.lexLt b piv = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hPend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB12 false hF)
          · have hT : reader.lexLt b piv = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hPend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB12 true hT)
        · simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := piv.2.isLt; omega)]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · rw [decide_eq_false (by omega : ¬(piv.2.toNat - 1 - k ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hPend, decide_true]
            prog_enter; prog_steps_block
            have hF : reader.lexLt b piv = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hGe hF)
          · rw [decide_eq_true (by omega : piv.2.toNat - 1 - k ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hBend b.2.isLt, bv64_sub1_ofNat_pred hPend piv.2.isLt]
            refine Entails.trans ?_ (ih (b.2.toNat - 1 - (k + 1)) _ (by omega))
            dsimp only [Inv16]
            refine Entails.trans ?_ (sepExists_intro _ (k + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B13 → B14 → B15 → B16
  prog_enter
  prog_pure_n 2
  refine wpOps_load_pod16_lo (A := partArch P ext onExit) (i := j') rfl hj'N hBound
    (by simp [envGet, Val.as64, hSubJ]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partArch P ext onExit) (i := j') rfl hj'N hBound
    (by simp [envGet, Val.as64, hSubJ]) ?_
  prog_steps_block
  rw [hSubJ, pivFlag_trunc_zext, bv64_eq_zero_iff b.2]
  by_cases hb0 : b.2.toNat = 0
  · simp only [hb0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValB hValPiv hb0
    by_cases hp0 : piv.2.toNat = 0
    · have hPf := pivFlag_eq_zero piv hp0
      have h := hB12 false (by rw [hRes]; exact decide_eq_false (fun h => h hp0))
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · have hPf := pivFlag_eq_one piv hp0
      have h := hB12 true (by rw [hRes]; exact decide_eq_true hp0)
      simp only [hPf, ↓reduceIte] at h ⊢
      exact h
  · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [pivFlag_trunc_zext, bv64_eq_zero_iff piv.2]
    by_cases hp0 : piv.2.toNat = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      have hPf := pivFlag_eq_zero piv hp0
      have h := hB12 false (bytesLt_of_zero_right reader hValPiv hp0)
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init hb0, bv64_sub1_init hp0]
      refine Entails.trans ?_ (hLoop16 (b.2.toNat - 1 - 0) _)
      dsimp only [Inv16]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [b, bv64_sub1_init hp0]

/-- Unguarded initial backward scan (`B13` loop, `2 ≤ i`): guaranteed to terminate because
    `lexLt xs[1] piv = true`. -/
private theorem wpPartRight_B13_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hValPiv : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi2 : 2 ≤ i) (hiN : i < xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), 1 ≤ t → t < i → reader.lexLt (xs[t]'ht) piv = true)
    (hGeI : reader.lexLt (xs[i]'hiN) piv = false)
    (j : Nat) :
    1 < j → j ≤ xs.length →
    (∀ t (ht : t < xs.length), j ≤ t → reader.lexLt (xs[t]'ht) piv = false) →
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab (partRightRetPost reader xs first ab) 13
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 (pivFlag piv)] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction j with
  | zero => intro h1; omega
  | succ j' ih =>
    intro hj1 hjN hRight
    have hj'N : j' < xs.length := by omega
    refine wpPartRight_B13_cmp hBound64 hj'N (hValid _ (List.getElem_mem hj'N)) hValPiv ?_ ?_
    · intro hCmp
      exact wpPartRight_B32_join hVa hValid hValPiv hTmpLen (by omega) hiN hj'N hPiv0
        hLeft hGeI (fun t ht hlt => hRight t ht (by omega)) (fun _ => hCmp)
    · intro hCmp
      have hj'Gt1 : 1 < j' := by
        by_cases h1eq : j' = 1
        · exfalso; subst h1eq
          have hL1 := hLeft 1 (by omega) (Nat.le_refl 1) (by omega)
          rw [hCmp] at hL1; exact Bool.noConfusion hL1
        · omega
      have hRight' : ∀ t (ht : t < xs.length), j' ≤ t → reader.lexLt (xs[t]'ht) piv = false := by
        intro t ht hge
        by_cases hteq : t = j'
        · subst hteq; exact hCmp
        · exact hRight t ht (by omega)
      exact ih hj'Gt1 (by omega) hRight'

/-- Single step of guarded initial backward scan (`B21`–`B30`, `i = 1`, `1 < j' + 1`):
    decrements `j' + 1` to `j'`, compares `xs[j']` against `piv`, and jumps to `B32` (found `<`
    or reached `j' = 1`) or `B21` (`≥` and `1 < j'`). -/
private theorem wpPartRight_B21_cmp
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64}
    {xs : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {j' : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hj'1 : 1 ≤ j') (hj'N : j' < xs.length)
    (hValB : reader.valid (xs[j']'hj'N)) (hValPiv : reader.valid piv)
    (hLt : reader.lexLt (xs[j']'hj'N) piv = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 32
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv)])
    (hGeDone : reader.lexLt (xs[j']'hj'N) piv = false → j' = 1 →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 32
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv)])
    (hGeCont : reader.lexLt (xs[j']'hj'N) piv = false → 1 < j' →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 21
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv)]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab post 21
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
         .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv)] := by
  have hBound : 16 * xs.length ≤ 2 ^ 64 := by omega
  let b := xs[j']'hj'N
  have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * j') := by
    simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
  have hB28 : ∀ (flag : Bool), reader.lexLt b piv = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 28
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv),
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    by_cases hjEq1 : j' ≤ 1
    · rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hjEq1])]
      cases flag with
      | true => exact hLt hEq
      | false => exact hGeDone hEq (by omega)
    · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hjEq1])]
      prog_enter; prog_steps_block
      cases flag with
      | false =>
        have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hc]
        exact hGeCont hEq (by omega)
      | true =>
        have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = false := by decide
        simp only [↓reduceIte, hc, Bool.false_eq_true]
        prog_enter; prog_term
        exact hLt hEq
  let Inv24 : Nat → List Val → SepProp := fun remB args =>
    ∃ₛ (k : Nat),
      ⌜k < b.2.toNat ∧ k < piv.2.toNat ∧ remB = b.2.toNat - 1 - k ∧
        reader.lexLt b piv = bytesLt ((reader.bytesOf b).drop k) ((reader.bytesOf piv).drop k) ∧
        args = [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j')),
          .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
          .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv),
          .int .w64 (b.1 + BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - k)),
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k)),
          .int .w64 (piv.1 + BitVec.ofNat 64 k)]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
  have hLoop24 := wpBlockTerm_loop_gen (A := partArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartRightPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    24 Inv24 (fun remB args ih => by
    refine sepExists_elim fun k => pure_sepConj_elim_left fun ⟨hkB, hkP, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValB
    have hLenP : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hValPiv
    have hkB' : k < (reader.bytesOf b).length := by omega
    have hkP' : k < (reader.bytesOf piv).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := b) (i := k) rfl hValB hkB
      (by rfl) ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := piv) (i := k) rfl hValPiv hkP
      (by rfl) ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf b)[k]'hkB' < (reader.bytesOf piv)[k]'hkP'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt b piv = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hkB' hkP' hlt
      exact Entails.trans (by sep_perm) (hLt hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf piv)[k]'hkP' < (reader.bytesOf b)[k]'hkB'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt b piv = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hkB' hkP' hlt hgt
        -- B31: check 1 < j'
        prog_enter; prog_steps_block
        by_cases h1lt : 1 < j'
        · rw [ite_t (by rw [bv64_ptr_ult_iff_16 hVa (by omega) (by omega)]; simp [h1lt])]
          exact Entails.trans (by sep_perm) (hGeCont hRes h1lt)
        · rw [ite_f (by rw [bv64_ptr_ult_iff_16 hVa (by omega) (by omega)]; simp [h1lt])]
          exact Entails.trans (by sep_perm) (hGeDone hRes (by omega))
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt b piv =
            bytesLt ((reader.bytesOf b).drop (k + 1)) ((reader.bytesOf piv).drop (k + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hkB' hkP' hlt hgt
        prog_enter; prog_steps_block
        have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - k) == 0#64) =
            decide (b.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
        have hEqP : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
            decide (piv.2.toNat - 1 - k = 0) :=
          bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
        rw [hEqB, hEqP]
        by_cases hBend : b.2.toNat - 1 - k = 0
        · simp only [hBend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt b piv = decide (k + 1 < piv.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenP]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · have hF : reader.lexLt b piv = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hPend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB28 false hF)
          · have hT : reader.lexLt b piv = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hPend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB28 true hT)
        · simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := piv.2.isLt; omega)]
          by_cases hPend : piv.2.toNat - 1 - k = 0
          · rw [decide_eq_false (by omega : ¬(piv.2.toNat - 1 - k ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hPend, decide_true]
            have hF : reader.lexLt b piv = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB28 false hF)
          · rw [decide_eq_true (by omega : piv.2.toNat - 1 - k ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hBend b.2.isLt, bv64_sub1_ofNat_pred hPend piv.2.isLt]
            refine Entails.trans ?_ (ih (b.2.toNat - 1 - (k + 1)) _ (by omega))
            dsimp only [Inv24]
            refine Entails.trans ?_ (sepExists_intro _ (k + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B21 → B22 → B23 → B24
  prog_enter
  prog_pure_n 2
  refine wpOps_load_pod16_lo (A := partArch P ext onExit) (i := j') rfl hj'N hBound
    (by simp [envGet, Val.as64, hSubJ]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partArch P ext onExit) (i := j') rfl hj'N hBound
    (by simp [envGet, Val.as64, hSubJ]) ?_
  prog_steps_block
  rw [hSubJ, pivFlag_trunc_zext, bv64_eq_zero_iff b.2]
  by_cases hb0 : b.2.toNat = 0
  · simp only [hb0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValB hValPiv hb0
    by_cases hp0 : piv.2.toNat = 0
    · have hPf := pivFlag_eq_zero piv hp0
      have h := hB28 false (by rw [hRes]; exact decide_eq_false (fun h => h hp0))
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · have hPf := pivFlag_eq_one piv hp0
      have h := hB28 true (by rw [hRes]; exact decide_eq_true hp0)
      simp only [hPf, ↓reduceIte] at h ⊢
      exact h
  · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [pivFlag_trunc_zext, bv64_eq_zero_iff piv.2]
    by_cases hp0 : piv.2.toNat = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      have hPf := pivFlag_eq_zero piv hp0
      have h := hB28 false (bytesLt_of_zero_right reader hValPiv hp0)
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init hb0, bv64_sub1_init hp0]
      refine Entails.trans ?_ (hLoop24 (b.2.toNat - 1 - 0) _)
      dsimp only [Inv24]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [b, bv64_sub1_init hp0]

/-- Guarded initial backward scan (`B21` loop for `i = 1`, `1 < j`). -/
private theorem wpPartRight_B21_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hValPiv : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 2 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (hGe1 : reader.lexLt (xs[1]'(by omega)) piv = false)
    (j : Nat) :
    1 < j → j ≤ xs.length →
    (∀ t (ht : t < xs.length), j ≤ t → reader.lexLt (xs[t]'ht) piv = false) →
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab (partRightRetPost reader xs first ab) 21
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * 1)), .int .w64 (pivFlag piv)] := by
  induction j with
  | zero => intro h1; omega
  | succ j' ih =>
    intro hj1 hjN hRight
    have hj'N : j' < xs.length := by omega
    refine wpPartRight_B21_cmp hVa (by omega) hj'N (hValid _ (List.getElem_mem hj'N)) hValPiv ?_ ?_ ?_
    · intro hCmp
      exact wpPartRight_B32_join hVa hValid hValPiv hTmpLen (Nat.le_refl 1) (by omega) hj'N
        hPiv0 (fun t ht h1 hlt => by omega) hGe1 (fun t ht hlt => hRight t ht (by omega))
        (fun _ => hCmp)
    · intro hCmp hjEq1
      exact wpPartRight_B32_join hVa hValid hValPiv hTmpLen (Nat.le_refl 1) (by omega) hj'N
        hPiv0 (fun t ht h1 hlt => by omega) hGe1 (fun t ht hlt => hRight t ht (by omega))
        (fun h => by omega)
    · intro hCmp h1lt
      have hRight' : ∀ t (ht : t < xs.length), j' ≤ t → reader.lexLt (xs[t]'ht) piv = false := by
        intro t ht hge
        by_cases hteq : t = j'
        · subst hteq; exact hCmp
        · exact hRight t ht (by omega)
      exact ih h1lt (by omega) hRight'

/-- Single step of initial unguarded forward scan (`B2`–`B9`, `B1`): advances `k` to `k + 1`,
    compares `xs[k + 1]` against `piv`, and jumps to `B2` (`<`) or `B10` (`≥`). -/
private theorem wpPartRight_B2_cmp
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64}
    {xs : List Pod16} {tmpBs : List (BitVec 8)} {piv : Pod16} {k : Nat}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hk1N : k + 1 < xs.length)
    (hValA : reader.valid (xs[k + 1]'hk1N)) (hValPiv : reader.valid piv)
    (hLt : reader.lexLt (xs[k + 1]'hk1N) piv = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 2
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * (k + 1))), .int .w64 (pivFlag piv)])
    (hGe : reader.lexLt (xs[k + 1]'hk1N) piv = false →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 10
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * (k + 1))), .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * k))]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
      wpPartBlk P ext onExit ab post 2
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
         .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * k)), .int .w64 (pivFlag piv)] := by
  let a := xs[k + 1]'hk1N
  have hB1 : ∀ (flag : Bool), reader.lexLt a piv = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab post 1
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * (k + 1))), .int .w64 (pivFlag piv),
           .int .w64 (first + BitVec.ofNat 64 (16 * k)),
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, hc]
      exact hGe hEq
    | true =>
      have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hLt hEq
  let Inv5 : Nat → List Val → SepProp := fun remA args =>
    ∃ₛ (idx : Nat),
      ⌜idx < a.2.toNat ∧ idx < piv.2.toNat ∧ remA = a.2.toNat - 1 - idx ∧
        reader.lexLt a piv = bytesLt ((reader.bytesOf a).drop idx) ((reader.bytesOf piv).drop idx) ∧
        args = [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
          .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
          .int .w64 (first + BitVec.ofNat 64 (16 * (k + 1))), .int .w64 (pivFlag piv),
          .int .w64 (first + BitVec.ofNat 64 (16 * k)),
          .int .w64 (a.1 + BitVec.ofNat 64 idx),
          .int .w64 (BitVec.ofNat 64 (a.2.toNat - 1 - idx)),
          .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - idx)),
          .int .w64 (piv.1 + BitVec.ofNat 64 idx)]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs) ∗ ptsTo (ab 0) .full tmpBs)
  have hLoop5 := wpBlockTerm_loop_gen (A := partArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdPartRightPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    5 Inv5 (fun remA args ih => by
    refine sepExists_elim fun idx => pure_sepConj_elim_left fun ⟨hiA, hiP, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenA : (reader.bytesOf a).length = a.2.toNat := reader.len_eq a hValA
    have hLenP : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hValPiv
    have hiA' : idx < (reader.bytesOf a).length := by omega
    have hiP' : idx < (reader.bytesOf piv).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := a) (i := idx) rfl hValA hiA
      (by rfl) ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := partArch P ext onExit) (s := piv) (i := idx) rfl hValPiv hiP
      (by rfl) ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a)[idx]'hiA' < (reader.bytesOf piv)[idx]'hiP'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a piv = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiA' hiP' hlt
      exact Entails.trans (by sep_perm) (hLt hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf piv)[idx]'hiP' < (reader.bytesOf a)[idx]'hiA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a piv = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiA' hiP' hlt hgt
        exact Entails.trans (by sep_perm) (hGe hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a piv =
            bytesLt ((reader.bytesOf a).drop (idx + 1)) ((reader.bytesOf piv).drop (idx + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiA' hiP' hlt hgt
        prog_enter; prog_steps_block
        have hEqA : (BitVec.ofNat 64 (a.2.toNat - 1 - idx) == 0#64) =
            decide (a.2.toNat - 1 - idx = 0) :=
          bv64_ofNat_eq_zero (by have := a.2.isLt; omega)
        have hEqP : (BitVec.ofNat 64 (piv.2.toNat - 1 - idx) == 0#64) =
            decide (piv.2.toNat - 1 - idx = 0) :=
          bv64_ofNat_eq_zero (by have := piv.2.isLt; omega)
        rw [hEqA, hEqP]
        by_cases hAend : a.2.toNat - 1 - idx = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a piv = decide (idx + 1 < piv.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenP]
          by_cases hPend : piv.2.toNat - 1 - idx = 0
          · have hF : reader.lexLt a piv = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hPend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB1 false hF)
          · have hT : reader.lexLt a piv = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hPend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB1 true hT)
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := piv.2.isLt; omega)]
          by_cases hPend : piv.2.toNat - 1 - idx = 0
          · rw [decide_eq_false (by omega : ¬(piv.2.toNat - 1 - idx ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hPend, decide_true]
            prog_enter; prog_steps_block
            have hF : reader.lexLt a piv = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
            rw [ite_t hc]
            exact Entails.trans (by sep_perm) (hGe hF)
          · rw [decide_eq_true (by omega : piv.2.toNat - 1 - idx ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hAend a.2.isLt, bv64_sub1_ofNat_pred hPend piv.2.isLt]
            refine Entails.trans ?_ (ih (a.2.toNat - 1 - (idx + 1)) _ (by omega))
            dsimp only [Inv5]
            refine Entails.trans ?_ (sepExists_intro _ (idx + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B2 → B3 → B4 → B5
  prog_enter
  prog_pure_n 6
  refine wpOps_load_pod16_lo (A := partArch P ext onExit) (i := k + 1) rfl hk1N hBound
    (by simp [envGet, Val.as64, bv64_16_mul_add_16]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := partArch P ext onExit) (i := k + 1) rfl hk1N hBound
    (by simp [envGet, Val.as64, bv64_16_mul_add_24]) ?_
  prog_steps_block
  rw [bv64_16_mul_add_16, pivFlag_trunc_zext, bv64_eq_zero_iff a.2]
  by_cases ha0 : a.2.toNat = 0
  · simp only [ha0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValA hValPiv ha0
    by_cases hp0 : piv.2.toNat = 0
    · have hPf := pivFlag_eq_zero piv hp0
      have h := hB1 false (by rw [hRes]; exact decide_eq_false (fun h => h hp0))
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · have hPf := pivFlag_eq_one piv hp0
      have h := hB1 true (by rw [hRes]; exact decide_eq_true hp0)
      simp only [hPf, ↓reduceIte] at h ⊢
      exact h
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [pivFlag_trunc_zext, bv64_eq_zero_iff piv.2]
    by_cases hp0 : piv.2.toNat = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      have hPf := pivFlag_eq_zero piv hp0
      have h := hB1 false (bytesLt_of_zero_right reader hValPiv hp0)
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init ha0, bv64_sub1_init hp0]
      refine Entails.trans ?_ (hLoop5 (a.2.toNat - 1 - 0) _)
      dsimp only [Inv5]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [a, bv64_sub1_init hp0]

/-- Initial unguarded forward scan (`B2` loop, guaranteed by right guard `xs[m] ≥ piv`). -/
private theorem wpPartRight_B2_scan
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {m : Nat}
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x) (hValPiv : reader.valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 2 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (hmN : m < xs.length) (hm1 : 1 ≤ m) (hGuard : reader.lexLt (xs[m]'hmN) piv = false)
    (rem : Nat) :
    ∀ (k : Nat),
      m - k = rem → k < m →
      (∀ t (ht : t < xs.length), 1 ≤ t → t ≤ k → reader.lexLt (xs[t]'ht) piv = true) →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ ptsTo (ab 0) .full tmpBs) ⊢
        wpPartBlk P ext onExit ab (partRightRetPost reader xs first ab) 2
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 (piv.2 - 1#64), .int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * k)), .int .w64 (pivFlag piv)] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction rem with
  | zero => intro k hrem hkm; omega
  | succ rem' ih =>
    intro k hrem hkm hLeft
    have hk1N : k + 1 < xs.length := by omega
    refine wpPartRight_B2_cmp hBound64 hk1N (hValid _ (List.getElem_mem hk1N)) hValPiv ?_ ?_
    · intro hCmp
      have hk1m : k + 1 < m := by
        by_cases hEq : k + 1 = m
        · exfalso; subst hEq; rw [hCmp] at hGuard; exact Bool.noConfusion hGuard
        · omega
      have hLeft1 : ∀ t (ht : t < xs.length), 1 ≤ t → t ≤ k + 1 →
          reader.lexLt (xs[t]'ht) piv = true := by
        intro t ht h1 htk
        by_cases hteq : t = k + 1
        · subst hteq; exact hCmp
        · exact hLeft t ht h1 (by omega)
      exact ih (k + 1) (by omega) hk1m hLeft1
    · intro hCmp
      -- B10: check first != first + 16 * k
      prog_enter; prog_steps_block
      by_cases hk0 : k = 0
      · subst hk0
        have hF : (first != first + BitVec.ofNat 64 (16 * 0)) = false := by simp
        rw [ite_f hF]
        -- B11 → B31: check 1 < xs.length (always true since 2 ≤ xs.length)
        prog_enter; prog_steps_block
        rw [ite_t (by rw [bv64_ptr_ult_iff_16 hVa (by omega) (Nat.le_refl _)]; simp [show 1 < xs.length by omega])]
        exact wpPartRight_B21_scan hVa hValid hValPiv hTmpLen hLen hPiv0 hCmp
          xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)
      · have hT : (first != first + BitVec.ofNat 64 (16 * k)) = true := by
          have h0 := bv64_ptr_ne_iff_16 hVa (Nat.zero_le _) (show k ≤ xs.length by omega)
          simp only [Nat.mul_zero, BitVec.add_zero] at h0
          rw [h0]; simp [show 0 ≠ k by omega]
        rw [ite_t hT]
        exact wpPartRight_B13_scan hVa hValid hValPiv hTmpLen (by omega) hk1N hPiv0
          (fun t ht h1 hlt => hLeft t ht h1 (by omega)) hCmp
          xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)

/-! ## 5. Entry (`B0`) & Public `FnSpecAt` / `AbiCallOk` Exports -/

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

/-- Placement-generic `FnSpecAt` for
    `std::__1::__partition_with_equals_on_right<..., Slice16*, __less<void, void>&>`
    on an abstract `SliceBytesReader`. -/
theorem libcxx_std_part_right_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdPartRightPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (stdPartRightPod16LexSpec reader xs) := by
  have hM : real.bytes = stdPartRightPod16LexCanonAtom.bytes ∧
      real.relocs = [] ∧ Nat.max real.align 4 % 4 = 0 := by
    unfold isStdPartRightPod16LexAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortIdMap1 canonStdPartRightPod16LexId real.id) id
  have hCanonId : stdPartRightPod16LexCanonAtom.id = canonStdPartRightPod16LexId := rfl
  have hCanonRel : stdPartRightPod16LexCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdPartRightPod16LexCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdPartRightPod16LexCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := sortIdMap1 canonStdPartRightPod16LexId real.id) (symMap := id)
      (by rw [hCanonId]; simp [sortIdMap1])
      rfl hM.2.2 hM.1 (by rw [hCanonRel, hM.2.1]; rfl) rfl)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdPartRightPod16LexCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs hCanonRel)
  refine fnSpecAt_of_midFn_ext
    (ccTable := stdPartRightPod16Lex_ccTable)
    (sym := 0) (ccId := 0) (nArgs := 3) (nRets := 2) (sn := 16)
    (abPred := FrameChunksAbLayout stdPartRightPod16Lex_hints.frameSize stdPartRightPod16Lex_hints.chunks)
    stdPartRightPod16Lex_l2 [] 16 rfl ?_ ?_
  · intro envCtx _ _ _ _
    have hL := stdPartRightPod16Lex_lowerSoundWith onExit pl' ctx envCtx hCodeCanon hVenCanon
    rw [hAddr] at hL
    exact hL
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, stdPartRightPod16LexSpec, CallSpec.fn3_pair, mkV4GprSpec]
    refine Entails.trans (sepConj_mono (Entails.refl ctx) (matchGprList_elim 3 args _)) ?_
    refine Entails.trans (Q := ∃ₛ gprs : List (BitVec 64),
      ⌜gprs.length = 3 ∧ args = gprs.map (Val.int .w64)⌝ ∗
      (⌜CallSpec.a64 (gprs.map AbiVal.gpr) 1 =
            CallSpec.a64 (gprs.map AbiVal.gpr) 0 + BitVec.ofNat 64 (16 * xs.length) ∧
          2 ≤ xs.length ∧ (∀ x ∈ xs, reader.valid x) ∧
          (∀ h0 : 0 < xs.length, ∃ m, ∃ hm : m < xs.length,
            1 ≤ m ∧ reader.lexLt (xs[m]'hm) (xs[0]'h0) = false)⌝ ∗
        ptsTo (CallSpec.a64 (gprs.map AbiVal.gpr) 0) .full (pod16ListBytes xs) ∗ reader.mem)) ?_ ?_
    · refine Entails.trans (sepConj_elim_right ctx _) (Entails.refl _)
    refine sepExists_elim fun gprs => pure_sepConj_elim_left fun ⟨hgLen, hArgsEq⟩ => ?_
    rcases gprs with _ | ⟨first, _ | ⟨last, _ | ⟨compArg, _ | _⟩⟩⟩ <;> simp at hgLen
    subst hArgsEq
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLast, hLen, hValid, hGuardEx⟩ => ?_
    obtain ⟨m, hmN, hm1, hGuard⟩ := hGuardEx (by omega)
    have hNe : xs ≠ [] := by intro h; subst h; simp at hLen
    refine Entails.trans (sepConj_mono (ptsTo_pod16List_va_bound_full first .full xs hNe) (Entails.refl _)) ?_
    refine Entails.trans (Q := ⌜first.toNat + 16 * xs.length ≤ 2 ^ 48⌝ ∗
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hVa => ?_
    have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
    have hValPiv : reader.valid (xs[0]'(by omega)) := hValid _ (List.getElem_mem (by omega))
    subst hLast
    dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [16]
    prog_enter
    prog_materialize (ab 0)
    intro tmpBs hTmpLen
    refine Entails.trans (Q := ptsTo first .full (pod16ListBytes xs) ∗
      (reader.mem ∗ ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
    refine wpOps_load_pod16_lo (i := 0) (hi := by omega) (hBound := hBound64)
      (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    prog_pure_n 2
    refine wpOps_load_pod16_hi (i := 0) (hi := by omega) (hBound := hBound64)
      (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    prog_steps_block
    let callees : List (Arm64ExtCallee onExit ctx stdPartRightPod16Lex_ccTable .sysv) := []
    have hB2 := wpPartRight_B2_scan
      (P := Arm64ExtCallee.progOf 0 0 stdPartRightPod16Lex_l2
        (FrameChunksAbLayout stdPartRightPod16Lex_hints.frameSize stdPartRightPod16Lex_hints.chunks))
      (ext := Arm64ExtCallee.envCtxOf 0 (pl.atomAddr real.id) callees)
      (onExit := onExit) (reader := reader) (xs := xs) (first := first) (ab := ab)
      (tmpBs := tmpBs) (piv := xs[0]'(by omega)) (m := m)
      hVa hValid hValPiv hTmpLen hLen rfl hmN hm1 hGuard m 0 rfl (by omega)
      (fun t ht h1 hle => by omega)
    have hZero : first + BitVec.ofNat 64 (16 * 0) = first := by simp
    rw [hZero] at hB2
    dsimp only [pivFlag] at hB2
    exact hB2

/-- Placement-generic `AbiCallOk` for
    `std::__1::__partition_with_equals_on_right<..., Slice16*, __less<void, void>&>`
    on an abstract `SliceBytesReader`. -/
theorem libcxx_std_part_right_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdPartRightPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdPartRightPod16LexSpec reader xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_part_right_pod16_lex_fnSpecAt reader xs hMatch hCode)

end

end VerifiedLibraries.Libcxx.Sort
