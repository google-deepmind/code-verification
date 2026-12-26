/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosortCommon
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V5

set_option autoImplicit false

/-!
# Pivot Selection & Sentinel Check (`B11`–`B22`) for 16-Byte POD Lexicographical `__introsort`

Verifies the pivot selection and left-sentinel check subgraph of `std::__1::__introsort`
for 16-byte POD slices with inlined lexicographical comparison (`stdIntrosortPod16LexCanonAtom`):
- `B11`–`B14`: selects pivot into `xs[0]` via median-of-3 (`n < 129`, `B14`, 1× `__sort3`) or
  Tukey ninther (`n ≥ 129`, `B12`–`B13`, 4× `__sort3` + swap `xs[0] ↔ xs[n/2]` through `LexTemp16`),
  establishing a witness `1 ≤ m < n` with `reader.lexLt xs'[m] xs'[0] = false` (precondition
  for `__partition_with_equals_on_right`).
- `B15`–`B22`: when `leftmost = false`, evaluates `reader.lexLt sentVal xs'[0]` via an inlined
  byte-comparison loop, branching to `B23` (`__partition_with_equals_on_right`) if `true` or
  `B27` (`__partition_with_equals_on_left`) if `false`.
-/

namespace VerifiedLibraries.Libcxx.Sort

open VerifiedLibraries.Libcxx.Sort.Pod16LexIntrosort
open AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

private theorem valid_of_perm_pv {reader : SliceBytesReader} {xs ys : List Pod16}
    (hValid : ∀ x ∈ xs, reader.valid x) (hPerm : ys.Perm xs) :
    ∀ x ∈ ys, reader.valid x :=
  fun x hx => hValid x (hPerm.subset hx)

private theorem pod16Array_join3_pv (base : BitVec 64) (dq : Dfrac)
    (xs : List Pod16) (p : Pod16) (ys : List Pod16)
    (hBound : 16 * (xs.length + 1 + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * xs.length)) dq (pod16Bytes p) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * (xs.length + 1))) dq (pod16ListBytes ys) =
    ptsTo base dq (pod16ListBytes (xs ++ p :: ys)) := by
  have h := pod16Array_split3 base dq (xs ++ p :: ys) xs.length (by simp) (by simp; omega)
  have hTake : (xs ++ p :: ys).take xs.length = xs := List.take_left
  have hElem : (xs ++ p :: ys)[xs.length]'(by simp) = p := by simp
  have hDrop : (xs ++ p :: ys).drop (xs.length + 1) = ys := by simp [List.drop_append]
  rw [hTake, hElem, hDrop] at h
  exact h.symm

private theorem list_set3_eq_split {α : Type _} (xs : List α) {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < xs.length) (va vb vc : α) :
    (xs.take b).set a va ++ vb :: (xs.drop (b + 1)).set (c - (b + 1)) vc =
      ((xs.set a va).set b vb).set c vc := by
  have hLenL : ((xs.take b).set a va ++ vb :: (xs.drop (b + 1)).set (c - (b + 1)) vc).length =
      xs.length := by
    simp; omega
  have hLenR : (((xs.set a va).set b vb).set c vc).length = xs.length := by simp
  refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
  have hk : k < xs.length := by omega
  by_cases hkb : k < b
  · rw [List.getElem_append_left (by simp; omega)]
    have hR : (((xs.set a va).set b vb).set c vc)[k]'hk2 = (xs.set a va)[k]'(by simp; omega) := by
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hR]
    by_cases hka : k = a
    · subst hka; simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hka), List.getElem_take]
  · by_cases hkbEq : k = b
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [hkbEq, List.length_set, List.length_take, Nat.min_eq_left (by omega : b ≤ xs.length),
        Nat.sub_self, List.getElem_cons_zero]
      rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    · rw [List.getElem_append_right (by simp; omega)]
      have hSub : k - ((xs.take b).set a va).length = (k - (b + 1)) + 1 := by simp; omega
      simp only [hSub, List.getElem_cons_succ]
      by_cases hkc : k = c
      · subst hkc
        rw [List.getElem_set_self, List.getElem_set_self]
      · have hne : c - (b + 1) ≠ k - (b + 1) := by omega
        rw [List.getElem_set_ne hne, List.getElem_drop,
            List.getElem_set_ne (Ne.symm hkc), List.getElem_set_ne (Ne.symm hkbEq),
            List.getElem_set_ne (by omega)]
        congr 1; omega

private theorem list_set_eq_take_cons_drop {α : Type _} (l : List α) {i : Nat} (hi : i < l.length)
    (x : α) : l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
  by_cases hki : k < i
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega), List.getElem_take]
  · by_cases hkeq : k = i
    · subst hkeq
      rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
      simp [Nat.min_eq_left (by omega : k ≤ l.length)]
    · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega)]
      have hSub : k - (l.take i).length = (k - (i + 1)) + 1 := by simp; omega
      simp only [hSub, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega

private theorem list_perm_set3 {α : Type _} (xs : List α) {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < xs.length) {va vb vc : α}
    (hPerm : [va, vb, vc].Perm [xs[a]'(by omega), xs[b]'(by omega), xs[c]'hc]) :
    (((xs.set a va).set b vb).set c vc).Perm xs := by
  have hOrig : xs = xs.take b ++ xs[b]'(by omega) :: xs.drop (b + 1) := by
    have := List.take_append_drop b xs
    rw [List.drop_eq_getElem_cons (by omega)] at this
    exact this.symm
  have hTake : (xs.take b).set a va =
      (xs.take b).take a ++ va :: (xs.take b).drop (a + 1) :=
    list_set_eq_take_cons_drop (xs.take b) (by simp; omega) va
  have hTakeOrig : xs.take b =
      (xs.take b).take a ++ xs[a]'(by omega) :: (xs.take b).drop (a + 1) := by
    have := List.take_append_drop a (xs.take b)
    rw [List.drop_eq_getElem_cons (by simp; omega)] at this
    simpa [List.getElem_take] using this.symm
  have hDrop : (xs.drop (b + 1)).set (c - (b + 1)) vc =
      (xs.drop (b + 1)).take (c - (b + 1)) ++ vc :: (xs.drop (b + 1)).drop (c - (b + 1) + 1) :=
    list_set_eq_take_cons_drop (xs.drop (b + 1)) (by simp; omega) vc
  have hDropOrig : xs.drop (b + 1) =
      (xs.drop (b + 1)).take (c - (b + 1)) ++ xs[c]'hc :: (xs.drop (b + 1)).drop (c - (b + 1) + 1) := by
    have hD := List.take_append_drop (c - (b + 1)) (xs.drop (b + 1))
    have hcDrop : c - (b + 1) < (xs.drop (b + 1)).length := by simp; omega
    rw [List.drop_eq_getElem_cons hcDrop] at hD
    have hIdx : (xs.drop (b + 1))[c - (b + 1)]'hcDrop = xs[c]'hc := by
      rw [List.getElem_drop]; congr 1; omega
    rw [hIdx] at hD
    exact hD.symm
  rw [← list_set3_eq_split xs hab hbc hc va vb vc]
  let L1 := (xs.take b).take a
  let L2 := (xs.take b).drop (a + 1)
  let R1 := (xs.drop (b + 1)).take (c - (b + 1))
  let R2 := (xs.drop (b + 1)).drop (c - (b + 1) + 1)
  have hL : (xs.take b).set a va = L1 ++ va :: L2 := hTake
  have hR : (xs.drop (b + 1)).set (c - (b + 1)) vc = R1 ++ vc :: R2 := hDrop
  have hLO : xs.take b = L1 ++ xs[a]'(by omega) :: L2 := hTakeOrig
  have hRO : xs.drop (b + 1) = R1 ++ xs[c]'hc :: R2 := hDropOrig
  have hPull : ∀ (x y z : α),
      ((L1 ++ x :: L2) ++ y :: (R1 ++ z :: R2)).Perm ([x, y, z] ++ (L1 ++ L2 ++ R1 ++ R2)) := by
    intro x y z
    have p1 : (L1 ++ x :: L2).Perm (x :: (L1 ++ L2)) := List.perm_middle
    have p2 : (R1 ++ z :: R2).Perm (z :: (R1 ++ R2)) := List.perm_middle
    have p3 : ((L1 ++ x :: L2) ++ y :: (R1 ++ z :: R2)).Perm
        ((x :: (L1 ++ L2)) ++ y :: (z :: (R1 ++ R2))) :=
      p1.append (List.Perm.cons y p2)
    have p4 : ((x :: (L1 ++ L2)) ++ y :: (z :: (R1 ++ R2))).Perm
        (x :: (y :: ((L1 ++ L2) ++ z :: (R1 ++ R2)))) := by
      simp only [List.cons_append]
      exact List.Perm.cons x List.perm_middle
    have p5 : ((L1 ++ L2) ++ z :: (R1 ++ R2)).Perm (z :: (L1 ++ L2 ++ R1 ++ R2)) := by
      have hM : ((L1 ++ L2) ++ z :: (R1 ++ R2)).Perm (z :: ((L1 ++ L2) ++ (R1 ++ R2))) :=
        List.perm_middle
      simpa [List.append_assoc] using hM
    exact p3.trans (p4.trans (List.Perm.cons x (List.Perm.cons y p5)))
  rw [hL, hR]
  have hOrig' : xs = (L1 ++ xs[a]'(by omega) :: L2) ++ xs[b]'(by omega) :: (R1 ++ xs[c]'hc :: R2) := by
    rw [← hLO, ← hRO]; exact hOrig
  calc
    ((L1 ++ va :: L2) ++ vb :: (R1 ++ vc :: R2)).Perm
        ([va, vb, vc] ++ (L1 ++ L2 ++ R1 ++ R2)) := hPull va vb vc
    _ |>.Perm ([xs[a]'(by omega), xs[b]'(by omega), xs[c]'hc] ++ (L1 ++ L2 ++ R1 ++ R2)) :=
        hPerm.append_right _
    _ |>.Perm ((L1 ++ xs[a]'(by omega) :: L2) ++ xs[b]'(by omega) :: (R1 ++ xs[c]'hc :: R2)) :=
        (hPull _ _ _).symm
    _ = xs := hOrig'.symm

/-- Extract three strictly ordered elements `a < b < c < xs.length` from `ptsTo first .full (pod16ListBytes xs)`
    with a magic wand to reassemble `((xs.set a va).set b vb).set c vc`. -/
private theorem pod16Array_focus_ordered3 (first : BitVec 64) (xs : List Pod16)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < xs.length)
    (hBound : 16 * xs.length ≤ 2 ^ 64) :
    ptsTo first .full (pod16ListBytes xs) ⊢
      ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes (xs[a]'(by omega))) ∗
      ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes (xs[b]'(by omega))) ∗
      ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes (xs[c]'hc)) ∗
      (∀ₛ va vb vc : Pod16,
        (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) ∗
         ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
         ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
        ptsTo first .full (pod16ListBytes (((xs.set a va).set b vb).set c vc))) := by
  rw [pod16Array_split3 first .full xs b (by omega) hBound]
  have haTake : a < (xs.take b).length := by simp; omega
  have hcDrop : c - (b + 1) < (xs.drop (b + 1)).length := by simp; omega
  have hFocA := pod16Array_focus_elem first .full (xs.take b) a haTake (by simp; omega)
  have hFocC := pod16Array_focus_elem (first + BitVec.ofNat 64 (16 * (b + 1))) .full
    (xs.drop (b + 1)) (c - (b + 1)) hcDrop (by simp; omega)
  have hElemA : (xs.take b)[a]'haTake = xs[a]'(by omega) := List.getElem_take
  have hElemC : (xs.drop (b + 1))[c - (b + 1)]'hcDrop = xs[c]'hc := by
    rw [List.getElem_drop]; congr 1; omega
  have hAddrC : first + BitVec.ofNat 64 (16 * (b + 1)) + BitVec.ofNat 64 (16 * (c - (b + 1))) =
      first + BitVec.ofNat 64 (16 * c) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (b + 1) + 16 * (c - (b + 1)) = 16 * c by omega]
  rw [hElemA] at hFocA
  rw [hElemC, hAddrC] at hFocC
  refine Entails.trans (sepConj_mono hFocA (sepConj_mono (Entails.refl _) hFocC)) ?_
  refine Entails.trans (by sep_perm :
    ((ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes (xs[a]'(by omega))) ∗
      (∀ₛ va : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) -∗
        ptsTo first .full (pod16ListBytes ((xs.take b).set a va)))) ∗
     ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes (xs[b]'(by omega))) ∗
     ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes (xs[c]'hc)) ∗
     (∀ₛ vc : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc) -∗
       ptsTo (first + BitVec.ofNat 64 (16 * (b + 1))) .full
         (pod16ListBytes ((xs.drop (b + 1)).set (c - (b + 1)) vc)))) ⊢
    ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes (xs[a]'(by omega))) ∗
    ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes (xs[b]'(by omega))) ∗
    ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes (xs[c]'hc)) ∗
    ((∀ₛ va : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) -∗
        ptsTo first .full (pod16ListBytes ((xs.take b).set a va))) ∗
     (∀ₛ vc : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc) -∗
       ptsTo (first + BitVec.ofNat 64 (16 * (b + 1))) .full
         (pod16ListBytes ((xs.drop (b + 1)).set (c - (b + 1)) vc))))) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepForall_intro fun va => sepForall_intro fun vb => sepForall_intro fun vc => ?_
  refine sepImp_intro ?_
  let Wa := ∀ₛ va : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) -∗
    ptsTo first .full (pod16ListBytes ((xs.take b).set a va))
  let Wc := ∀ₛ vc : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc) -∗
    ptsTo (first + BitVec.ofNat 64 (16 * (b + 1))) .full
      (pod16ListBytes ((xs.drop (b + 1)).set (c - (b + 1)) vc))
  have hWa : Wa ⊢ ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) -∗
      ptsTo first .full (pod16ListBytes ((xs.take b).set a va)) :=
    sepForall_elim (Φ := fun va : Pod16 =>
      ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) -∗
        ptsTo first .full (pod16ListBytes ((xs.take b).set a va))) va
  have hWc : Wc ⊢ ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc) -∗
      ptsTo (first + BitVec.ofNat 64 (16 * (b + 1))) .full
        (pod16ListBytes ((xs.drop (b + 1)).set (c - (b + 1)) vc)) :=
    sepForall_elim (Φ := fun vc : Pod16 =>
      ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc) -∗
        ptsTo (first + BitVec.ofNat 64 (16 * (b + 1))) .full
          (pod16ListBytes ((xs.drop (b + 1)).set (c - (b + 1)) vc))) vc
  refine Entails.trans (by sep_perm :
    ((Wa ∗ Wc) ∗
      (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) ∗
       ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
       ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc))) ⊢
    (Wa ∗ ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va)) ∗
    ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
    (Wc ∗ ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc))) ?_
  have hA' : (Wa ∗ ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va)) ⊢
      ptsTo first .full (pod16ListBytes ((xs.take b).set a va)) :=
    sepImp_elim hWa
  have hC' : (Wc ∗ ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) ⊢
      ptsTo (first + BitVec.ofNat 64 (16 * (b + 1))) .full
        (pod16ListBytes ((xs.drop (b + 1)).set (c - (b + 1)) vc)) :=
    sepImp_elim hWc
  refine Entails.trans (sepConj_mono hA' (sepConj_mono (Entails.refl _) hC')) ?_
  have hLenTake : ((xs.take b).set a va).length = b := by simp; omega
  have hJoin := pod16Array_join3_pv first .full ((xs.take b).set a va) vb
    ((xs.drop (b + 1)).set (c - (b + 1)) vc) (by simp; omega)
  rw [hLenTake, list_set3_eq_split xs hab hbc hc va vb vc] at hJoin
  rw [hJoin]
  exact Entails.refl _

/-- Step a direct `Op.call 0 1` (`__sort3`) on three strictly ordered indices `a < b < c`,
    in order `(a, b, c)`. -/
private theorem wpLexIntroOps_call_sort3_abc
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {reader : SliceBytesReader} {maxRecDepth : Nat}
    {first comp : BitVec 64} {xs : List Pod16}
    {a b c : Nat} {F : SepProp}
    (hDeep : IntrosortLexDeepExt ext maxRecDepth reader)
    (hab : a < b) (hbc : b < c) (hc : c < xs.length)
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hArgs : envGetList env argVars =
      [.int .w64 (first + BitVec.ofNat 64 (16 * a)),
       .int .w64 (first + BitVec.ofNat 64 (16 * b)),
       .int .w64 (first + BitVec.ofNat 64 (16 * c)),
       .int .w64 comp])
    (hCont : ∀ (ys : List Pod16) (b0 b1 b2 : Pod16),
      ys.Perm xs → ys.length = xs.length →
      SortedBy reader.lexLt [b0, b1, b2] →
      (∀ ha : a < ys.length, ys[a]'ha = b0) →
      (∀ hb : b < ys.length, ys[b]'hb = b1) →
      (∀ hc' : c < ys.length, ys[c]'hc' = b2) →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢
        wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 0 1 argVars :: rest) env k := by
  let xa := xs[a]'(by omega)
  let xb := xs[b]'(by omega)
  let xc := xs[c]'hc
  let W : SepProp := ∀ₛ va vb vc : Pod16,
    (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) ∗
     ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
     ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
    ptsTo first .full (pod16ListBytes (((xs.set a va).set b vb).set c vc))
  have hFoc := pod16Array_focus_ordered3 first xs hab hbc hc hBound
  refine Entails.trans (sepConj_mono_left (reader.mem ∗ F) hFoc) ?_
  refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
    (spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader xa xb xc))
    (F := W ∗ F)
    (hDeep.sort3 xa xb xc) ?_ ?_
  · rw [hArgs]
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSort3Pod16LexSpec,
      CallSpec.fn4_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    have hV : reader.valid xa ∧ reader.valid xb ∧ reader.valid xc :=
      ⟨hValid _ (List.getElem_mem _), hValid _ (List.getElem_mem _), hValid _ (List.getElem_mem _)⟩
    refine Entails.trans (by sep_perm :
      ((ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes xa) ∗
        ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes xb) ∗
        ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes xc) ∗ W) ∗ reader.mem ∗ F) ⊢
      (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes xa) ∗
       ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes xb) ∗
       ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes xc) ∗ reader.mem) ∗ (W ∗ F)) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hV (Entails.refl _))
  · intro rets
    rw [hArgs]
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSort3Pod16LexSpec,
      CallSpec.fn4_void, matchGprList]
    cases rets with
    | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
        dsimp only [matchGprList, List.reverse_nil, List.nil_append, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        refine sepExists_sepConj_elim_left fun b0 => ?_
        refine sepExists_sepConj_elim_left fun b1 => ?_
        refine sepExists_sepConj_elim_left fun b2 => ?_
        refine Entails.trans
          (Q := ⌜[b0, b1, b2].Perm [xa, xb, xc] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
            ((W ∗
              (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b0) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes b1) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes b2))) ∗
              reader.mem ∗ F)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
        have hW1 : W ⊢
            (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b0) ∗
             ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes b1) ∗
             ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes b2)) -∗
            ptsTo first .full (pod16ListBytes (((xs.set a b0).set b b1).set c b2)) :=
          Entails.trans (sepForall_elim (Φ := fun va : Pod16 =>
            ∀ₛ vb vc : Pod16,
              (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
              ptsTo first .full (pod16ListBytes (((xs.set a va).set b vb).set c vc))) b0)
            (Entails.trans (sepForall_elim (Φ := fun vb : Pod16 =>
              ∀ₛ vc : Pod16,
                (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b0) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
                ptsTo first .full (pod16ListBytes (((xs.set a b0).set b vb).set c vc))) b1)
              (sepForall_elim (Φ := fun vc : Pod16 =>
                (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b0) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes b1) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
                ptsTo first .full (pod16ListBytes (((xs.set a b0).set b b1).set c vc))) b2))
        have hW := sepImp_elim hW1
        refine Entails.trans (sepConj_mono_left (reader.mem ∗ F) hW) ?_
        exact hCont (((xs.set a b0).set b b1).set c b2) b0 b1 b2
          (list_perm_set3 xs hab hbc hc hP) (by simp) hS
          (fun _ => by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self])
          (fun _ => by rw [List.getElem_set_ne (by omega), List.getElem_set_self])
          (fun _ => by rw [List.getElem_set_self])

/-- Step a direct `Op.call 0 1` (`__sort3`) on three strictly ordered indices `a < b < c`,
    passed to `__sort3` in order `(b, a, c)` (used by median-of-3 `B14`). -/
private theorem wpLexIntroOps_call_sort3_bac
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {reader : SliceBytesReader} {maxRecDepth : Nat}
    {first comp : BitVec 64} {xs : List Pod16}
    {a b c : Nat} {F : SepProp}
    (hDeep : IntrosortLexDeepExt ext maxRecDepth reader)
    (hab : a < b) (hbc : b < c) (hc : c < xs.length)
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hArgs : envGetList env argVars =
      [.int .w64 (first + BitVec.ofNat 64 (16 * b)),
       .int .w64 (first + BitVec.ofNat 64 (16 * a)),
       .int .w64 (first + BitVec.ofNat 64 (16 * c)),
       .int .w64 comp])
    (hCont : ∀ (ys : List Pod16) (b0 b1 b2 : Pod16),
      ys.Perm xs → ys.length = xs.length →
      SortedBy reader.lexLt [b0, b1, b2] →
      (∀ ha : a < ys.length, ys[a]'ha = b1) →
      (∀ hb : b < ys.length, ys[b]'hb = b0) →
      (∀ hc' : c < ys.length, ys[c]'hc' = b2) →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢
        wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 0 1 argVars :: rest) env k := by
  let xa := xs[a]'(by omega)
  let xb := xs[b]'(by omega)
  let xc := xs[c]'hc
  let W : SepProp := ∀ₛ va vb vc : Pod16,
    (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) ∗
     ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
     ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
    ptsTo first .full (pod16ListBytes (((xs.set a va).set b vb).set c vc))
  have hFoc := pod16Array_focus_ordered3 first xs hab hbc hc hBound
  refine Entails.trans (sepConj_mono_left (reader.mem ∗ F) hFoc) ?_
  refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
    (spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader xb xa xc))
    (F := W ∗ F)
    (hDeep.sort3 xb xa xc) ?_ ?_
  · rw [hArgs]
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSort3Pod16LexSpec,
      CallSpec.fn4_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    have hV : reader.valid xb ∧ reader.valid xa ∧ reader.valid xc :=
      ⟨hValid _ (List.getElem_mem _), hValid _ (List.getElem_mem _), hValid _ (List.getElem_mem _)⟩
    refine Entails.trans (by sep_perm :
      ((ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes xa) ∗
        ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes xb) ∗
        ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes xc) ∗ W) ∗ reader.mem ∗ F) ⊢
      (ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes xb) ∗
       ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes xa) ∗
       ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes xc) ∗ reader.mem) ∗ (W ∗ F)) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hV (Entails.refl _))
  · intro rets
    rw [hArgs]
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSort3Pod16LexSpec,
      CallSpec.fn4_void, matchGprList]
    cases rets with
    | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
        dsimp only [matchGprList, List.reverse_nil, List.nil_append, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        refine sepExists_sepConj_elim_left fun b0 => ?_
        refine sepExists_sepConj_elim_left fun b1 => ?_
        refine sepExists_sepConj_elim_left fun b2 => ?_
        refine Entails.trans
          (Q := ⌜[b0, b1, b2].Perm [xb, xa, xc] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
            ((W ∗
              (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b1) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes b0) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes b2))) ∗
              reader.mem ∗ F)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
        have hW1 : W ⊢
            (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b1) ∗
             ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes b0) ∗
             ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes b2)) -∗
            ptsTo first .full (pod16ListBytes (((xs.set a b1).set b b0).set c b2)) :=
          Entails.trans (sepForall_elim (Φ := fun va : Pod16 =>
            ∀ₛ vb vc : Pod16,
              (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes va) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
               ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
              ptsTo first .full (pod16ListBytes (((xs.set a va).set b vb).set c vc))) b1)
            (Entails.trans (sepForall_elim (Φ := fun vb : Pod16 =>
              ∀ₛ vc : Pod16,
                (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b1) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes vb) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
                ptsTo first .full (pod16ListBytes (((xs.set a b1).set b vb).set c vc))) b0)
              (sepForall_elim (Φ := fun vc : Pod16 =>
                (ptsTo (first + BitVec.ofNat 64 (16 * a)) .full (pod16Bytes b1) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * b)) .full (pod16Bytes b0) ∗
                 ptsTo (first + BitVec.ofNat 64 (16 * c)) .full (pod16Bytes vc)) -∗
                ptsTo first .full (pod16ListBytes (((xs.set a b1).set b b0).set c vc))) b2))
        have hW := sepImp_elim hW1
        refine Entails.trans (sepConj_mono_left (reader.mem ∗ F) hW) ?_
        have hP' : [b1, b0, b2].Perm [xa, xb, xc] :=
          (List.Perm.swap b0 b1 [b2]).trans (hP.trans (List.Perm.swap xa xb [xc]))
        exact hCont (((xs.set a b1).set b b0).set c b2) b0 b1 b2
          (list_perm_set3 xs hab hbc hc hP') (by simp) hS
          (fun _ => by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self])
          (fun _ => by rw [List.getElem_set_ne (by omega), List.getElem_set_self])
          (fun _ => by rw [List.getElem_set_self])

/-! ## 1. Sentinel Comparison (`B15`–`B22`) -/

private theorem wpLexIntro_B18_sentinelLoop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {sentVal piv : Pod16}
    {last first comp depth' lmVal lastM16 : BitVec 64} {R : SepProp}
    (hSentV : reader.valid sentVal) (hPivV : reader.valid piv)
    (hTrue : reader.lexLt sentVal piv = true →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 23
        [.int .w64 last, .int .w64 first, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal, .int .w64 lastM16])
    (hFalse : reader.lexLt sentVal piv = false →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 27
        [.int .w64 last, .int .w64 first, .int .w64 comp,
         .int .w64 depth', .int .w64 lastM16]) :
    ∀ (rem k : Nat),
      k < sentVal.2.toNat → k < piv.2.toNat →
      rem = min (sentVal.2.toNat - k) (piv.2.toNat - k) →
      reader.lexLt sentVal piv =
        bytesLt ((reader.bytesOf sentVal).drop k) ((reader.bytesOf piv).drop k) →
      (reader.mem ∗ R) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 18
          [.int .w64 last, .int .w64 first, .int .w64 comp, .int .w64 depth',
           .int .w64 lmVal, .int .w64 lastM16,
           .int .w64 (sentVal.1 + BitVec.ofNat 64 k),
           .int .w64 (piv.1 + BitVec.ofNat 64 k),
           .int .w64 (BitVec.ofNat 64 (sentVal.2.toNat - 1 - k)),
           .int .w64 (BitVec.ofNat 64 (piv.2.toNat - 1 - k))] := by
  have hB22 : ∀ (flag : BitVec 64),
      ((flag &&& 1#64) == 0#64) = !reader.lexLt sentVal piv →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 22
        [.int .w64 last, .int .w64 first, .int .w64 comp, .int .w64 depth',
         .int .w64 lmVal, .int .w64 lastM16, .int .w64 flag] := by
    intro flag hF
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [hF]
    cases hR : reader.lexLt sentVal piv with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact hFalse hR
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hTrue hR
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro k hkS hkP hRem hEq
      have hLenS : (reader.bytesOf sentVal).length = sentVal.2.toNat := reader.len_eq sentVal hSentV
      have hLenP : (reader.bytesOf piv).length = piv.2.toNat := reader.len_eq piv hPivV
      have hkS' : k < (reader.bytesOf sentVal).length := by omega
      have hkP' : k < (reader.bytesOf piv).length := by omega
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_reader_byte hSentV hkS (by simp [envGet]) ?_
      prog_pure_n 3
      refine wpLexIntroOps_load_reader_byte hPivV hkP (by simp [envGet]) ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv8_zext32_ult]
      by_cases hB : (reader.bytesOf sentVal)[k]'hkS' < (reader.bytesOf piv)[k]'hkP'
      · simp only [hB, decide_true, ↓reduceIte]
        exact hTrue (by rw [hEq]; exact bytesLt_drop_true_of_lt hkS' hkP' hB)
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B19: test bP < bS
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hGt : (reader.bytesOf piv)[k]'hkP' < (reader.bytesOf sentVal)[k]'hkS'
        · simp only [hGt, decide_true, ↓reduceIte]
          exact hFalse (by rw [hEq]; exact bytesLt_drop_false_of_gt hkS' hkP' hB hGt)
        · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStepEq : reader.lexLt sentVal piv =
              bytesLt ((reader.bytesOf sentVal).drop (k + 1)) ((reader.bytesOf piv).drop (k + 1)) := by
            rw [hEq]; exact bytesLt_drop_step_eq hkS' hkP' hB hGt
          -- B20: check remS == 0
          prog_enter; prog_pure_n 8; prog_term; prog_term
          have hRemSEq : (BitVec.ofNat 64 (sentVal.2.toNat - 1 - k) == 0#64) =
              decide (sentVal.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          have hRemPEq : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) == 0#64) =
              decide (piv.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          simp only [hRemSEq, hRemPEq]
          by_cases hEndS : sentVal.2.toNat - 1 - k = 0
          · simp only [hEndS, decide_true, ↓reduceIte]
            have hDropS : (reader.bytesOf sentVal).drop (k + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hDropS] at hStepEq
            refine hB22 _ ?_
            by_cases hEndP : piv.2.toNat - 1 - k = 0
            · have hDropP : (reader.bytesOf piv).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropP] at hStepEq; simp [hEndP, hStepEq, bytesLt]
            · have hPos : 0 < ((reader.bytesOf piv).drop (k + 1)).length := by simp; omega
              cases hD : (reader.bytesOf piv).drop (k + 1) with
              | nil => simp [hD] at hPos
              | cons _ _ => rw [hD] at hStepEq; simp [hEndP, hStepEq, bytesLt]
          · simp only [hEndS, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B21: check remP != 0
            prog_enter; prog_pure_n 8; prog_term; prog_term
            have hRemPNe : (BitVec.ofNat 64 (piv.2.toNat - 1 - k) != 0#64) =
                decide (piv.2.toNat - 1 - k ≠ 0) := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]
              by_cases h : piv.2.toNat - 1 - k = 0 <;> simp [h]
            rw [hRemPNe]
            by_cases hEndP : piv.2.toNat - 1 - k = 0
            · simp only [hEndP, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hDropP : (reader.bytesOf piv).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropP] at hStepEq
              have hRes : reader.lexLt sentVal piv = false := by
                rw [hStepEq]; cases (reader.bytesOf sentVal).drop (k + 1) <;> rfl
              exact hB22 _ (by simp [hRes])
            · simp only [hEndP, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              have hPS : sentVal.1 + BitVec.ofNat 64 k + 1#64 =
                  sentVal.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              have hPP : piv.1 + BitVec.ofNat 64 k + 1#64 =
                  piv.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hPS, hPP, bv64_sub1_ofNat_pred hEndS (by omega),
                  bv64_sub1_ofNat_pred hEndP (by omega)]
              exact ih (min (sentVal.2.toNat - (k + 1)) (piv.2.toNat - (k + 1))) (by omega)
                (k + 1) (by omega) (by omega) rfl hStepEq

private theorem wpLexIntro_B15_sentinelCmp
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {dqSent : Dfrac} {sentVal : Pod16}
    {last first comp depth' lmVal lastM16 : BitVec 64} {F : SepProp}
    (hPos : 0 < xs.length)
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hSentV : reader.valid sentVal)
    (hPivV : reader.valid (xs[0]'hPos))
    (hTrue : reader.lexLt sentVal (xs[0]'hPos) = true →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 23
          [.int .w64 last, .int .w64 first, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal, .int .w64 lastM16])
    (hFalse : reader.lexLt sentVal (xs[0]'hPos) = false →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 27
          [.int .w64 last, .int .w64 first, .int .w64 comp,
           .int .w64 depth', .int .w64 lastM16]) :
    (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 15
        [.int .w64 last, .int .w64 first, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal, .int .w64 lastM16] := by
  let piv := xs[0]'hPos
  have hB22 : ∀ (flag : BitVec 64),
      ((flag &&& 1#64) == 0#64) = !reader.lexLt sentVal piv →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 22
          [.int .w64 last, .int .w64 first, .int .w64 comp, .int .w64 depth',
           .int .w64 lmVal, .int .w64 lastM16, .int .w64 flag] := by
    intro flag hF
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [hF]
    cases hR : reader.lexLt sentVal piv with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact hFalse hR
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hTrue hR
  have hIdx0Hi : first + 8#64 = first + BitVec.ofNat 64 (16 * 0) + 8#64 := by bv_omega
  have hSentHi : first + 0xfffffffffffffff8#64 = first - 16#64 + 8#64 := by bv_omega
  have hSentLo : first + 0xfffffffffffffff0#64 = first - 16#64 := by bv_omega
  prog_enter; prog_pure_n 2
  refine Entails.trans (by sep_perm :
    (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
    ptsTo first .full (pod16ListBytes xs) ∗
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F)) ?_
  refine wpLexIntroOps_load_pod16_hi (i := 0) hPos hBound (by simp [envGet, hIdx0Hi]) ?_
  prog_pure_n 2
  refine Entails.trans (by sep_perm :
    (ptsTo first .full (pod16ListBytes xs) ∗
      ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F) ⊢
    ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F)) ?_
  refine wpLexIntroOps_load_elem_hi (a := first - 16#64) (x := sentVal)
    (by simp [envGet, hSentHi]) ?_
  prog_pure_n 8; prog_term; prog_term
  simp only [bv64_eq_zero_iff]
  by_cases hs0 : sentVal.2.toNat = 0
  · simp only [hs0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hSentV hPivV hs0
    refine hB22 _ ?_
    by_cases hp0 : (xs[0]'hPos).2.toNat = 0 <;> simp [hp0, hRes, piv]
  · simp only [hs0, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- B16: test piv.2 == 0
    prog_enter; prog_pure_n 2; prog_term; prog_term
    simp only [bv64_eq_zero_iff]
    by_cases hp0 : (xs[0]'hPos).2.toNat = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      have hRes := bytesLt_of_zero_right reader (a := sentVal) hPivV hp0
      exact hB22 _ (by simp [hRes, piv])
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- B17: load sentVal.1 and piv.1, enter B18 loop
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_elem_lo (a := first - 16#64) (x := sentVal)
        (by simp [envGet, hSentLo]) ?_
      refine Entails.trans (by sep_perm :
        (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
          ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
        ptsTo first .full (pod16ListBytes xs) ∗
          (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F)) ?_
      refine wpLexIntroOps_load_pod16_lo (i := 0) hPos hBound (by simp [envGet]) ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv64_sub1_init hs0, bv64_sub1_init hp0]
      have hLoop := wpLexIntro_B18_sentinelLoop
        (R := ptsTo first .full (pod16ListBytes xs) ∗
          ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F)
        hSentV hPivV
        (fun h => Entails.trans (by sep_perm) (hTrue h))
        (fun h => Entails.trans (by sep_perm) (hFalse h))
        (min (sentVal.2.toNat - 0) (piv.2.toNat - 0)) 0 (by omega)
        (by change 0 < (xs[0]'hPos).2.toNat; omega) rfl
        (by simp [SliceBytesReader.lexLt])
      simpa only [BitVec.add_zero, Nat.sub_zero, piv] using
        Entails.trans (by sep_perm) hLoop

/-! ## 2. Tukey Ninther (`B12`–`B13`) & Pivot Selection Dispatcher (`B11`–`B14`) -/

private theorem bv64_add_sub_cancel_pv (a b : BitVec 64) : a + b - b = a := by bv_omega

private theorem wpLexIntro_B12_ninther
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {maxRecDepth : Nat} {xs : List Pod16}
    {last first comp depthVal lmVal lastM16 : BitVec 64}
    {depth : Nat} {leftmost : Bool} {F : SepProp}
    (hDeep : IntrosortLexDeepExt ext maxRecDepth reader)
    (hGe129 : 129 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hDepthSub : depthVal - 1#64 = BitVec.ofNat 64 (depth - 1))
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hAfter : ∀ ys : List Pod16,
      ys.Perm xs →
      (∀ h0 : 0 < ys.length, ∃ m, ∃ hm : m < ys.length,
        1 ≤ m ∧ reader.lexLt (ys[m]'hm) (ys[0]'h0) = false) →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        if leftmost = true then
          wpLexIntroBlk ext onExit ab post tailPost 23
            [.int .w64 last, .int .w64 first, .int .w64 comp,
             .int .w64 (BitVec.ofNat 64 (depth - 1)), .int .w64 lmVal, .int .w64 lastM16]
        else
          wpLexIntroBlk ext onExit ab post tailPost 15
            [.int .w64 last, .int .w64 first, .int .w64 comp,
             .int .w64 (BitVec.ofNat 64 (depth - 1)), .int .w64 lmVal, .int .w64 lastM16]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 12
        [.int .w64 (first + BitVec.ofNat 64 (16 * (xs.length - 1))),
         .int .w64 last, .int .w64 first, .int .w64 comp, .int .w64 depthVal,
         .int .w64 lmVal, .int .w64 lastM16,
         .int .w64 (first + BitVec.ofNat 64 (16 * (xs.length / 2)))] := by
  let n := xs.length
  let half := n / 2
  have hF1 : first + 16#64 = first + BitVec.ofNat 64 (16 * 1) := by simp
  have hF2 : first + 32#64 = first + BitVec.ofNat 64 (16 * 2) := by simp
  have hMidM1 : first + BitVec.ofNat 64 (16 * half) - 16#64 =
      first + BitVec.ofNat 64 (16 * (half - 1)) := by
    rw [show 16 * half = 16 * (half - 1) + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact bv64_add_sub_cancel_pv _ _
  have hMidP1 : first + BitVec.ofNat 64 (16 * half) + 16#64 =
      first + BitVec.ofNat 64 (16 * (half + 1)) := by
    rw [show 16 * (half + 1) = 16 * half + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  have hLastM2 : last - 32#64 = first + BitVec.ofNat 64 (16 * (n - 2)) := by
    rw [hLast, show 16 * n = 16 * (n - 2) + 32 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact bv64_add_sub_cancel_pv _ _
  have hLastM3 : last - 48#64 = first + BitVec.ofNat 64 (16 * (n - 3)) := by
    rw [hLast, show 16 * n = 16 * (n - 3) + 48 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact bv64_add_sub_cancel_pv _ _
  prog_enter
  prog_pure_n 6
  -- Call 1: sort3(first, mid, last-16, comp)
  refine wpLexIntroOps_call_sort3_abc hDeep (comp := comp) (a := 0) (b := half) (c := n - 1)
    (by omega) (by omega) (by omega) (by omega) hValid ?_
    fun xs1 _ _ _ hP1 hLen1 _ _ _ _ => ?_
  · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.mul_zero, BitVec.add_zero]
    rfl
  · have hV1 : ∀ x ∈ xs1, reader.valid x := valid_of_perm_pv hValid hP1
    prog_pure_n 8
    -- Call 2: sort3(first+16, mid-16, last-32, comp)
    refine wpLexIntroOps_call_sort3_abc hDeep (comp := comp) (a := 1) (b := half - 1) (c := n - 2)
      (by omega) (by omega) (by omega) (by omega) hV1 ?_
      fun xs2 _ _ _ hP2 hLen2 _ _ _ _ => ?_
    · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hF1, hLastM2]
      exact congrArg (fun x => [Val.int W.w64 (first + BitVec.ofNat 64 (16 * 1)), Val.int W.w64 x,
        Val.int W.w64 (first + BitVec.ofNat 64 (16 * (n - 2))), Val.int W.w64 comp]) hMidM1
    · have hP2' : xs2.Perm xs := hP2.trans hP1
      have hV2 : ∀ x ∈ xs2, reader.valid x := valid_of_perm_pv hValid hP2'
      prog_pure_n 8
      -- Call 3: sort3(first+32, mid+16, last-48, comp)
      refine wpLexIntroOps_call_sort3_abc hDeep (comp := comp) (a := 2) (b := half + 1) (c := n - 3)
        (by omega) (by omega) (by omega) (by omega) hV2 ?_
        fun xs3 _ _ _ hP3 hLen3 _ _ _ _ => ?_
      · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hF2, hLastM3]
        exact congrArg (fun x => [Val.int W.w64 (first + BitVec.ofNat 64 (16 * 2)), Val.int W.w64 x,
          Val.int W.w64 (first + BitVec.ofNat 64 (16 * (n - 3))), Val.int W.w64 comp]) hMidP1
      · have hP3' : xs3.Perm xs := hP3.trans hP2'
        have hV3 : ∀ x ∈ xs3, reader.valid x := valid_of_perm_pv hValid hP3'
        prog_pure_n 8
        -- Call 4: sort3(mid-16, mid, mid+16, comp)
        refine wpLexIntroOps_call_sort3_abc hDeep (comp := comp) (a := half - 1) (b := half) (c := half + 1)
          (by omega) (by omega) (by omega) (by omega) hV3 ?_
          fun xs4 m0 m1 m2 hP4 hLen4 hSort4 _ hAtMid hAtMidP1 => ?_
        · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [show first + BitVec.ofNat 64 (16 * (xs.length / 2)) - 16#64 =
              first + BitVec.ofNat 64 (16 * (half - 1)) from hMidM1,
            show first + BitVec.ofNat 64 (16 * (xs.length / 2)) + 16#64 =
              first + BitVec.ofNat 64 (16 * (half + 1)) from hMidP1]
        · have hP4' : xs4.Perm xs := hP4.trans hP3'
          have h0Lt4 : 0 < xs4.length := by omega
          have hMidLt4 : half < xs4.length := by omega
          -- Swap xs4[0] and xs4[half] through LexTemp16
          refine wpLexIntroOps_load_pod16_v128 (i := 0) h0Lt4 (by omega)
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64, Nat.mul_zero, BitVec.add_zero]) ?_
          prog_pure_n 1
          refine Entails.trans (by sep_perm :
            (ptsTo first .full (pod16ListBytes xs4) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
            LexTemp16 ab ∗ (ptsTo first .full (pod16ListBytes xs4) ∗ reader.mem ∗ F)) ?_
          refine wpLexIntroOps_store_temp16 (v := xs4[0]'h0Lt4)
            (by rfl) (by rfl) ?_
          refine Entails.trans (by sep_perm :
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes (xs4[0]'h0Lt4)) ∗
              ptsTo first .full (pod16ListBytes xs4) ∗ reader.mem ∗ F) ⊢
            ptsTo first .full (pod16ListBytes xs4) ∗
              (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes (xs4[0]'h0Lt4)) ∗
                reader.mem ∗ F)) ?_
          refine wpLexIntroOps_load_pod16_v128 (i := half) hMidLt4 (by omega) (by rfl) ?_
          refine wpLexIntroOps_store_pod16_v128 (i := 0) (v := xs4[half]'hMidLt4) h0Lt4 (by omega)
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64, Nat.mul_zero, BitVec.add_zero])
            (by rfl) ?_
          prog_pure_n 1
          refine Entails.trans (by sep_perm :
            (ptsTo first .full (pod16ListBytes (xs4.set 0 (xs4[half]'hMidLt4))) ∗
              ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes (xs4[0]'h0Lt4)) ∗
              reader.mem ∗ F) ⊢
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes (xs4[0]'h0Lt4)) ∗
              (ptsTo first .full (pod16ListBytes (xs4.set 0 (xs4[half]'hMidLt4))) ∗
                reader.mem ∗ F))) ?_
          refine wpLexIntroOps_load_temp16_release (v := xs4[0]'h0Lt4) (by rfl) ?_
          refine Entails.trans (by sep_perm :
            (LexTemp16 ab ∗ ptsTo first .full (pod16ListBytes (xs4.set 0 (xs4[half]'hMidLt4))) ∗
              reader.mem ∗ F) ⊢
            ptsTo first .full (pod16ListBytes (xs4.set 0 (xs4[half]'hMidLt4))) ∗
              (reader.mem ∗ LexTemp16 ab ∗ F)) ?_
          refine wpLexIntroOps_store_pod16_v128 (i := half) (v := xs4[0]'h0Lt4)
            (by simp; omega) (by simp; omega) (by rfl) (by rfl) ?_
          prog_pure_n 6; prog_term; prog_term
          rw [hDepthSub, bv64_and1_eq_zero_iff hLm]
          let xs5 := (xs4.set 0 (xs4[half]'hMidLt4)).set half (xs4[0]'h0Lt4)
          have hSwapEq : xs5 = listSwap xs4 0 half := (listSwap_eq_set_set xs4 h0Lt4 hMidLt4).symm
          have hP5 : xs5.Perm xs := by
            rw [hSwapEq]; exact (listSwap_perm xs4 0 half).trans hP4'
          have hWit : ∀ h0 : 0 < xs5.length,
              ∃ m, ∃ hm : m < xs5.length,
                1 ≤ m ∧ reader.lexLt (xs5[m]'hm) (xs5[0]'h0) = false := by
            intro h0
            refine ⟨half + 1, by simp [xs5]; omega, by omega, ?_⟩
            have hAt0 : xs5[0]'h0 = m1 := by
              simp only [xs5]
              rw [List.getElem_set_ne (by omega), List.getElem_set_self, hAtMid]
            have hAtP1 : xs5[half + 1]'(by simp [xs5]; omega) = m2 := by
              simp only [xs5]
              rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), hAtMidP1]
            rw [hAt0, hAtP1]
            exact (sortedBy_iff_forall_lt.mp hSort4) 1 2 (by simp) (by simp) (by omega)
          cases hLmCase : leftmost with
          | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hD := hAfter xs5 hP5 hWit
              simp only [hLmCase, Bool.false_eq_true, ↓reduceIte] at hD
              exact hD
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              -- B13 -> B23
              prog_enter; prog_term; prog_term
              have hD := hAfter xs5 hP5 hWit
              simp only [hLmCase, ↓reduceIte] at hD
              exact hD

public section

/-- `B11` (`n ≥ 24, depth ≥ 1`): selects pivot into `xs'[0]` via median-of-3 (`n < 129`, `B14`)
    or Tukey ninther (`n ≥ 129`, `B12`), decrements `depth`, and dispatches to `B23`
    (`part_right`, when `leftmost = true` or `sentVal < xs'[0]`) or `B27` (`part_left`, when
    `leftmost = false` and `sentVal ≥ xs'[0]`). -/
theorem wpLexIntro_B11_pivot
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {maxRecDepth : Nat} {xs : List Pod16}
    {dqSent : Dfrac} {sentVal : Pod16}
    {last first comp depthVal lmVal lastM16 : BitVec 64}
    {depth : Nat} {leftmost : Bool} {F : SepProp}
    (hDeep : IntrosortLexDeepExt ext maxRecDepth reader)
    (hGe24 : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hDepth : depthVal = BitVec.ofNat 64 depth)
    (hDepthPos : 1 ≤ depth) (hDepthLt : depth < 2 ^ 64)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hSent : leftmost = false →
      reader.valid sentVal ∧ ∀ x ∈ xs, reader.lexLt x sentVal = false)
    (hPartRight : ∀ ys : List Pod16,
      ys.Perm xs →
      (∀ h0 : 0 < ys.length, ∃ m, ∃ hm : m < ys.length,
        1 ≤ m ∧ reader.lexLt (ys[m]'hm) (ys[0]'h0) = false) →
      ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 23
          [.int .w64 last, .int .w64 first, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 (depth - 1)), .int .w64 lmVal, .int .w64 lastM16])
    (hPartLeft : ∀ ys : List Pod16,
      leftmost = false →
      ys.Perm xs →
      (∀ h0 : 0 < ys.length, reader.lexLt sentVal (ys[0]'h0) = false) →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 27
          [.int .w64 last, .int .w64 first, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 (depth - 1)), .int .w64 lastM16]) :
    ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 11
        [.int .w64 last, .int .w64 first, .int .w64 comp, .int .w64 depthVal,
         .int .w64 lmVal, .int .w64 lastM16, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  let n := xs.length
  let half := n / 2
  have hDepthSub : depthVal - 1#64 = BitVec.ofNat 64 (depth - 1) := by
    rw [hDepth, show depth = (depth - 1) + 1 by omega, BitVec.ofNat_add]
    exact bv64_add_sub_cancel_pv _ _
  have hMidAddr : first + ((BitVec.ofNat 64 n >>> 1) <<< 4) =
      first + BitVec.ofNat 64 (16 * half) := by
    rw [bv64_lshr1_ofNat n (by omega)]
    have hShl : BitVec.ofNat 64 half <<< 4 = BitVec.ofNat 64 (16 * half) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show half < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 16 * half < 2 ^ 64 by omega)]
      have hMod : half * 2 ^ 4 = 16 * half := by omega
      rw [Nat.shiftLeft_eq, hMod, Nat.mod_eq_of_lt (by omega)]
    rw [hShl]
  have hLastM16Idx : last - 16#64 = first + BitVec.ofNat 64 (16 * (n - 1)) := by
    rw [hLast, show 16 * n = 16 * (n - 1) + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact bv64_add_sub_cancel_pv _ _
  -- Shared post-pivot dispatch (handles both leftmost = true -> B23 and leftmost = false -> B15)
  have hDispatch : ∀ (ys : List Pod16),
      ys.Perm xs →
      (∀ h0 : 0 < ys.length, ∃ m, ∃ hm : m < ys.length,
        1 ≤ m ∧ reader.lexLt (ys[m]'hm) (ys[0]'h0) = false) →
      ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        if leftmost = true then
          wpLexIntroBlk ext onExit ab post tailPost 23
            [.int .w64 last, .int .w64 first, .int .w64 comp,
             .int .w64 (BitVec.ofNat 64 (depth - 1)), .int .w64 lmVal, .int .w64 lastM16]
        else
          wpLexIntroBlk ext onExit ab post tailPost 15
            [.int .w64 last, .int .w64 first, .int .w64 comp,
             .int .w64 (BitVec.ofNat 64 (depth - 1)), .int .w64 lmVal, .int .w64 lastM16] := by
    intro ys hPerm hWit
    cases hLmCase : leftmost with
    | true =>
        simp only [↓reduceIte]
        simpa [hLmCase] using hPartRight ys hPerm hWit
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hSentV, _⟩ := hSent hLmCase
        have hLenY : ys.length = n := hPerm.length_eq
        have hPosY : 0 < ys.length := by omega
        have hValidY : ∀ x ∈ ys, reader.valid x := valid_of_perm_pv hValid hPerm
        have hPivV : reader.valid (ys[0]'hPosY) := hValidY _ (List.getElem_mem hPosY)
        refine wpLexIntro_B15_sentinelCmp hPosY (by omega) hSentV hPivV ?_ ?_
        · intro _
          simpa [hLmCase] using hPartRight ys hPerm hWit
        · intro hFalse
          exact hPartLeft ys hLmCase hPerm (fun _ => hFalse)
  -- Enter B11
  prog_enter; prog_pure_n 9; prog_term; prog_term
  rw [bv64_len_ult129 (by omega), hMidAddr, hLastM16Idx]
  by_cases hSmall : xs.length < 129
  · -- B14: median-of-3 via 1x __sort3(mid, first, last-16, comp)
    simp only [hSmall, decide_true, ↓reduceIte]
    prog_enter; prog_pure_n 6
    refine Entails.trans (by sep_perm :
      ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗
        ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          LexTemp16 ab ∗ F)) ?_
    refine wpLexIntroOps_call_sort3_bac hDeep (comp := comp) (a := 0) (b := half) (c := n - 1)
      (by omega) (by omega) (by omega) (by omega) hValid ?_
      fun ys b0 b1 b2 hPerm hLenY hSort hAt0 _ hAtEnd => ?_
    · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Nat.mul_zero, BitVec.add_zero]
    · prog_pure_n 6; prog_term; prog_term
      rw [hDepthSub, bv64_and1_ne_zero_iff hLm]
      have hWit : ∀ h0 : 0 < ys.length,
          ∃ m, ∃ hm : m < ys.length,
            1 ≤ m ∧ reader.lexLt (ys[m]'hm) (ys[0]'h0) = false := by
        intro h0
        refine ⟨n - 1, by omega, by omega, ?_⟩
        rw [hAtEnd, hAt0]
        exact (sortedBy_iff_forall_lt.mp hSort) 1 2 (by simp) (by simp) (by omega)
      exact Entails.trans (by sep_perm) (hDispatch ys hPerm hWit)
  · -- B12: Tukey ninther
    simp only [hSmall, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗
        ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗ F)) ?_
    exact wpLexIntro_B12_ninther hDeep (by omega) hLast hBound hDepthSub hLm hValid
      (fun ys hP hW => Entails.trans (by sep_perm) (hDispatch ys hP hW))

end

end VerifiedLibraries.Libcxx.Sort
