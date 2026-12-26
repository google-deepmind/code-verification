/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeCommon
import ProofLib.Arm64.IPM

/-!
# Inlined `std::__rotate_forward` (`B22..B37 → B38`) for `std::__1::__inplace_merge<Movable64Sp3*>`

Proves `wpMerge_B22`: rotates `[m1, middle)` and `[middle, m2)` in place (`a ++ b ↦ b ++ a`)
using `std::iter_swap`, preserving the spilled outer-loop frame and entering `B38` with
`new_middle = m1 + 64 * b.length`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdInplaceMergeMov64Sp3Decomp

/-! ## 1. Pure `rotateInv` & Two-Index Array Swapping -/

/-- Forward-rotation loop invariant on `cur` (length `a.length + b.length`) with `p ≤ r ≤ q ≤ cur.length`. -/
private def rotateInv {α : Type} (a b : List α) (p r q : Nat) (cur : List α) : Prop :=
  cur.length = a.length + b.length ∧
  p ≤ r ∧ r ≤ q ∧ q ≤ cur.length ∧
  cur.take p ++ cur.drop q ++ (cur.drop r).take (q - r) ++ (cur.drop p).take (r - p) = b ++ a

private theorem rotateInv_init {α : Type} (a b : List α) :
    rotateInv a b 0 a.length a.length (a ++ b) := by
  refine ⟨by simp, Nat.zero_le _, Nat.le_refl _, by simp, ?_⟩
  simp [List.drop_append, List.take_append]

private theorem rotateInv_done {α : Type} {a b cur : List α} {p : Nat}
    (h : rotateInv a b p cur.length cur.length cur) : cur = b ++ a := by
  rcases h with ⟨_, hp, _, _, heq⟩
  have h1 : cur.drop cur.length = [] := List.drop_length
  have h2 : (cur.drop p).take (cur.length - p) = cur.drop p := by
    apply List.take_of_length_le; simp
  rw [h1, h2] at heq
  simpa [List.take_append_drop] using heq

private theorem rotateInv_reset_q {α : Type} {a b cur : List α} {p r : Nat}
    (h : rotateInv a b p r cur.length cur) : rotateInv a b p r r cur := by
  rcases h with ⟨hlen, hpr, hrn, _, heq⟩
  refine ⟨hlen, hpr, Nat.le_refl _, hrn, ?_⟩
  have hdrop : cur.drop cur.length = [] := List.drop_length
  have htake : (cur.drop r).take (cur.length - r) = cur.drop r := by
    apply List.take_of_length_le; simp
  rw [hdrop, htake] at heq
  simpa using heq

private theorem rotateInv_done_of_eq {α : Type} {a b cur : List α} {p n : Nat}
    (h : rotateInv a b p n n cur) (hn : n = cur.length) : cur = b ++ a := by
  subst hn; exact rotateInv_done h

private theorem rotateInv_reset_q_of_eq {α : Type} {a b cur : List α} {p r n : Nat}
    (h : rotateInv a b p r n cur) (hn : n = cur.length) : rotateInv a b p r r cur := by
  subst hn; exact rotateInv_reset_q h

private theorem list_decomp_p_r_q {α : Type} {cur : List α} {p r q : Nat}
    (hpr : p < r) (hrq : r ≤ q) (hqn : q < cur.length) :
    let u := cur.take p
    let xp := cur[p]'(by omega)
    let v := (cur.drop (p + 1)).take (r - (p + 1))
    let w := (cur.drop r).take (q - r)
    let xq := cur[q]'hqn
    let z := cur.drop (q + 1)
    cur = u ++ [xp] ++ v ++ w ++ [xq] ++ z ∧
    u.length = p ∧ v.length = r - (p + 1) ∧ w.length = q - r := by
  dsimp only
  have hu : (cur.take p).length = p := by simp; omega
  have hv : ((cur.drop (p + 1)).take (r - (p + 1))).length = r - (p + 1) := by simp; omega
  have hw : ((cur.drop r).take (q - r)).length = q - r := by simp; omega
  refine ⟨?_, hu, hv, hw⟩
  have h1 : cur = cur.take p ++ cur.drop p := (List.take_append_drop p cur).symm
  have h2 : cur.drop p = cur[p]'(by omega) :: cur.drop (p + 1) := List.drop_eq_getElem_cons (by omega)
  have h3 : cur.drop (p + 1) = (cur.drop (p + 1)).take (r - (p + 1)) ++ cur.drop r := by
    have := (List.take_append_drop (r - (p + 1)) (cur.drop (p + 1))).symm
    rw [List.drop_drop, show p + 1 + (r - (p + 1)) = r by omega] at this
    exact this
  have h4 : cur.drop r = (cur.drop r).take (q - r) ++ cur.drop q := by
    have := (List.take_append_drop (q - r) (cur.drop r)).symm
    rw [List.drop_drop, show r + (q - r) = q by omega] at this
    exact this
  have h5 : cur.drop q = cur[q]'hqn :: cur.drop (q + 1) := List.drop_eq_getElem_cons hqn
  rw [h5] at h4; rw [h4] at h3; rw [h3] at h2; rw [h2] at h1
  simp only [List.append_assoc, List.singleton_append]
  exact h1

private def listSwap {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) : List α :=
  (xs.set i (xs[j]'hj)).set j (xs[i]'hi)

private theorem listSwap_length {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j hi hj).length = xs.length := by
  simp [listSwap]

private theorem list_set_mid {α : Type} (pre post : List α) (a b : α) :
    (pre ++ [a] ++ post).set pre.length b = pre ++ [b] ++ post := by
  rw [List.append_assoc, List.set_append]
  simp [List.append_assoc]

private theorem listSwap_decomp {α : Type} {cur : List α} {p r q : Nat}
    (hpr : p < r) (hrq : r ≤ q) (hqn : q < cur.length) :
    let u := cur.take p
    let xp := cur[p]'(by omega)
    let v := (cur.drop (p + 1)).take (r - (p + 1))
    let w := (cur.drop r).take (q - r)
    let xq := cur[q]'hqn
    let z := cur.drop (q + 1)
    listSwap cur p q (by omega) hqn = u ++ [xq] ++ v ++ w ++ [xp] ++ z := by
  dsimp only
  obtain ⟨hcur, hu, hv, hw⟩ := list_decomp_p_r_q hpr hrq hqn
  unfold listSwap
  conv => lhs; arg 1; arg 1; rw [hcur]
  have hp1 : (cur.take p ++ [cur[p]'(by omega)] ++ (cur.drop (p + 1)).take (r - (p + 1)) ++
      (cur.drop r).take (q - r) ++ [cur[q]'hqn] ++ cur.drop (q + 1)).set p (cur[q]'hqn) =
      cur.take p ++ [cur[q]'hqn] ++ (cur.drop (p + 1)).take (r - (p + 1)) ++
      (cur.drop r).take (q - r) ++ [cur[q]'hqn] ++ cur.drop (q + 1) := by
    have h1 := list_set_mid (cur.take p)
      ((cur.drop (p + 1)).take (r - (p + 1)) ++ (cur.drop r).take (q - r) ++ [cur[q]'hqn] ++ cur.drop (q + 1))
      (cur[p]'(by omega)) (cur[q]'hqn)
    rw [hu] at h1
    simpa [List.append_assoc] using h1
  rw [hp1]
  have hqLen : (cur.take p ++ [cur[q]'hqn] ++ (cur.drop (p + 1)).take (r - (p + 1)) ++
      (cur.drop r).take (q - r)).length = q := by simp [hu, hv, hw]; omega
  have h2 := list_set_mid
    (cur.take p ++ [cur[q]'hqn] ++ (cur.drop (p + 1)).take (r - (p + 1)) ++ (cur.drop r).take (q - r))
    (cur.drop (q + 1)) (cur[q]'hqn) (cur[p]'(by omega))
  rw [hqLen] at h2
  exact h2

private theorem rotateInv_swap_lt {α : Type} {a b cur : List α} {p r q : Nat}
    (hpr : p + 1 < r) (hrq : r ≤ q) (hqn : q < cur.length)
    (hinv : rotateInv a b p r q cur) :
    rotateInv a b (p + 1) r (q + 1) (listSwap cur p q (by omega) hqn) := by
  rcases hinv with ⟨hlen, _, _, _, heq⟩
  obtain ⟨_, hu, hv, hw⟩ := list_decomp_p_r_q (by omega : p < r) hrq hqn
  have hsw := listSwap_decomp (by omega : p < r) hrq hqn
  refine ⟨by rw [listSwap_length]; exact hlen, by omega, by omega, by rw [listSwap_length]; omega, ?_⟩
  let u := cur.take p
  let xp := cur[p]'(by omega)
  let v := (cur.drop (p + 1)).take (r - (p + 1))
  let w := (cur.drop r).take (q - r)
  let xq := cur[q]'hqn
  let z := cur.drop (q + 1)
  have hcur_eq : cur.take p ++ cur.drop q ++ (cur.drop r).take (q - r) ++ (cur.drop p).take (r - p) =
      u ++ [xq] ++ z ++ w ++ [xp] ++ v := by
    have hdp : (cur.drop p).take (r - p) = [xp] ++ v := by
      rw [List.drop_eq_getElem_cons (by omega : p < cur.length),
          show r - p = (r - (p + 1)) + 1 by omega, List.take_succ_cons]; rfl
    have hdq : cur.drop q = [xq] ++ z := by rw [List.drop_eq_getElem_cons hqn]; rfl
    rw [hdq, hdp]; simp [u, xp, v, w, xq, z, List.append_assoc]
  rw [hcur_eq] at heq
  rw [hsw]
  change (u ++ [xq] ++ v ++ w ++ [xp] ++ z).take (p + 1) ++
      (u ++ [xq] ++ v ++ w ++ [xp] ++ z).drop (q + 1) ++
      ((u ++ [xq] ++ v ++ w ++ [xp] ++ z).drop r).take (q + 1 - r) ++
      ((u ++ [xq] ++ v ++ w ++ [xp] ++ z).drop (p + 1)).take (r - (p + 1)) = b ++ a
  have hlen1 : (u ++ [xq]).length = p + 1 := by simp [u, hu]
  have hlen2 : (u ++ [xq] ++ v).length = r := by simp [u, v, hu, hv]; omega
  have hlen3 : (u ++ [xq] ++ v ++ w ++ [xp]).length = q + 1 := by simp [u, v, w, hu, hv, hw]; omega
  have ht1 : (u ++ [xq] ++ v ++ w ++ [xp] ++ z).take (p + 1) = u ++ [xq] := by
    have : u ++ [xq] ++ v ++ w ++ [xp] ++ z = (u ++ [xq]) ++ (v ++ w ++ [xp] ++ z) := by simp [List.append_assoc]
    rw [this, List.take_append, hlen1, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by omega)]
  have hd1 : (u ++ [xq] ++ v ++ w ++ [xp] ++ z).drop (q + 1) = z := by
    rw [List.drop_append, hlen3, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append]
  have hmid1 : ((u ++ [xq] ++ v ++ w ++ [xp] ++ z).drop r).take (q + 1 - r) = w ++ [xp] := by
    have : u ++ [xq] ++ v ++ w ++ [xp] ++ z = (u ++ [xq] ++ v) ++ ((w ++ [xp]) ++ z) := by simp [List.append_assoc]
    rw [this, List.drop_append, hlen2, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append]
    have hlw : (w ++ [xp]).length = q + 1 - r := by simp [w, hw]; omega
    rw [List.take_append, hlw, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by omega)]
  have hmid2 : ((u ++ [xq] ++ v ++ w ++ [xp] ++ z).drop (p + 1)).take (r - (p + 1)) = v := by
    have : u ++ [xq] ++ v ++ w ++ [xp] ++ z = (u ++ [xq]) ++ (v ++ (w ++ [xp] ++ z)) := by simp [List.append_assoc]
    have hlv : v.length = r - (p + 1) := hv
    rw [this, List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append,
        List.take_append, hlv, Nat.sub_self, List.take_zero,
        List.append_nil, List.take_of_length_le (by omega)]
  rw [ht1, hd1, hmid1, hmid2]
  simpa [List.append_assoc] using heq

private theorem rotateInv_swap_eq {α : Type} {a b cur : List α} {p r q : Nat}
    (hpr : p + 1 = r) (hrq : r ≤ q) (hqn : q < cur.length)
    (hinv : rotateInv a b p r q cur) :
    rotateInv a b (p + 1) (q + 1) (q + 1) (listSwap cur p q (by omega) hqn) := by
  rcases hinv with ⟨hlen, _, _, _, heq⟩
  obtain ⟨_, hu, _, hw⟩ := list_decomp_p_r_q (by omega : p < r) hrq hqn
  have hsw := listSwap_decomp (by omega : p < r) hrq hqn
  have hv0 : (cur.drop (p + 1)).take (r - (p + 1)) = [] := by simp [show r - (p + 1) = 0 by omega]
  refine ⟨by rw [listSwap_length]; exact hlen, by omega, Nat.le_refl _, by rw [listSwap_length]; omega, ?_⟩
  let u := cur.take p
  let xp := cur[p]'(by omega)
  let w := (cur.drop r).take (q - r)
  let xq := cur[q]'hqn
  let z := cur.drop (q + 1)
  have hcur_eq : cur.take p ++ cur.drop q ++ (cur.drop r).take (q - r) ++ (cur.drop p).take (r - p) =
      u ++ [xq] ++ z ++ w ++ [xp] := by
    have hdp : (cur.drop p).take (r - p) = [xp] := by
      rw [List.drop_eq_getElem_cons (by omega : p < cur.length), show r - p = 1 by omega]; rfl
    have hdq : cur.drop q = [xq] ++ z := by rw [List.drop_eq_getElem_cons hqn]; rfl
    rw [hdq, hdp]; simp [u, xp, w, xq, z, List.append_assoc]
  rw [hcur_eq] at heq
  rw [hsw, hv0, List.append_nil]
  change (u ++ [xq] ++ w ++ [xp] ++ z).take (p + 1) ++
      (u ++ [xq] ++ w ++ [xp] ++ z).drop (q + 1) ++
      ((u ++ [xq] ++ w ++ [xp] ++ z).drop (q + 1)).take (q + 1 - (q + 1)) ++
      ((u ++ [xq] ++ w ++ [xp] ++ z).drop (p + 1)).take (q + 1 - (p + 1)) = b ++ a
  have hlen1 : (u ++ [xq]).length = p + 1 := by simp [u, hu]
  have hlen3 : (u ++ [xq] ++ w ++ [xp]).length = q + 1 := by simp [u, w, hu, hw]; omega
  have ht1 : (u ++ [xq] ++ w ++ [xp] ++ z).take (p + 1) = u ++ [xq] := by
    have : u ++ [xq] ++ w ++ [xp] ++ z = (u ++ [xq]) ++ (w ++ [xp] ++ z) := by simp [List.append_assoc]
    rw [this, List.take_append, hlen1, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by omega)]
  have hd1 : (u ++ [xq] ++ w ++ [xp] ++ z).drop (q + 1) = z := by
    rw [List.drop_append, hlen3, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append]
  have hmid2 : ((u ++ [xq] ++ w ++ [xp] ++ z).drop (p + 1)).take (q + 1 - (p + 1)) = w ++ [xp] := by
    have : u ++ [xq] ++ w ++ [xp] ++ z = (u ++ [xq]) ++ ((w ++ [xp]) ++ z) := by simp [List.append_assoc]
    rw [this, List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append]
    have hlw : (w ++ [xp]).length = q + 1 - (p + 1) := by simp [w, hw]; omega
    rw [List.take_append, hlw, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by omega)]
  rw [ht1, hd1, Nat.sub_self, List.take_zero, hmid2]
  simpa [List.append_assoc] using heq

/-- Split a `Movable64Sp3Array` at two strictly ordered indices `i < j < xs.length` for `iter_swap`. -/
theorem mov64Sp3Array_split_two (base : BitVec 64) (xs : List Movable64Sp3Val)
    {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    Movable64Sp3Array base xs =
      (Movable64Sp3Array base (xs.take i) ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) (xs[i]'(by omega)) ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * j)) (xs[j]'hj) ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (j + 1))) (xs.drop (j + 1))) := by
  have h1 : xs = xs.take i ++ (xs[i]'(by omega) :: ((xs.drop (i + 1)).take (j - (i + 1)) ++
      (xs[j]'hj :: xs.drop (j + 1)))) := by
    have ha := (List.take_append_drop i xs).symm
    have hb := List.drop_eq_getElem_cons (by omega : i < xs.length)
    have hc := (List.take_append_drop (j - (i + 1)) (xs.drop (i + 1))).symm
    rw [List.drop_drop, show i + 1 + (j - (i + 1)) = j by omega] at hc
    have hd := List.drop_eq_getElem_cons hj
    rw [hd] at hc; rw [hc] at hb; rw [hb] at ha; exact ha
  conv => lhs; rw [h1]
  rw [mov64Sp3Array_append, mov64Sp3Array_cons, mov64Sp3Array_append, mov64Sp3Array_cons]
  have hl1 : (xs.take i).length = i := by simp; omega
  have hl2 : ((xs.drop (i + 1)).take (j - (i + 1))).length = j - (i + 1) := by simp; omega
  rw [hl1, hl2, bv64_add_64_succ, bv64_add_64_mul, show i + 1 + (j - (i + 1)) = j by omega,
      bv64_add_64_succ]

/-- Recombine a `Movable64Sp3Array` after swapping elements at `i < j < xs.length`. -/
private theorem mov64Sp3Array_recombine_swap (base : BitVec 64) (xs : List Movable64Sp3Val)
    {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    (Movable64Sp3Array base (xs.take i) ∗
     Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) (xs[j]'hj) ∗
     Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
     Movable64Sp3At (base + BitVec.ofNat 64 (64 * j)) (xs[i]'(by omega)) ∗
     Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (j + 1))) (xs.drop (j + 1))) =
      Movable64Sp3Array base (listSwap xs i j (by omega) hj) := by
  have hsw := listSwap_decomp (cur := xs) (p := i) (r := j) (q := j) hij (Nat.le_refl _) hj
  dsimp only at hsw
  have hw0 : (xs.drop j).take (j - j) = [] := by simp
  rw [hw0, List.append_nil] at hsw
  rw [hsw]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [mov64Sp3Array_append, mov64Sp3Array_cons, mov64Sp3Array_append, mov64Sp3Array_cons]
  have hl1 : (xs.take i).length = i := by simp; omega
  have hl2 : ((xs.drop (i + 1)).take (j - (i + 1))).length = j - (i + 1) := by simp; omega
  rw [hl1, hl2, bv64_add_64_succ, bv64_add_64_mul, show i + 1 + (j - (i + 1)) = j by omega,
      bv64_add_64_succ]

/-- Helper for invoking `wpMergeOps_call_swap` on two indices `i < j` of `Movable64Sp3Array base cur`. -/
private theorem wpMergeOps_swap_array {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a0 a1 base : BitVec 64} {cur : List Movable64Sp3Val} {i j : Nat} {F : SepProp}
    (hij : i < j) (hj : j < cur.length)
    (hArgs : envGetList env argVars = [.int .w64 a0, .int .w64 a1])
    (hCont : (ptsToU64 a0 .full (base + BitVec.ofNat 64 (64 * i)) ∗
      ptsToU64 a1 .full (base + BitVec.ofNat 64 (64 * j)) ∗
      Movable64Sp3Array base (listSwap cur i j (by omega) hj) ∗ F) ⊢
        wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest env k) :
    (ptsToU64 a0 .full (base + BitVec.ofNat 64 (64 * i)) ∗
     ptsToU64 a1 .full (base + BitVec.ofNat 64 (64 * j)) ∗
     Movable64Sp3Array base cur ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k := by
  rw [mov64Sp3Array_split_two base cur hij hj]
  refine Entails.trans ?_
    (wpMergeOps_call_swap hExt (a0 := a0) (a1 := a1)
      (p1 := base + BitVec.ofNat 64 (64 * i)) (p2 := base + BitVec.ofNat 64 (64 * j))
      (dq1 := .full) (dq2 := .full) (e1 := cur[i]'(by omega)) (e2 := cur[j]'hj)
      (F := Movable64Sp3Array base (cur.take i) ∗
        Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((cur.drop (i + 1)).take (j - (i + 1))) ∗
        Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (j + 1))) (cur.drop (j + 1)) ∗ F)
      hArgs ?_)
  · ipm frame!
  · refine Entails.trans ?_ hCont
    rw [← mov64Sp3Array_recombine_swap base cur hij hj]
    ipm frame!

/-! ## 2. Phase 2 Loop (`B29..B36 → B37`) -/

private theorem wpMerge_B29_B34_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first len11 len1 m1 len2 newMid : BitVec 64}
    {a b : List Movable64Sp3Val} {F : SepProp}
    (hN56 : a.length + b.length < 2 ^ 56)
    (hDone : ∀ (s56 s72 : BitVec 64),
      (ptsToU64 (ab 0 + 56#64) .full s56 ∗ ptsToU64 (ab 0 + 72#64) .full s72 ∗
       Movable64Sp3Array m1 (b ++ a) ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 37
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 len11, .int .w64 len1,
           .int .w64 m1, .int .w64 len2,
           .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))), .int .w64 newMid]) :
    ∀ (fuel : Nat),
      (∀ (p r q : Nat) (cur : List Movable64Sp3Val),
        a.length + b.length - p ≤ fuel →
        p < r → r ≤ q → q < a.length + b.length →
        rotateInv a b p r q cur →
        (ptsToU64 (ab 0 + 56#64) .full (m1 + BitVec.ofNat 64 (64 * p)) ∗
         ptsToU64 (ab 0 + 72#64) .full (m1 + BitVec.ofNat 64 (64 * q)) ∗
         Movable64Sp3Array m1 cur ∗ F) ⊢
          wpMergeBlk ext onExit d ab post 29
            [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 len11,
             .int .w64 (m1 + BitVec.ofNat 64 (64 * q)), .int .w64 len1,
             .int .w64 (m1 + BitVec.ofNat 64 (64 * p)), .int .w64 m1, .int .w64 len2,
             .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))),
             .int .w64 (m1 + BitVec.ofNat 64 (64 * r)), .int .w64 newMid]) ∧
      (∀ (p r : Nat) (cur : List Movable64Sp3Val),
        a.length + b.length - p ≤ fuel →
        p < r → r < a.length + b.length →
        rotateInv a b p r r cur →
        (ptsToU64 (ab 0 + 56#64) .full (m1 + BitVec.ofNat 64 (64 * p)) ∗
         ptsToU64 (ab 0 + 72#64) .full (m1 + BitVec.ofNat 64 (64 * r)) ∗
         Movable64Sp3Array m1 cur ∗ F) ⊢
          wpMergeBlk ext onExit d ab post 34
            [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 len11,
             .int .w64 (m1 + BitVec.ofNat 64 (64 * (r + 1))), .int .w64 len1,
             .int .w64 (m1 + BitVec.ofNat 64 (64 * (p + 1))), .int .w64 m1, .int .w64 len2,
             .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))),
             .int .w64 (m1 + BitVec.ofNat 64 (64 * r)), .int .w64 newMid]) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor <;> (intro p r; first | (intro q _ hF hpr hrq hqn _; omega) | (intro _ hF hpr hrn _; omega))
  | succ f ih =>
    rcases ih with ⟨ih29, ih34⟩
    have h56 : ab 0 + 80#64 - 24#64 = ab 0 + 56#64 := by bv_omega
    have h72 : ab 0 + 80#64 - 8#64 = ab 0 + 72#64 := by bv_omega
    constructor
    · -- B29
      intro p r q cur hF hpr hrq hqn hInv
      have hlen : cur.length = a.length + b.length := hInv.1
      prog_steps_block
      refine Entails.trans (by sep_perm)
        (wpMergeOps_swap_array hExt (a0 := ab 0 + 56#64) (a1 := ab 0 + 72#64)
          (base := m1) (cur := cur) (i := p) (j := q) (by omega) (by omega) rfl ?_)
      prog_steps_block
      have hp1 : m1 + BitVec.ofNat 64 (64 * p) + 64#64 = m1 + BitVec.ofNat 64 (64 * (p + 1)) :=
        bv64_add_64_succ m1 p
      have hq1 : m1 + BitVec.ofNat 64 (64 * q) + 64#64 = m1 + BitVec.ofNat 64 (64 * (q + 1)) :=
        bv64_add_64_succ m1 q
      rw [hp1, hq1]
      by_cases hqEnd : q + 1 = a.length + b.length
      · rw [hqEnd]
        simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        by_cases hpEqR : p + 1 = r
        · rw [hpEqR]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hCurEq : listSwap cur p q (by omega) (by omega) = b ++ a :=
            rotateInv_done_of_eq (rotateInv_swap_eq hpEqR hrq (by omega) hInv)
              (by rw [listSwap_length, hlen, hqEnd])
          rw [hCurEq]
          refine Entails.trans ?_ (hDone (m1 + BitVec.ofNat 64 (64 * r))
            (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))))
          dsimp only [Val.encodeLE]; ipm frame!
        · have hNeR : m1 + BitVec.ofNat 64 (64 * (p + 1)) ≠ m1 + BitVec.ofNat 64 (64 * r) :=
            bv64_ptr_ne m1 (by omega) (by omega) hpEqR
          prog_branch_false
          prog_steps_block
          have hInv' : rotateInv a b (p + 1) r r (listSwap cur p q (by omega) (by omega)) :=
            rotateInv_reset_q_of_eq (rotateInv_swap_lt (by omega) hrq (by omega) hInv)
              (by rw [listSwap_length, hlen, hqEnd])
          have hp2 : m1 + BitVec.ofNat 64 (64 * p) + 128#64 = m1 + BitVec.ofNat 64 (64 * (p + 1 + 1)) := by
            have := bv64_add_64_mul m1 p 2; simpa [show p + 2 = p + 1 + 1 by omega] using this
          have hr1 : m1 + BitVec.ofNat 64 (64 * r) + 64#64 = m1 + BitVec.ofNat 64 (64 * (r + 1)) :=
            bv64_add_64_succ m1 r
          rw [hp2, hr1]
          refine Entails.trans ?_ (ih34 (p + 1) r (listSwap cur p q (by omega) (by omega))
            (by omega) (by omega) (by omega) hInv')
          dsimp only [Val.encodeLE]; ipm frame!
      · have hNeEnd : m1 + BitVec.ofNat 64 (64 * (q + 1)) ≠
            m1 + BitVec.ofNat 64 (64 * (a.length + b.length)) :=
          bv64_ptr_ne m1 (by omega) hN56 hqEnd
        prog_branch_false
        prog_steps_block
        prog_steps_block
        by_cases hpEqR : p + 1 = r
        · have hInv' : rotateInv a b (p + 1) (q + 1) (q + 1) (listSwap cur p q (by omega) (by omega)) :=
            rotateInv_swap_eq hpEqR hrq (by omega) hInv
          have hSel : (if ((if (m1 + BitVec.ofNat 64 (64 * (p + 1)) !=
              m1 + BitVec.ofNat 64 (64 * r)) = true then 0#32 else 1#32) != 0#32) = true
              then m1 + BitVec.ofNat 64 (64 * (q + 1))
              else m1 + BitVec.ofNat 64 (64 * r)) =
              m1 + BitVec.ofNat 64 (64 * (q + 1)) := by
            rw [hpEqR]; simp
          rw [hSel]
          refine Entails.trans ?_ (ih29 (p + 1) (q + 1) (q + 1) (listSwap cur p q (by omega) (by omega))
            (by omega) (by omega) (Nat.le_refl _) (by omega) hInv')
          dsimp only [Val.encodeLE]; ipm frame!
        · have hInv' : rotateInv a b (p + 1) r (q + 1) (listSwap cur p q (by omega) (by omega)) :=
            rotateInv_swap_lt (by omega) hrq (by omega) hInv
          have hNeR : m1 + BitVec.ofNat 64 (64 * (p + 1)) ≠ m1 + BitVec.ofNat 64 (64 * r) :=
            bv64_ptr_ne m1 (by omega) (by omega) hpEqR
          have hSel : (if ((if (m1 + BitVec.ofNat 64 (64 * (p + 1)) !=
              m1 + BitVec.ofNat 64 (64 * r)) = true then 0#32 else 1#32) != 0#32) = true
              then m1 + BitVec.ofNat 64 (64 * (q + 1))
              else m1 + BitVec.ofNat 64 (64 * r)) =
              m1 + BitVec.ofNat 64 (64 * r) := by
            simp [hNeR]
          rw [hSel]
          refine Entails.trans ?_ (ih29 (p + 1) r (q + 1) (listSwap cur p q (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega) hInv')
          dsimp only [Val.encodeLE]; ipm frame!
    · -- B34
      intro p r cur hF hpr hrn hInv
      have hlen : cur.length = a.length + b.length := hInv.1
      prog_steps_block
      refine Entails.trans (by sep_perm)
        (wpMergeOps_swap_array hExt (a0 := ab 0 + 56#64) (a1 := ab 0 + 72#64)
          (base := m1) (cur := cur) (i := p) (j := r) hpr (by omega) rfl ?_)
      prog_steps_block
      by_cases hrEnd : r + 1 = a.length + b.length
      · have hEqEnd : m1 + BitVec.ofNat 64 (64 * (r + 1)) =
            m1 + BitVec.ofNat 64 (64 * (a.length + b.length)) := by rw [hrEnd]
        prog_branch_false
        prog_steps_block
        by_cases hpEqR : p + 1 = r
        · rw [hpEqR]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hCurEq : listSwap cur p r (by omega) (by omega) = b ++ a :=
            rotateInv_done_of_eq (rotateInv_swap_eq hpEqR (Nat.le_refl _) (by omega) hInv)
              (by rw [listSwap_length, hlen, hrEnd])
          rw [hCurEq]
          refine Entails.trans ?_ (hDone (m1 + BitVec.ofNat 64 (64 * r))
            (m1 + BitVec.ofNat 64 (64 * (r + 1))))
          dsimp only [Val.encodeLE]; ipm frame!
        · have hNeR : m1 + BitVec.ofNat 64 (64 * (p + 1)) ≠ m1 + BitVec.ofNat 64 (64 * r) :=
            bv64_ptr_ne m1 (by omega) (by omega) hpEqR
          prog_branch_false
          prog_steps_block
          have hInv' : rotateInv a b (p + 1) r r (listSwap cur p r (by omega) (by omega)) :=
            rotateInv_reset_q_of_eq (rotateInv_swap_lt (by omega) (Nat.le_refl _) (by omega) hInv)
              (by rw [listSwap_length, hlen, hrEnd])
          rw [bv64_add_64_succ m1 (p + 1)]
          refine Entails.trans ?_ (ih34 (p + 1) r (listSwap cur p r (by omega) (by omega))
            (by omega) (by omega) hrn hInv')
          dsimp only [Val.encodeLE]; ipm frame!
      · have hNeEnd : m1 + BitVec.ofNat 64 (64 * (r + 1)) ≠
            m1 + BitVec.ofNat 64 (64 * (a.length + b.length)) :=
          bv64_ptr_ne m1 (by omega) hN56 hrEnd
        prog_branch_true
        prog_steps_block
        by_cases hpEqR : p + 1 = r
        · have hInv' : rotateInv a b (p + 1) (r + 1) (r + 1) (listSwap cur p r (by omega) (by omega)) :=
            rotateInv_swap_eq hpEqR (Nat.le_refl _) (by omega) hInv
          have hSel : (if ((if (m1 + BitVec.ofNat 64 (64 * (p + 1)) !=
              m1 + BitVec.ofNat 64 (64 * r)) = true then 0#32 else 1#32) != 0#32) = true
              then m1 + BitVec.ofNat 64 (64 * (r + 1))
              else m1 + BitVec.ofNat 64 (64 * r)) =
              m1 + BitVec.ofNat 64 (64 * (r + 1)) := by
            rw [hpEqR]; simp
          rw [hSel]
          refine Entails.trans ?_ (ih29 (p + 1) (r + 1) (r + 1) (listSwap cur p r (by omega) (by omega))
            (by omega) (by omega) (Nat.le_refl _) (by omega) hInv')
          dsimp only [Val.encodeLE]; ipm frame!
        · have hInv' : rotateInv a b (p + 1) r (r + 1) (listSwap cur p r (by omega) (by omega)) :=
            rotateInv_swap_lt (by omega) (Nat.le_refl _) (by omega) hInv
          have hNeR : m1 + BitVec.ofNat 64 (64 * (p + 1)) ≠ m1 + BitVec.ofNat 64 (64 * r) :=
            bv64_ptr_ne m1 (by omega) (by omega) hpEqR
          have hSel : (if ((if (m1 + BitVec.ofNat 64 (64 * (p + 1)) !=
              m1 + BitVec.ofNat 64 (64 * r)) = true then 0#32 else 1#32) != 0#32) = true
              then m1 + BitVec.ofNat 64 (64 * (r + 1))
              else m1 + BitVec.ofNat 64 (64 * r)) =
              m1 + BitVec.ofNat 64 (64 * r) := by
            simp [hNeR]
          rw [hSel]
          refine Entails.trans ?_ (ih29 (p + 1) r (r + 1) (listSwap cur p r (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega) hInv')
          dsimp only [Val.encodeLE]; ipm frame!

/-! ## 3. Phase 1 Loop (`B25..B28`) & Top-Level `wpMerge_B22` -/

private theorem wpMerge_B25_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first len11 len1 m1 len2 : BitVec 64}
    {a b : List Movable64Sp3Val} {F : SepProp}
    (haPos : 0 < a.length) (hN56 : a.length + b.length < 2 ^ 56)
    (hDone : ∀ (s56 s72 : BitVec 64),
      (ptsToU64 (ab 0 + 56#64) .full s56 ∗ ptsToU64 (ab 0 + 72#64) .full s72 ∗
       Movable64Sp3Array m1 (b ++ a) ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 37
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 len11, .int .w64 len1,
           .int .w64 m1, .int .w64 len2,
           .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))),
           .int .w64 (m1 + BitVec.ofNat 64 (64 * b.length))]) :
    ∀ (rem k r : Nat) (cur : List Movable64Sp3Val) (s56 s72 : BitVec 64),
      k + rem = b.length → 0 < k → k ≤ r → r ≤ a.length + k → r < a.length + b.length →
      rotateInv a b k (if k = r then a.length + k else r) (a.length + k) cur →
      (ptsToU64 (ab 0 + 56#64) .full s56 ∗ ptsToU64 (ab 0 + 72#64) .full s72 ∗
       Movable64Sp3Array m1 cur ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 25
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 len11,
           .int .w64 (m1 + BitVec.ofNat 64 (64 * r)), .int .w64 len1, .int .w64 m1,
           .int .w64 len2, .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))),
           .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + k))),
           .int .w64 (m1 + BitVec.ofNat 64 (64 * k))] := by
  intro rem
  induction rem with
  | zero =>
    intro k r cur s56 s72 hk _ hkr hrl hrLt hInv
    have hkB : k = b.length := by omega
    subst hkB
    prog_steps_block
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hEq : b.length = r
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      simp only [↓reduceIte] at hInv
      have hCurEq : cur = b ++ a := rotateInv_done_of_eq hInv hInv.1.symm
      rw [hCurEq]
      refine Entails.trans ?_ (hDone (m1 + BitVec.ofNat 64 (64 * b.length))
        (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))))
      dsimp only [Val.encodeLE]; ipm frame!
    · have hNeR : m1 + BitVec.ofNat 64 (64 * b.length) ≠ m1 + BitVec.ofNat 64 (64 * r) :=
        bv64_ptr_ne m1 (by omega) (by omega) hEq
      prog_branch_false
      prog_steps_block
      simp only [hEq, ↓reduceIte] at hInv
      have hInv2 : rotateInv a b b.length r r cur := rotateInv_reset_q_of_eq hInv hInv.1.symm
      refine Entails.trans ?_ ((wpMerge_B29_B34_loop (onExit := onExit) (d := d)
        (hExt := hExt) (ab := ab) (post := post) (first := first) (len11 := len11)
        (len1 := len1) (m1 := m1) (len2 := len2)
        (newMid := m1 + BitVec.ofNat 64 (64 * b.length)) (a := a) (b := b) (F := F)
        hN56 hDone (a.length + b.length - b.length)).1 b.length r r cur (Nat.le_refl _) (by omega)
        (Nat.le_refl _) hrLt hInv2)
      dsimp only [Val.encodeLE]; ipm frame!
  | succ rem' ih =>
    intro k r cur s56 s72 hk hkPos hkr hrl hrLt hInv
    have hNeEnd : m1 + BitVec.ofNat 64 (64 * (a.length + k)) ≠
        m1 + BitVec.ofNat 64 (64 * (a.length + b.length)) :=
      bv64_ptr_ne m1 (by omega) hN56 (by omega)
    prog_steps_block
    prog_branch_false
    prog_steps_block
    have hlen : cur.length = a.length + b.length := hInv.1
    have hqa : a.length + k < cur.length := by omega
    have hka : k < a.length + k := by omega
    refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
      (wpMergeOps_swap_array hExt (a0 := ab 0 + 56#64) (a1 := ab 0 + 72#64)
        (base := m1) (cur := cur) (i := k) (j := a.length + k) hka hqa rfl ?_)
    prog_steps_block
    let r1 := if k = r then a.length + k else r
    have hInv1 : rotateInv a b k r1 (a.length + k) cur := hInv
    have hSel : (if (m1 + BitVec.ofNat 64 (64 * k) == m1 + BitVec.ofNat 64 (64 * r))
        then m1 + BitVec.ofNat 64 (64 * (a.length + k))
        else m1 + BitVec.ofNat 64 (64 * r)) = m1 + BitVec.ofNat 64 (64 * r1) := by
      by_cases hkr' : k = r
      · simp [r1, hkr']
      · have hne := bv64_ptr_ne m1 (i := k) (j := r) (by omega) (by omega) hkr'
        simp [r1, hkr', hne]
    rw [hSel, bv64_add_64_succ m1 k, bv64_add_64_succ m1 (a.length + k),
        show a.length + k + 1 = a.length + (k + 1) by omega]
    have hkr1 : k < r1 := by
      dsimp only [r1]; split
      · exact hka
      · omega
    have hr1q : r1 ≤ a.length + k := by
      dsimp only [r1]; split
      · exact Nat.le_refl _
      · exact hrl
    have hr1Lt : r1 < a.length + b.length := by
      dsimp only [r1]; split
      · omega
      · exact hrLt
    have hInv' : rotateInv a b (k + 1) (if k + 1 = r1 then a.length + (k + 1) else r1)
        (a.length + (k + 1)) (listSwap cur k (a.length + k) (by omega) hqa) := by
      split
      · rename_i h1
        have h := rotateInv_swap_eq h1 hr1q hqa hInv1
        simpa [show a.length + k + 1 = a.length + (k + 1) by omega] using h
      · rename_i h1
        have h := rotateInv_swap_lt (by omega) hr1q hqa hInv1
        simpa [show a.length + k + 1 = a.length + (k + 1) by omega] using h
    refine Entails.trans ?_ (ih (k + 1) r1 (listSwap cur k (a.length + k) (by omega) hqa)
      (m1 + BitVec.ofNat 64 (64 * k)) (m1 + BitVec.ofNat 64 (64 * (a.length + k)))
      (by omega) (by omega) (by omega) (by omega) hr1Lt hInv')
    ipm frame!

/-- Inlined `std::__rotate_forward` (`B22..B37 → B38`): rotates `a ++ b` at `m1` into `b ++ a`
    and enters `B38` with `new_middle = m1 + 64 * b.length`. -/
theorem wpMerge_B22 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first len11 len1 buff m1 len2 : BitVec 64}
    {a b : List Movable64Sp3Val} {F : SepProp}
    (hN56 : a.length + b.length < 2 ^ 56)
    (hCont : ∀ (s8 : Option (BitVec 64)),
      (slot8 (ab 0 + 8#64) s8 ∗
       ptsToU64 (ab 0 + 32#64) .full buff ∗
       (|==> ptsToUninit (ab 0 + 56#64) 24) ∗
       Movable64Sp3Array m1 (b ++ a) ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 38
          [.int .w64 (BitVec.ofNat 64 b.length), .int .w64 (ab 0 + 80#64),
           .int .w64 first, .int .w64 len11, .int .w64 len1, .int .w64 buff,
           .int .w64 m1, .int .w64 len2,
           .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))),
           .int .w64 (m1 + BitVec.ofNat 64 (64 * b.length))]) :
    ∀ (s8 : Option (BitVec 64)),
      (slot8 (ab 0 + 8#64) s8 ∗
       ptsToU64 (ab 0 + 32#64) .full buff ∗
       ptsToUninit (ab 0 + 56#64) 24 ∗
       Movable64Sp3Array m1 (a ++ b) ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 22
          [.int .w64 (BitVec.ofNat 64 b.length), .int .w64 (ab 0 + 80#64),
           .int .w64 first, .int .w64 len11,
           .int .w64 (m1 + BitVec.ofNat 64 (64 * a.length)),
           .int .w64 len1, .int .w64 buff, .int .w64 m1, .int .w64 len2,
           .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length)))] := by
  intro s8
  prog_steps_block
  by_cases ha0 : a.length = 0
  · have ha : a = [] := List.eq_nil_of_length_eq_zero ha0
    subst ha
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, BitVec.add_zero,
      List.nil_append, beq_self_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (by simpa [List.append_nil] using hCont s8)
    ipm enter as [h8, h32, h24, hArr, hF]
    ipm have h24' consuming h24 by (bupd_intro (ptsToUninit (ab 0 + 56#64) 24))
    ipm frame!
  · have hNeA : m1 ≠ m1 + BitVec.ofNat 64 (64 * a.length) := by
      simpa using bv64_ptr_ne m1 (i := 0) (j := a.length) (by omega) (by omega) (by omega)
    prog_branch_false
    prog_steps_block
    by_cases hb0 : b.length = 0
    · have hb : b = [] := List.eq_nil_of_length_eq_zero hb0
      subst hb
      simp only [List.length_nil, Nat.add_zero, List.append_nil, beq_self_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (by simpa [List.nil_append, Nat.mul_zero, BitVec.add_zero] using hCont s8)
      ipm enter as [h8, h32, h24, hArr, hF]
      ipm have h24' consuming h24 by (bupd_intro (ptsToUninit (ab 0 + 56#64) 24))
      ipm frame!
    · have hNeB : m1 + BitVec.ofNat 64 (64 * a.length) ≠
          m1 + BitVec.ofNat 64 (64 * (a.length + b.length)) :=
        bv64_ptr_ne m1 (by omega) hN56 (by omega)
      prog_branch_false
      rw [ptsToUninit_24_split (ab 0 + 56#64)]
      have h64 : ab 0 + 56#64 + 8#64 = ab 0 + 64#64 := by bv_omega
      have h72 : ab 0 + 56#64 + 16#64 = ab 0 + 72#64 := by bv_omega
      rw [h64, h72]
      have hBody :
          (ptsToU64 (ab 0 + 56#64) .full (m1 + BitVec.ofNat 64 (64 * 0)) ∗
           ptsToU64 (ab 0 + 72#64) .full (m1 + BitVec.ofNat 64 (64 * a.length)) ∗
           ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 b.length) ∗
           ptsToU64 (ab 0 + 32#64) .full buff ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗
           Movable64Sp3Array m1 (a ++ b) ∗ F) ⊢
            wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
              (fun o _ => onExit o)
              [.call 1 2 [7, 5],
               .pure (.const .w64 64#64) [],
               .pure (.bin .add .w64) [12, 0],
               .pure (.const .w64 64#64) [],
               .pure (.bin .add .w64) [16, 0]]
              [.int .w64 (ab 0 + 72#64), .int .w64 0xfffffffffffffff8#64,
               .int .w64 (ab 0 + 56#64), .int .w64 0xffffffffffffffe8#64,
               .int .w64 (ab 0 + 8#64), .int .w64 (ab 0 + 72#64), .int .w64 8#64,
               .int .w64 (ab 0 + 56#64), .int .w64 24#64,
               .int .w64 (m1 + BitVec.ofNat 64 (64 * (a.length + b.length))),
               .int .w64 len2, .int .w64 m1, .int .w64 len1,
               .int .w64 (m1 + BitVec.ofNat 64 (64 * a.length)),
               .int .w64 len11, .int .w64 first, .int .w64 (ab 0 + 80#64),
               .int .w64 (BitVec.ofNat 64 b.length)]
              (fun env' => wpTerm (inplaceMergeArch ext onExit d) .erased ext 24
                (wpMergeBlk ext onExit d ab post) post post
                (.br 25 [20, 19, 18, 17, 16, 15, 14, 13, 0, 2]) env') := by
        have h0lt : 0 < a.length := Nat.pos_of_ne_zero ha0
        have haLt : a.length < (a ++ b).length := by simp; omega
        refine Entails.trans (by sep_perm)
          (wpMergeOps_swap_array hExt (a0 := ab 0 + 56#64) (a1 := ab 0 + 72#64)
            (base := m1) (cur := a ++ b) (i := 0) (j := a.length) h0lt haLt rfl ?_)
        prog_steps_block
        have h1 : m1 + 64#64 = m1 + BitVec.ofNat 64 (64 * 1) := by simp
        have ha1 : m1 + BitVec.ofNat 64 (64 * a.length) + 64#64 =
            m1 + BitVec.ofNat 64 (64 * (a.length + 1)) := bv64_add_64_succ m1 a.length
        rw [h1, ha1]
        have hInv1 : rotateInv a b 1 (if 1 = a.length then a.length + 1 else a.length)
            (a.length + 1) (listSwap (a ++ b) 0 a.length (by omega) haLt) := by
          split
          · rename_i ha1'
            exact rotateInv_swap_eq ha1' (Nat.le_refl _) haLt (rotateInv_init a b)
          · rename_i ha1'
            exact rotateInv_swap_lt (by omega) (Nat.le_refl _) haLt (rotateInv_init a b)
        have hB25 := wpMerge_B25_loop (onExit := onExit) (d := d) (hExt := hExt)
          (ab := ab) (post := post) (first := first) (len11 := len11) (len1 := len1)
          (m1 := m1) (len2 := len2) (a := a) (b := b)
          (F := ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 b.length) ∗
                ptsToU64 (ab 0 + 32#64) .full buff ∗
                ptsToUninit (ab 0 + 64#64) 8 ∗ F)
          h0lt hN56 ?_ (b.length - 1) 1 a.length (listSwap (a ++ b) 0 a.length (by omega) haLt)
          (m1 + BitVec.ofNat 64 (64 * 0)) (m1 + BitVec.ofNat 64 (64 * a.length))
          (by omega) (Nat.succ_pos 0) h0lt (by omega) (by omega) hInv1
        · refine Entails.trans ?_ hB25
          ipm frame!
        · intro s56 s72
          prog_steps_block
          refine Entails.trans ?_ (hCont (some (BitVec.ofNat 64 b.length)))
          dsimp only [slot8]
          ipm enter as [h56, h72, hArr, h8, h32, h64u, hF]
          ipm have h24 consuming [h56, h64u, h72] by (by
            have h := rot_u64_to_uninit24 (ab 0 + 56#64) s56 s72
            simpa [h64, h72] using h)
          ipm frame!
      cases s8 with
      | none =>
        dsimp only [slot8]
        prog_steps_block
        dsimp only [Val.encodeLE, Val.as64]
        refine Entails.trans ?_ hBody
        have hm1z : ptsTo (ab 0 + 56#64) .full (leBytes64 m1) =
            ptsToU64 (ab 0 + 56#64) .full (m1 + BitVec.ofNat 64 (64 * 0)) := by simp [ptsToU64]
        rw [hm1z]; ipm frame!
      | some v8 =>
        dsimp only [slot8]
        prog_steps_block
        dsimp only [Val.encodeLE, Val.as64]
        refine Entails.trans ?_ hBody
        have hm1z : ptsTo (ab 0 + 56#64) .full (leBytes64 m1) =
            ptsToU64 (ab 0 + 56#64) .full (m1 + BitVec.ofNat 64 (64 * 0)) := by simp [ptsToU64]
        rw [hm1z]; ipm frame!

end VerifiedLibraries.Libcxx.Sort

end
