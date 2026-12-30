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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeRotate
import ProofLib.Arm64.IPM

/-!
# Binary-Search Split (`B9..B21`, `B93`) for `std::__1::__inplace_merge<Movable64Sp3*>`

Proves `wpMerge_B9`: spills outer-loop frame values (`first`, `last`, `buff`, `buffSize`), handles
the `len1 == 1` single-swap fast exit (`B93 → B104`), runs `upper_bound` (`len1 < len2`, `B10..B13`)
or `lower_bound` (`len1 ≥ len2`, `B14..B19`), invokes `wpMerge_B22` to rotate `a2 ++ b1 ↦ b1 ++ a2`,
and enters `B38` with the verified split `(a1, a2, b1, b2)` where
`stableMerge lt xs1 xs2 = stableMerge lt a1 b1 ++ stableMerge lt a2 b2`.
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

/-! ## 1. Pure Sortedness Monotonicity Helpers for Binary Search -/

private theorem sortedBy_lt_of_idx {α : Type} {lt : α → α → Bool} {xs : List α}
    (hs : SortedBy lt xs) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    lt (xs[j]'hj) (xs[i]'(by omega)) = false := by
  have hpw := List.pairwise_iff_getElem.mp hs i j (by omega) hj hij
  exact hpw

private theorem sortedBy_upper_right {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} (hs : SortedBy lt xs) {p : α} {m i : Nat}
    (hm : m < xs.length) (hmi : m ≤ i) (hi : i < xs.length)
    (hlt : lt p (xs[m]'hm) = true) : lt p (xs[i]'hi) = true := by
  by_cases heq : m = i
  · subst heq; exact hlt
  · have hge := sortedBy_lt_of_idx hs (show m < i by omega) hi
    exact hord.lt_of_lt_of_le hlt hge

private theorem sortedBy_upper_left {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} (hs : SortedBy lt xs) {p : α} {m i : Nat}
    (hm : m < xs.length) (him : i ≤ m)
    (hle : lt p (xs[m]'hm) = false) : lt p (xs[i]'(by omega)) = false := by
  by_cases heq : i = m
  · subst heq; exact hle
  · have hge := sortedBy_lt_of_idx hs (show i < m by omega) hm
    cases h : lt p (xs[i]'(by omega))
    · rfl
    · exact False.elim (Bool.false_ne_true (hle.symm.trans (hord.lt_of_lt_of_le h hge)))

private theorem sortedBy_lower_left {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} (hs : SortedBy lt xs) {p : α} {m i : Nat}
    (hm : m < xs.length) (him : i ≤ m)
    (hlt : lt (xs[m]'hm) p = true) : lt (xs[i]'(by omega)) p = true := by
  by_cases heq : i = m
  · subst heq; exact hlt
  · have hge := sortedBy_lt_of_idx hs (show i < m by omega) hm
    exact hord.lt_of_le_of_lt hge hlt

private theorem sortedBy_lower_right {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} (hs : SortedBy lt xs) {p : α} {m i : Nat}
    (hm : m < xs.length) (hmi : m ≤ i) (hi : i < xs.length)
    (hle : lt (xs[m]'hm) p = false) : lt (xs[i]'hi) p = false := by
  by_cases heq : m = i
  · subst heq; exact hle
  · have hge := sortedBy_lt_of_idx hs (show m < i by omega) hi
    cases h : lt (xs[i]'hi) p
    · rfl
    · exact False.elim (Bool.false_ne_true (hle.symm.trans (hord.lt_of_le_of_lt hge h)))

private theorem forall_mem_take_of_idx {α : Type} {xs : List α} {k : Nat} {P : α → Prop}
    (hk : k ≤ xs.length) (h : ∀ i (hi : i < k), P (xs[i]'(by omega))) :
    ∀ x ∈ xs.take k, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hik : i < k := by simp only [List.length_take] at hi; omega
  rw [List.getElem_take]
  exact h i hik

private theorem forall_mem_drop_of_idx {α : Type} {xs : List α} {k : Nat} {P : α → Prop}
    (h : ∀ i, k ≤ i → (hlt : i < xs.length) → P (xs[i]'hlt)) :
    ∀ x ∈ xs.drop k, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hik : k + i < xs.length := by simp only [List.length_drop] at hi; omega
  rw [List.getElem_drop]
  exact h (k + i) (by omega) hik

private theorem mov64Sp3Array_split_one (base : BitVec 64) (xs : List Movable64Sp3Val)
    {i : Nat} (hi : i < xs.length) :
    Movable64Sp3Array base xs =
      (Movable64Sp3Array base (xs.take i) ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) (xs[i]'hi) ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) (xs.drop (i + 1))) := by
  have h1 : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [h1]
  rw [mov64Sp3Array_append, mov64Sp3Array_cons]
  have hl : (xs.take i).length = i := by simp; omega
  rw [hl, bv64_add_64_succ]

/-! ## 2. `upper_bound` Loop (`B12 → B13`) & `lower_bound` Loop (`B17 → B18`) -/

private theorem wpMerge_B12_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first m2 : BitVec 64} {xs1 : List Movable64Sp3Val} {p : Movable64Sp3Val}
    {len2 : Nat} {F : SepProp}
    (hLen56 : xs1.length < 2 ^ 56) (hSort1 : SortedBy lt xs1)
    (hVal1 : ∀ x ∈ xs1, valid x) (hValP : valid p)
    (hCont : ∀ (k1 : Nat), k1 ≤ xs1.length →
      (∀ x ∈ xs1.take k1, lt p x = false) → (∀ x ∈ xs1.drop k1, lt p x = true) →
      (Movable64Sp3Array first xs1 ∗ Movable64Sp3At m2 p ∗ cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 13
          [.int .w64 (ab 0 + 80#64), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (BitVec.ofNat 64 xs1.length),
           .int .w64 (first + BitVec.ofNat 64 (64 * k1)),
           .int .w64 (BitVec.ofNat 64 len2), .int .w64 m2, .int .w64 first]) :
    ∀ (fuel rem lo : Nat), rem ≤ fuel → 0 < rem → (hBound : lo + rem ≤ xs1.length) →
      (∀ i (hi : i < lo), lt p (xs1[i]'(by omega)) = false) →
      (∀ i, lo + rem ≤ i → (hi : i < xs1.length) → lt p (xs1[i]'hi) = true) →
      (Movable64Sp3Array first xs1 ∗ Movable64Sp3At m2 p ∗ cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 12
          [.int .w64 (ab 0 + 80#64), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (BitVec.ofNat 64 xs1.length),
           .int .w64 (first + BitVec.ofNat 64 (64 * lo)),
           .int .w64 (BitVec.ofNat 64 len2), .int .w64 m2, .int .w64 first,
           .int .w64 (BitVec.ofNat 64 rem)] := by
  intro fuel
  induction fuel with
  | zero => intro rem _ hf hr; omega
  | succ f ih =>
    intro rem lo hFuel hRemPos hBound hL hR
    let half := rem / 2
    have hMidLt : lo + half < xs1.length := by omega
    let midEl := xs1[lo + half]'hMidLt
    prog_steps_block
    have hHalf : BitVec.ofNat 64 rem >>> (1 : Nat) = BitVec.ofNat 64 half := bv64_lshr1 rem (by omega)
    have hMidPtr : first + BitVec.ofNat 64 (64 * lo) + (BitVec.ofNat 64 rem >>> (1 : Nat) <<< (6 : Nat)) =
        first + BitVec.ofNat 64 (64 * (lo + half)) := by
      rw [hHalf]
      change first + BitVec.ofNat 64 (64 * lo) + (BitVec.ofNat 64 half <<< 6#64) = _
      rw [bv64_shl6, bv64_add_64_mul]
    rw [mov64Sp3Array_split_one first xs1 hMidLt]
    refine Entails.trans ?_
      (wpMergeOps_call_cmp hExt (pA := m2) (pB := first + BitVec.ofNat 64 (64 * (lo + half)))
        (eA := p) (eB := midEl)
        (F := Movable64Sp3Array first (xs1.take (lo + half)) ∗
              Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (lo + half + 1)))
                (xs1.drop (lo + half + 1)) ∗ F)
        (by simp [envGetList, envGet, hMidPtr]) hValP (hVal1 midEl (List.getElem_mem hMidLt))
        fun r0 hr0 => ?_)
    · ipm frame!
    · prog_steps_block
      have hCond := bv32_trunc_and1_ne0_iff r0
      rw [hr0] at hCond
      have hNotHalf : BitVec.ofNat 64 rem + ~~~(BitVec.ofNat 64 rem >>> (1 : Nat)) =
          BitVec.ofNat 64 (rem - half - 1) := by
        rw [hHalf]; exact bv64_add_not_half rem hRemPos (by omega)
      have hNextMid : first + BitVec.ofNat 64 (64 * lo) + (BitVec.ofNat 64 rem >>> (1 : Nat) <<< (6 : Nat)) + 64#64 =
          first + BitVec.ofNat 64 (64 * (lo + half + 1)) := by
        rw [hMidPtr, bv64_add_64_succ]
      rw [hCond, hNotHalf, hNextMid, hHalf]
      cases hlt : lt p midEl
      · -- lt p midEl = false -> search right: lo' = lo + half + 1, rem' = rem - half - 1
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hL' : ∀ i (hi : i < lo + half + 1), lt p (xs1[i]'(by omega)) = false := fun i hi =>
          sortedBy_upper_left hord hSort1 hMidLt (by omega) hlt
        cases hRem' : rem - half - 1 with
        | zero =>
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (hCont (lo + half + 1) (by omega)
            (forall_mem_take_of_idx (by omega) hL')
            (forall_mem_drop_of_idx fun i hge hi => hR i (by omega) hi))
          rw [mov64Sp3Array_split_one first xs1 hMidLt]; ipm frame!
        | succ r' =>
          have hNe0 : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r' + 1 < 2 ^ 64 by omega)] at this
            omega
          prog_branch_true
          refine Entails.trans ?_ (ih (r' + 1) (lo + half + 1) (by omega) (Nat.succ_pos r') (by omega)
            hL' (fun i hge hi => hR i (by omega) hi))
          rw [mov64Sp3Array_split_one first xs1 hMidLt]; ipm frame!
      · -- lt p midEl = true -> search left: lo' = lo, rem' = half
        simp only [↓reduceIte]
        have hR' : ∀ i, lo + half ≤ i → (hi : i < xs1.length) → lt p (xs1[i]'hi) = true :=
          fun i hge hi => sortedBy_upper_right hord hSort1 hMidLt hge hi hlt
        by_cases hHalf0 : half = 0
        · have hZ : BitVec.ofNat 64 half = 0#64 := by rw [hHalf0]
          rw [hZ]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (hCont lo (by omega)
            (forall_mem_take_of_idx (by omega) hL)
            (forall_mem_drop_of_idx fun i hge hi => hR' i (by omega) hi))
          rw [mov64Sp3Array_split_one first xs1 hMidLt]; ipm frame!
        · have hNe0 : BitVec.ofNat 64 half ≠ 0#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show half < 2 ^ 64 by omega)] at this
            omega
          prog_branch_true
          refine Entails.trans ?_ (ih half lo (by omega) (by omega) (by omega)
            hL (fun i hge hi => hR' i (by omega) hi))
          rw [mov64Sp3Array_split_one first xs1 hMidLt]; ipm frame!

private theorem wpMerge_B17_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first middle m1 : BitVec 64} {len11 len1 : Nat}
    {xs2 : List Movable64Sp3Val} {p : Movable64Sp3Val} {F : SepProp}
    (hLen56 : xs2.length < 2 ^ 56) (hSort2 : SortedBy lt xs2)
    (hVal2 : ∀ x ∈ xs2, valid x) (hValP : valid p)
    (hCont : ∀ (k2 : Nat), k2 ≤ xs2.length →
      (∀ y ∈ xs2.take k2, lt y p = true) → (∀ y ∈ xs2.drop k2, lt y p = false) →
      (Movable64Sp3Array middle xs2 ∗ Movable64Sp3At m1 p ∗ cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 18
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 (BitVec.ofNat 64 len11),
           .int .w64 middle, .int .w64 (BitVec.ofNat 64 len1), .int .w64 m1,
           .int .w64 (BitVec.ofNat 64 xs2.length),
           .int .w64 (middle + BitVec.ofNat 64 (64 * k2))]) :
    ∀ (fuel rem lo : Nat), rem ≤ fuel → 0 < rem → (hBound : lo + rem ≤ xs2.length) →
      (∀ i (hi : i < lo), lt (xs2[i]'(by omega)) p = true) →
      (∀ i, lo + rem ≤ i → (hi : i < xs2.length) → lt (xs2[i]'hi) p = false) →
      (Movable64Sp3Array middle xs2 ∗ Movable64Sp3At m1 p ∗ cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 17
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 (BitVec.ofNat 64 len11),
           .int .w64 middle, .int .w64 (BitVec.ofNat 64 len1), .int .w64 m1,
           .int .w64 (BitVec.ofNat 64 xs2.length),
           .int .w64 (middle + BitVec.ofNat 64 (64 * lo)),
           .int .w64 (BitVec.ofNat 64 rem)] := by
  intro fuel
  induction fuel with
  | zero => intro rem _ hf hr; omega
  | succ f ih =>
    intro rem lo hFuel hRemPos hBound hL hR
    let half := rem / 2
    have hMidLt : lo + half < xs2.length := by omega
    let midEl := xs2[lo + half]'hMidLt
    prog_steps_block
    have hHalf : BitVec.ofNat 64 rem >>> (1 : Nat) = BitVec.ofNat 64 half := bv64_lshr1 rem (by omega)
    have hMidPtr : middle + BitVec.ofNat 64 (64 * lo) + (BitVec.ofNat 64 rem >>> (1 : Nat) <<< (6 : Nat)) =
        middle + BitVec.ofNat 64 (64 * (lo + half)) := by
      rw [hHalf]
      change middle + BitVec.ofNat 64 (64 * lo) + (BitVec.ofNat 64 half <<< 6#64) = _
      rw [bv64_shl6, bv64_add_64_mul]
    rw [mov64Sp3Array_split_one middle xs2 hMidLt]
    refine Entails.trans ?_
      (wpMergeOps_call_cmp hExt (pA := middle + BitVec.ofNat 64 (64 * (lo + half))) (pB := m1)
        (eA := midEl) (eB := p)
        (F := Movable64Sp3Array middle (xs2.take (lo + half)) ∗
              Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * (lo + half + 1)))
                (xs2.drop (lo + half + 1)) ∗ F)
        (by simp [envGetList, envGet, hMidPtr]) (hVal2 midEl (List.getElem_mem hMidLt)) hValP
        fun r0 hr0 => ?_)
    · ipm frame!
    · prog_steps_block
      have hCond := bv32_trunc_and1_ne0_iff r0
      rw [hr0] at hCond
      have hNotHalf : BitVec.ofNat 64 rem + ~~~(BitVec.ofNat 64 rem >>> (1 : Nat)) =
          BitVec.ofNat 64 (rem - half - 1) := by
        rw [hHalf]; exact bv64_add_not_half rem hRemPos (by omega)
      have hNextMid : middle + BitVec.ofNat 64 (64 * lo) + (BitVec.ofNat 64 rem >>> (1 : Nat) <<< (6 : Nat)) + 64#64 =
          middle + BitVec.ofNat 64 (64 * (lo + half + 1)) := by
        rw [hMidPtr, bv64_add_64_succ]
      rw [hCond, hNotHalf, hNextMid, hHalf]
      cases hlt : lt midEl p
      · -- lt midEl p = false -> search left: lo' = lo, rem' = half
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hR' : ∀ i, lo + half ≤ i → (hi : i < xs2.length) → lt (xs2[i]'hi) p = false :=
          fun i hge hi => sortedBy_lower_right hord hSort2 hMidLt hge hi hlt
        by_cases hHalf0 : half = 0
        · have hZ : BitVec.ofNat 64 half = 0#64 := by rw [hHalf0]
          rw [hZ]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (hCont lo (by omega)
            (forall_mem_take_of_idx (by omega) hL)
            (forall_mem_drop_of_idx fun i hge hi => hR' i (by omega) hi))
          rw [mov64Sp3Array_split_one middle xs2 hMidLt]; ipm frame!
        · have hNe0 : BitVec.ofNat 64 half ≠ 0#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show half < 2 ^ 64 by omega)] at this
            omega
          prog_branch_true
          refine Entails.trans ?_ (ih half lo (by omega) (by omega) (by omega)
            hL (fun i hge hi => hR' i (by omega) hi))
          rw [mov64Sp3Array_split_one middle xs2 hMidLt]; ipm frame!
      · -- lt midEl p = true -> search right: lo' = lo + half + 1, rem' = rem - half - 1
        simp only [↓reduceIte]
        have hL' : ∀ i (hi : i < lo + half + 1), lt (xs2[i]'(by omega)) p = true := fun i hi =>
          sortedBy_lower_left hord hSort2 hMidLt (by omega) hlt
        cases hRem' : rem - half - 1 with
        | zero =>
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (hCont (lo + half + 1) (by omega)
            (forall_mem_take_of_idx (by omega) hL')
            (forall_mem_drop_of_idx fun i hge hi => hR i (by omega) hi))
          rw [mov64Sp3Array_split_one middle xs2 hMidLt]; ipm frame!
        | succ r' =>
          have hNe0 : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r' + 1 < 2 ^ 64 by omega)] at this
            omega
          prog_branch_true
          refine Entails.trans ?_ (ih (r' + 1) (lo + half + 1) (by omega) (Nat.succ_pos r') (by omega)
            hL' (fun i hge hi => hR i (by omega) hi))
          rw [mov64Sp3Array_split_one middle xs2 hMidLt]; ipm frame!

/-! ## 3. Top-Level Split & Rotate Entry (`B9 → {B93 → B104, B38}`) -/

/-- Entry `B9` after prefix strip (`0 < xs1.length`, `0 < xs2.length`, `lt xs2[0] xs1[0] = true`).
    Either completes immediately via single-swap `B93 → B104` when `xs1.length = 1 ∧ xs2.length = 1`,
    or splits via `upper_bound`/`lower_bound`, rotates `a2 ++ b1 ↦ b1 ++ a2`, and enters `B38`. -/
theorem wpMerge_B9 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val} {F : SepProp}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen1Pos : 0 < xs1.length) (hLen2Pos : 0 < xs2.length)
    (hHeadLt : lt (xs2[0]'hLen2Pos) (xs1[0]'hLen1Pos) = true)
    (hSort1 : SortedBy lt xs1) (hSort2 : SortedBy lt xs2)
    (hVal1 : ∀ x ∈ xs1, valid x) (hVal2 : ∀ x ∈ xs2, valid x)
    (hRet104 : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem ∗ F))
    (hCont38 : ∀ (a1 a2 b1 b2 : List Movable64Sp3Val) (s8 : Option (BitVec 64)),
      a1 ++ a2 = xs1 → b1 ++ b2 = xs2 →
      0 < a1.length + b1.length → 0 < a2.length + b2.length →
      stableMerge lt xs1 xs2 = stableMerge lt a1 b1 ++ stableMerge lt a2 b2 →
      (ptsToUninit (ab 0) 8 ∗
       slot8 (ab 0 + 8#64) s8 ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
       ptsToU64 (ab 0 + 24#64) .full (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))) ∗
       ptsToU64 (ab 0 + 32#64) .full buff ∗
       ptsToU64 (ab 0 + 40#64) .full (first + BitVec.ofNat 64 (64 * xs1.length)) ∗
       ptsToU64 (ab 0 + 48#64) .full first ∗
       (|==> ptsToUninit (ab 0 + 56#64) 24) ∗
       Movable64Sp3Array first (a1 ++ b1) ∗
       Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (a1.length + b1.length))) (a2 ++ b2) ∗
       cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 38
          [.int .w64 (BitVec.ofNat 64 b1.length), .int .w64 (ab 0 + 80#64),
           .int .w64 first, .int .w64 (BitVec.ofNat 64 a1.length),
           .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 buff,
           .int .w64 (first + BitVec.ofNat 64 (64 * a1.length)),
           .int .w64 (BitVec.ofNat 64 xs2.length),
           .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + b1.length))),
           .int .w64 (first + BitVec.ofNat 64 (64 * (a1.length + b1.length)))]) :
    (MergeFrame ab (first + BitVec.ofNat 64 (64 * xs1.length)) s48 ∗
     Movable64Sp3Array first (xs1 ++ xs2) ∗ cmpMem ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 9
        [.int .w64 (ab 0 + 80#64), .int .w64 first,
         .int .w64 (BitVec.ofNat 64 buffSize),
         .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
         .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 buff,
         .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
         .int .w64 (BitVec.ofNat 64 xs2.length), .int .w64 first] := by
  let middle := first + BitVec.ofNat 64 (64 * xs1.length)
  unfold MergeFrame
  rw [ptsToUninit_40_split (ab 0)]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64]
  have hSle : (BitVec.ofNat 64 xs2.length).sle (BitVec.ofNat 64 xs1.length) =
      decide (xs2.length ≤ xs1.length) :=
    bv64_sle_ofNat (by omega) (by omega)
  by_cases h12 : xs2.length ≤ xs1.length
  · -- len1 ≥ len2 -> B14 (lower_bound path or len1 == 1 swap)
    have hT : (BitVec.ofNat 64 xs2.length).sle (BitVec.ofNat 64 xs1.length) = true := by
      simpa [h12] using hSle
    prog_branch_true
    prog_steps_block
    by_cases hLen1Eq1 : xs1.length = 1
    · -- B93: len1 = 1 ∧ len2 = 1 -> swap *first and *middle, exit to B104
      have hLen2Eq1 : xs2.length = 1 := by omega
      have hEq1 : BitVec.ofNat 64 xs1.length = 1#64 := by rw [hLen1Eq1]
      rw [hEq1]
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      obtain ⟨x1, hx1⟩ : ∃ x1, xs1 = [x1] := by
        cases xs1 with
        | nil => simp at hLen1Eq1
        | cons x t =>
          cases t with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => simp at hLen1Eq1
      obtain ⟨x2, hx2⟩ : ∃ x2, xs2 = [x2] := by
        cases xs2 with
        | nil => simp at hLen2Eq1
        | cons x t =>
          cases t with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => simp at hLen2Eq1
      subst hx1; subst hx2
      have hlt12 : lt x2 x1 = true := hHeadLt
      have hMerge12 : stableMerge lt [x1] [x2] = [x2, x1] := by
        simp [stableMerge, hlt12]
      have hArr2 : Movable64Sp3Array first ([x1] ++ [x2]) =
          (Movable64Sp3At first x1 ∗ Movable64Sp3At (first + BitVec.ofNat 64 (64 * 1)) x2) := by
        simp [mov64Sp3Array_cons, mov64Sp3Array_nil]
      have hArr2' : Movable64Sp3Array first [x2, x1] =
          (Movable64Sp3At first x2 ∗ Movable64Sp3At (first + BitVec.ofNat 64 (64 * 1)) x1) := by
        simp [mov64Sp3Array_cons, mov64Sp3Array_nil]
      rw [hArr2]
      refine Entails.trans ?_
        (wpMergeOps_call_swap hExt (a0 := ab 0 + 48#64) (a1 := ab 0 + 40#64)
          (p1 := first) (p2 := first + BitVec.ofNat 64 (64 * 1))
          (dq1 := .full) (dq2 := .full) (e1 := x1) (e2 := x2)
          (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
                ptsToU64 (ab 0 + 24#64) .full (first + BitVec.ofNat 64 (64 * (1 + 1))) ∗
                ptsToU64 (ab 0 + 32#64) .full buff ∗
                ptsToUninit (ab 0 + 56#64) 24 ∗ cmpMem ∗ F)
          rfl ?_)
      · ipm frame!
      · prog_steps_block
        rw [hRet104, hMerge12, hArr2', allocaRes_merge_eq]
        ipm enter as [h48, h40, hA2, hA1, h0, h8, h16, h24, h32, h56, hCmp, hF]
        ipm update h40u consuming [h0, h8, h16, h24, h32] by
          (spills_u64_to_uninit40 (ab 0) (BitVec.ofNat 64 buffSize)
            (first + BitVec.ofNat 64 (64 * (1 + 1))) buff)
        ipm update h80u consuming [h40u, h40, h48, h56] by (by
          simpa [MergeFrame] using mergeFrame_to_uninit80 ab (first + BitVec.ofNat 64 (64 * 1)) first)
        ipm update intro
        ipm goal split left [h80u]
        · ipm goal split
          · exact hBound
          · ipm goal exact h80u
        · ipm frame!
    · -- len1 ≥ 2: lower_bound(middle, last, *(first + len1/2))
      have hNe1 : BitVec.ofNat 64 xs1.length ≠ 1#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs1.length < 2 ^ 64 by omega)] at this
        omega
      prog_branch_false
      prog_steps_block
      have hNeML : middle ≠ first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) :=
        bv64_ptr_ne first (by omega) hLen56 (by omega)
      prog_branch_false
      prog_steps_block
      let k1 := xs1.length / 2
      have hk1Lt : k1 < xs1.length := by omega
      have hk1Pos : 0 < k1 := by omega
      let p := xs1[k1]'hk1Lt
      have hDiv2 : (BitVec.ofNat 64 xs1.length + (BitVec.ofNat 64 xs1.length >>> (63 : Nat))).sshiftRight 1 =
          BitVec.ofNat 64 k1 := bv64_div2_signed xs1.length (by omega)
      have hSubML : first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) -
          (first + BitVec.ofNat 64 (64 * xs1.length)) =
          BitVec.ofNat 64 (64 * xs2.length) := by
        simpa [Nat.add_sub_cancel_left] using
          bv64_sub_64_mul first (i := xs1.length) (j := xs1.length + xs2.length) (by omega)
      have hAshr2 : (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) -
          (first + BitVec.ofNat 64 (64 * xs1.length))).sshiftRight 6 =
          BitVec.ofNat 64 xs2.length := by
        rw [hSubML]; exact bv64_ashr6_mul64 xs2.length (by omega)
      have hDiv2Shl : (BitVec.ofNat 64 xs1.length + (BitVec.ofNat 64 xs1.length >>> (63 : Nat))).sshiftRight 1 <<< (6 : Nat) =
          BitVec.ofNat 64 (64 * k1) := by
        rw [hDiv2]; exact bv64_shl6 k1
      change _ ⊢ wpMergeBlk ext onExit d ab post 17 _
      rw [hDiv2Shl, hDiv2, hAshr2]
      rw [mov64Sp3Array_append, mov64Sp3Array_split_one first xs1 hk1Lt]
      have hB17 := wpMerge_B17_loop (onExit := onExit) (d := d) hord hExt (ab := ab) (post := post)
        (first := first) (middle := middle) (m1 := first + BitVec.ofNat 64 (64 * k1))
        (len11 := k1) (len1 := xs1.length) (xs2 := xs2) (p := p)
        (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
              ptsToU64 (ab 0 + 24#64) .full (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))) ∗
              ptsToU64 (ab 0 + 32#64) .full buff ∗
              ptsToU64 (ab 0 + 40#64) .full middle ∗
              ptsToU64 (ab 0 + 48#64) .full first ∗
              ptsToUninit (ab 0 + 56#64) 24 ∗
              Movable64Sp3Array first (xs1.take k1) ∗
              Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (k1 + 1))) (xs1.drop (k1 + 1)) ∗ F)
        (by omega) hSort2 hVal2 (hVal1 p (List.getElem_mem hk1Lt)) ?_
        xs2.length xs2.length 0 (Nat.le_refl _) hLen2Pos (by omega) (fun _ h => by omega) (fun _ h1 h2 => by omega)
      · simp only [Nat.mul_zero, BitVec.add_zero] at hB17
        refine Entails.trans ?_ hB17
        ipm frame!
      · intro k2 hk2Le hL2 hR2
        prog_steps_block
        prog_steps_block
        have hSubK2 : (middle + BitVec.ofNat 64 (64 * k2) - middle).sshiftRight 6 =
            BitVec.ofNat 64 k2 := by
          have h1 : middle + BitVec.ofNat 64 (64 * k2) - middle = BitVec.ofNat 64 (64 * k2) := by bv_omega
          rw [h1]; exact bv64_ashr6_mul64 k2 (by omega)
        rw [hSubK2]
        let a1 := xs1.take k1
        let a2 := xs1.drop k1
        let b1 := xs2.take k2
        let b2 := xs2.drop k2
        have ha1Len : a1.length = k1 := by simp [a1]; omega
        have ha2Len : a2.length = xs1.length - k1 := by simp [a2]
        have hb1Len : b1.length = k2 := by simp [b1]; omega
        have hb2Len : b2.length = xs2.length - k2 := by simp [b2]
        have hSplitMerge : stableMerge lt xs1 xs2 = stableMerge lt a1 b1 ++ stableMerge lt a2 b2 := by
          have hxs1 : xs1 = a1 ++ p :: xs1.drop (k1 + 1) := by
            rw [← List.drop_eq_getElem_cons hk1Lt, List.take_append_drop]
          have ha2Eq : a2 = p :: xs1.drop (k1 + 1) := List.drop_eq_getElem_cons hk1Lt
          have h := stableMerge_of_lowerBound_split hord (a1 := a1) (a2 := xs1.drop (k1 + 1))
            (ys := xs2) (p := p) (k2 := k2) (by rw [← hxs1]; exact hSort1) hL2 hR2
          rw [← hxs1, ← ha2Eq] at h
          exact h
        have hMidEq : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * a2.length) = middle := by
          rw [bv64_add_64_mul]; congr 2; omega
        have hM2Eq : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * (a2.length + b1.length)) =
            middle + BitVec.ofNat 64 (64 * k2) := by
          rw [bv64_add_64_mul, show middle = first + BitVec.ofNat 64 (64 * xs1.length) from rfl,
              bv64_add_64_mul]; congr 2; omega
        have hB22 := wpMerge_B22 (onExit := onExit) (d := d) hExt (ab := ab) (post := post)
          (first := first) (len11 := BitVec.ofNat 64 k1) (len1 := BitVec.ofNat 64 xs1.length)
          (buff := buff) (m1 := first + BitVec.ofNat 64 (64 * k1)) (len2 := BitVec.ofNat 64 xs2.length)
          (a := a2) (b := b1)
          (F := ptsToUninit (ab 0) 8 ∗
                ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
                ptsToU64 (ab 0 + 24#64) .full (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))) ∗
                ptsToU64 (ab 0 + 40#64) .full middle ∗
                ptsToU64 (ab 0 + 48#64) .full first ∗
                Movable64Sp3Array first a1 ∗
                Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * k2)) b2 ∗ cmpMem ∗ F)
          (by omega) ?_ none
        · rw [hMidEq, hM2Eq, hb1Len] at hB22
          refine Entails.trans ?_ hB22
          dsimp only [slot8]
          have hxs2Split : Movable64Sp3Array middle xs2 =
              (Movable64Sp3Array middle b1 ∗ Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * k2)) b2) := by
            conv => lhs; rw [← List.take_append_drop k2 xs2]
            rw [mov64Sp3Array_append, hb1Len]
          have ha2Split : Movable64Sp3Array (first + BitVec.ofNat 64 (64 * k1)) a2 =
              (Movable64Sp3At (first + BitVec.ofNat 64 (64 * k1)) p ∗
               Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (k1 + 1))) (xs1.drop (k1 + 1))) := by
            have ha2Eq : a2 = p :: xs1.drop (k1 + 1) := List.drop_eq_getElem_cons hk1Lt
            rw [ha2Eq, mov64Sp3Array_cons, bv64_add_64_succ]
          rw [hxs2Split, mov64Sp3Array_append, ha2Split, hMidEq]
          ipm frame!
        · intro s8
          have hNewMid : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * b1.length) =
              first + BitVec.ofNat 64 (64 * (a1.length + b1.length)) := by
            rw [bv64_add_64_mul, ha1Len]
          have hM2' : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * (a2.length + b1.length)) =
              first + BitVec.ofNat 64 (64 * (xs1.length + b1.length)) := by
            rw [bv64_add_64_mul]; congr 2; omega
          rw [hNewMid, hM2', ← ha1Len]
          refine Entails.trans ?_ (hCont38 a1 a2 b1 b2 s8 (List.take_append_drop k1 xs1)
            (List.take_append_drop k2 xs2) (by omega) (by omega) hSplitMerge)
          rw [mov64Sp3Array_append, mov64Sp3Array_append, mov64Sp3Array_append, bv64_add_64_mul,
              ha1Len, hb1Len, ha2Len]
          have hB2Addr : first + BitVec.ofNat 64 (64 * (k1 + k2)) +
              BitVec.ofNat 64 (64 * (xs1.length - k1)) = middle + BitVec.ofNat 64 (64 * k2) := by
            rw [bv64_add_64_mul, show middle = first + BitVec.ofNat 64 (64 * xs1.length) from rfl,
                bv64_add_64_mul]; congr 2; omega
          rw [hB2Addr]
          ipm frame!
  · -- len1 < len2 -> B10..B13 (upper_bound path)
    have hF : (BitVec.ofNat 64 xs2.length).sle (BitVec.ofNat 64 xs1.length) = false := by
      simpa [h12] using hSle
    prog_branch_false
    prog_steps_block
    have hNeFM : first ≠ middle := by
      simpa [middle] using bv64_ptr_ne first (i := 0) (j := xs1.length) (by omega) (by omega) (by omega)
    prog_branch_false
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as64]
    let k2 := xs2.length / 2
    have hk2Lt : k2 < xs2.length := by omega
    have hk2Pos : 0 < k2 := by omega
    let p := xs2[k2]'hk2Lt
    have hDiv2 : (BitVec.ofNat 64 xs2.length + (BitVec.ofNat 64 xs2.length >>> (63 : Nat))).sshiftRight 1 =
        BitVec.ofNat 64 k2 := bv64_div2_signed xs2.length (by omega)
    have hSubFM : (first + BitVec.ofNat 64 (64 * xs1.length)) - first = BitVec.ofNat 64 (64 * xs1.length) := by
      bv_omega
    have hAshr1 : ((first + BitVec.ofNat 64 (64 * xs1.length)) - first).sshiftRight 6 = BitVec.ofNat 64 xs1.length := by
      rw [hSubFM]; exact bv64_ashr6_mul64 xs1.length (by omega)
    have hDiv2Shl : (BitVec.ofNat 64 xs2.length + (BitVec.ofNat 64 xs2.length >>> (63 : Nat))).sshiftRight 1 <<< (6 : Nat) =
        BitVec.ofNat 64 (64 * k2) := by
      rw [hDiv2]; exact bv64_shl6 k2
    change _ ⊢ wpMergeBlk ext onExit d ab post 12 _
    rw [hDiv2Shl, hDiv2, hAshr1]
    rw [mov64Sp3Array_append, mov64Sp3Array_split_one middle xs2 hk2Lt]
    have hB12 := wpMerge_B12_loop (onExit := onExit) (d := d) hord hExt (ab := ab) (post := post)
      (first := first) (m2 := middle + BitVec.ofNat 64 (64 * k2))
      (xs1 := xs1) (p := p) (len2 := xs2.length)
      (F := ptsToUninit (ab 0) 8 ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 k2) ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
            ptsToU64 (ab 0 + 24#64) .full (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))) ∗
            ptsToU64 (ab 0 + 32#64) .full buff ∗
            ptsToU64 (ab 0 + 40#64) .full middle ∗
            ptsToU64 (ab 0 + 48#64) .full first ∗
            ptsToUninit (ab 0 + 56#64) 24 ∗
            Movable64Sp3Array middle (xs2.take k2) ∗
            Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * (k2 + 1))) (xs2.drop (k2 + 1)) ∗ F)
      (by omega) hSort1 hVal1 (hVal2 p (List.getElem_mem hk2Lt)) ?_
      xs1.length xs1.length 0 (Nat.le_refl _) hLen1Pos (by omega) (fun _ h => by omega) (fun _ h1 h2 => by omega)
    · simp only [Nat.mul_zero, BitVec.add_zero] at hB12
      refine Entails.trans ?_ hB12
      ipm frame!
    · intro k1 hk1Le hL1 hR1
      prog_steps_block
      prog_steps_block
      have hSubK1 : (first + BitVec.ofNat 64 (64 * k1) - first).sshiftRight 6 =
          BitVec.ofNat 64 k1 := by
        have h1 : first + BitVec.ofNat 64 (64 * k1) - first = BitVec.ofNat 64 (64 * k1) := by bv_omega
        rw [h1]; exact bv64_ashr6_mul64 k1 (by omega)
      rw [hSubK1]
      let a1 := xs1.take k1
      let a2 := xs1.drop k1
      let b1 := xs2.take k2
      let b2 := xs2.drop k2
      have ha1Len : a1.length = k1 := by simp [a1]; omega
      have ha2Len : a2.length = xs1.length - k1 := by simp [a2]
      have hb1Len : b1.length = k2 := by simp [b1]; omega
      have hb2Len : b2.length = xs2.length - k2 := by simp [b2]
      have hSplitMerge : stableMerge lt xs1 xs2 = stableMerge lt a1 b1 ++ stableMerge lt a2 b2 := by
        have hxs2 : xs2 = b1 ++ p :: xs2.drop (k2 + 1) := by
          rw [← List.drop_eq_getElem_cons hk2Lt, List.take_append_drop]
        have hb2Eq : b2 = p :: xs2.drop (k2 + 1) := List.drop_eq_getElem_cons hk2Lt
        have h := stableMerge_of_upperBound_split hord (xs := xs1) (b1 := b1)
          (b2 := xs2.drop (k2 + 1)) (p := p) (k1 := k1) (by rw [← hxs2]; exact hSort2) hL1 hR1
        rw [← hxs2, ← hb2Eq] at h
        exact h
      have hMidEq : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * a2.length) = middle := by
        rw [bv64_add_64_mul]; congr 2; omega
      have hM2Eq : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * (a2.length + b1.length)) =
          middle + BitVec.ofNat 64 (64 * k2) := by
        rw [bv64_add_64_mul, show middle = first + BitVec.ofNat 64 (64 * xs1.length) from rfl,
            bv64_add_64_mul]; congr 2; omega
      have hB22 := wpMerge_B22 (onExit := onExit) (d := d) hExt (ab := ab) (post := post)
        (first := first) (len11 := BitVec.ofNat 64 k1) (len1 := BitVec.ofNat 64 xs1.length)
        (buff := buff) (m1 := first + BitVec.ofNat 64 (64 * k1)) (len2 := BitVec.ofNat 64 xs2.length)
        (a := a2) (b := b1)
        (F := ptsToUninit (ab 0) 8 ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
              ptsToU64 (ab 0 + 24#64) .full (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))) ∗
              ptsToU64 (ab 0 + 40#64) .full middle ∗
              ptsToU64 (ab 0 + 48#64) .full first ∗
              Movable64Sp3Array first a1 ∗
              Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * k2)) b2 ∗ cmpMem ∗ F)
        (by omega) ?_ (some (BitVec.ofNat 64 k2))
      · rw [hMidEq, hM2Eq, hb1Len] at hB22
        refine Entails.trans ?_ hB22
        dsimp only [slot8]
        have hxs1Split : Movable64Sp3Array first xs1 =
            (Movable64Sp3Array first a1 ∗ Movable64Sp3Array (first + BitVec.ofNat 64 (64 * k1)) a2) := by
          conv => lhs; rw [← List.take_append_drop k1 xs1]
          rw [mov64Sp3Array_append, ha1Len]
        have hb2Split : Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * k2)) b2 =
            (Movable64Sp3At (middle + BitVec.ofNat 64 (64 * k2)) p ∗
             Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * (k2 + 1))) (xs2.drop (k2 + 1))) := by
          have hb2Eq : b2 = p :: xs2.drop (k2 + 1) := List.drop_eq_getElem_cons hk2Lt
          rw [hb2Eq, mov64Sp3Array_cons, bv64_add_64_succ]
        rw [hxs1Split, mov64Sp3Array_append, hb2Split, hMidEq]
        ipm frame!
      · intro s8
        have hNewMid : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * b1.length) =
            first + BitVec.ofNat 64 (64 * (a1.length + b1.length)) := by
          rw [bv64_add_64_mul, ha1Len]
        have hM2' : first + BitVec.ofNat 64 (64 * k1) + BitVec.ofNat 64 (64 * (a2.length + b1.length)) =
            first + BitVec.ofNat 64 (64 * (xs1.length + b1.length)) := by
          rw [bv64_add_64_mul]; congr 2; omega
        rw [hNewMid, hM2', ← ha1Len]
        refine Entails.trans ?_ (hCont38 a1 a2 b1 b2 s8 (List.take_append_drop k1 xs1)
          (List.take_append_drop k2 xs2) (by omega) (by omega) hSplitMerge)
        rw [mov64Sp3Array_append, mov64Sp3Array_append, mov64Sp3Array_append, bv64_add_64_mul,
            ha1Len, hb1Len, ha2Len]
        have hB2Addr : first + BitVec.ofNat 64 (64 * (k1 + k2)) +
            BitVec.ofNat 64 (64 * (xs1.length - k1)) = middle + BitVec.ofNat 64 (64 * k2) := by
          rw [bv64_add_64_mul, show middle = first + BitVec.ofNat 64 (64 * xs1.length) from rfl,
              bv64_add_64_mul]; congr 2; omega
        rw [hB2Addr]
        ipm frame!

end VerifiedLibraries.Libcxx.Sort

end
