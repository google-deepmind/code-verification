/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortCommon
import ProofLib.Arm64.Sep.Tactics

/-!
# Small-Array Sorting Networks (`len ∈ {2, 3, 4, 5}`) for `std::__1::__introsort<u64_struct*, false>`

Verifies blocks:
- `B107..B108 → B171` (`wpNb_B107_sort2`)
- `B109..B111, B131..B133, B148..B149 → B171` (`wpNb_B109_sort3`)
- `B112..B114, B134..B136, B150..B157 → B171` (`wpNb_B112_sort4`)
- `B104..B106, B128..B130, B144..B147, B158..B170 → B171` (`wpNb_B104_sort5`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

private theorem nb_pw2 {a b : BitVec 64} (h1 : a ≤ b) : [a, b].Pairwise (· ≤ ·) := by
  simp [h1]

private theorem nb_pw3 {a b c : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) :
    [a, b, c].Pairwise (· ≤ ·) := by
  simp [h1, h2, BitVec.le_trans h1 h2]

private theorem nb_pw4 {a b c d : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    [a, b, c, d].Pairwise (· ≤ ·) := by
  simp [h1, h2, h3, BitVec.le_trans h1 h2, BitVec.le_trans h2 h3,
    BitVec.le_trans (BitVec.le_trans h1 h2) h3]

private theorem nb_pw5 {a b c d e : BitVec 64}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e) :
    [a, b, c, d, e].Pairwise (· ≤ ·) := by
  have h12 := BitVec.le_trans h1 h2
  have h23 := BitVec.le_trans h2 h3
  have h34 := BitVec.le_trans h3 h4
  have h13 := BitVec.le_trans h12 h3
  have h24 := BitVec.le_trans h23 h4
  have h14 := BitVec.le_trans h13 h4
  simp [h1, h2, h3, h4, h12, h23, h34, h13, h24, h14]

private theorem nb_perm_of_count {xs ys : List (BitVec 64)}
    (h : ∀ z, xs.count z = ys.count z) : xs.Perm ys :=
  List.perm_iff_count.mpr h

/-! ## 1. `sort2` (`B107..B108 → B171`) -/

theorem wpNb_B107_sort2 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)}
    (hLen : xs.length = 2) (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 107 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases hCmp : a.ule b with
  | true =>
    have hLe : a ≤ b := (nb_bv64_ule_iff_le a b).mp hCmp
    refine nb_entails_ite_true rfl ?_
    exact wpNb_B171 (hPost [a, b] (List.Perm.refl _) (nb_pw2 hLe))
  | false =>
    have hLt : b < a := (nb_bv64_ule_false_iff_lt a b).mp hCmp
    refine nb_entails_ite_false rfl ?_
    prog_enter
    refine wpNbOps_store_u64 (i := 0) (v := b) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_pure_n 2
    refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_steps_block
    dsimp only [List.set]
    exact hPost [b, a] (List.Perm.swap _ _ _) (nb_pw2 (BitVec.le_of_lt hLt))

/-! ## 2. `sort3` (`B109..B111, B131..B133, B148..B149 → B171`) -/

theorem wpNb_B109_sort3 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)}
    (hLen : xs.length = 3) (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 109 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]; bv_omega) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases hBA : a.ule b with
  | true =>
    have hab : a ≤ b := (nb_bv64_ule_iff_le a b).mp hBA
    refine nb_entails_ite_true rfl ?_
    -- B131
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      exact wpNb_B171 (hPost [a, b, c] (List.Perm.refl _) (nb_pw3 hab hbc))
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B132
      prog_enter; prog_pure_n 2
      refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      dsimp only [List.set]
      refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
      prog_steps_block
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        exact wpNb_B171 (hPost [a, c, b]
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega)
          (nb_pw3 hac (BitVec.le_of_lt hcb)))
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B133
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        dsimp only [List.set]
        exact hPost [c, a, b]
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega)
          (nb_pw3 (BitVec.le_of_lt hca) hab)
  | false =>
    have hba : b < a := (nb_bv64_ule_false_iff_lt a b).mp hBA
    refine nb_entails_ite_false rfl ?_
    -- B110
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B148
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := b) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      dsimp only [List.set]
      prog_pure_n 2
      refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]; try bv_omega) (by simp) ?_
      prog_steps_block
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        exact wpNb_B171 (hPost [b, a, c]
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega)
          (nb_pw3 (BitVec.le_of_lt hba) hac))
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B149
        prog_enter; prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 2) (v := a) (by simp [envGet, Val.as64]; try bv_omega)
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        dsimp only [List.set]
        exact hPost [b, c, a]
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega)
          (nb_pw3 hbc (BitVec.le_of_lt hca))
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B111
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := a) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      exact hPost [c, b, a]
        (nb_perm_of_count fun z => by simp [List.count_cons]; omega)
        (nb_pw3 (BitVec.le_of_lt hcb) (BitVec.le_of_lt hba))

/-! ## 3. `sort4` (`B112..B114, B134..B136, B150..B157 → B171`) -/

/-- Shared 4th-element insertion tail `B154..B157 → B171` for `sort4`. -/
private theorem wpNb_B154_ins4 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first : BitVec 64} {a b c v4 : BitVec 64} {orig : List (BitVec 64)}
    (hab : a ≤ b) (hbc : b ≤ c) (hPerm : [a, b, c, v4].Perm orig)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm orig → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes [a, b, c, v4]) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 154
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 4)), .int .w64 c] := by
  prog_enter; prog_pure_n 2
  refine wpNbOps_load_u64 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases h4C : c.ule v4 with
  | true =>
    have hc4 : c ≤ v4 := (nb_bv64_ule_iff_le c v4).mp h4C
    refine nb_entails_ite_true rfl ?_
    exact wpNb_B171 (hPost [a, b, c, v4] hPerm (nb_pw4 hab hbc hc4))
  | false =>
    have h4c : v4 < c := (nb_bv64_ule_false_iff_lt c v4).mp h4C
    refine nb_entails_ite_false rfl ?_
    -- B155
    prog_enter; prog_pure_n 2
    refine wpNbOps_store_u64 (i := 2) (v := v4) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_pure_n 2
    refine wpNbOps_store_u64 (i := 3) (v := c) (by simp [envGet, Val.as64]; try bv_omega)
      (by simp [envGet]) (by simp) (by simp) ?_
    dsimp only [List.set]
    prog_pure_n 2
    refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
    prog_pure_n 2
    refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]; try bv_omega) (by simp) ?_
    prog_steps_block
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    cases h4B : b.ule v4 with
    | true =>
      have hb4 : b ≤ v4 := (nb_bv64_ule_iff_le b v4).mp h4B
      refine nb_entails_ite_true rfl ?_
      exact wpNb_B171 (hPost [a, b, v4, c]
        ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
        (nb_pw4 hab hb4 (BitVec.le_of_lt h4c)))
    | false =>
      have h4b : v4 < b := (nb_bv64_ule_false_iff_lt b v4).mp h4B
      refine nb_entails_ite_false rfl ?_
      -- B156
      prog_enter
      refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 1) (v := v4) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      simp only [List.getElem_cons_zero]
      cases h4A : a.ule v4 with
      | true =>
        have ha4 : a ≤ v4 := (nb_bv64_ule_iff_le a v4).mp h4A
        refine nb_entails_ite_true rfl ?_
        exact wpNb_B171 (hPost [a, v4, b, c]
          ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
          (nb_pw4 ha4 (BitVec.le_of_lt h4b) hbc))
      | false =>
        have h4a : v4 < a := (nb_bv64_ule_false_iff_lt a v4).mp h4A
        refine nb_entails_ite_false rfl ?_
        -- B157
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := v4) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        dsimp only [List.set]
        exact hPost [v4, a, b, c]
          ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
          (nb_pw4 (BitVec.le_of_lt h4a) hab hbc)

theorem wpNb_B112_sort4 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)}
    (hLen : xs.length = 4) (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 112 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨v4, _ | _⟩⟩⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases hBA : a.ule b with
  | true =>
    have hab : a ≤ b := (nb_bv64_ule_iff_le a b).mp hBA
    refine nb_entails_ite_true rfl ?_
    -- B134
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B153 -> B154
      prog_enter; prog_steps_block
      exact wpNb_B154_ins4 hab hbc (List.Perm.refl _) hPost
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B135
      prog_enter; prog_pure_n 8
      refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        exact wpNb_B154_ins4 hac (BitVec.le_of_lt hcb)
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B136 -> B154
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_term; prog_term
        dsimp only [List.set]
        exact wpNb_B154_ins4 (BitVec.le_of_lt hca) hab
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
  | false =>
    have hba : b < a := (nb_bv64_ule_false_iff_lt a b).mp hBA
    refine nb_entails_ite_false rfl ?_
    -- B113
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B150
      prog_enter; prog_pure_n 6
      refine wpNbOps_store_u64 (i := 0) (v := b) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        -- B153 -> B154
        prog_enter; prog_steps_block
        exact wpNb_B154_ins4 (BitVec.le_of_lt hba) hac
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B151 -> B152 -> B154
        prog_enter; prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        refine wpNbOps_store_u64 (i := 2) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_term; prog_term
        dsimp only [List.set]
        exact wpNb_B154_ins4 hbc (BitVec.le_of_lt hca)
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B114 -> B152 -> B154
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := 2) (v := a) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_term; prog_term
      dsimp only [List.set]
      exact wpNb_B154_ins4 (BitVec.le_of_lt hcb) (BitVec.le_of_lt hba)
        (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost

/-! ## 4. `sort5` (`B104..B106, B128..B130, B144..B147, B158..B170 → B171`) -/

/-- Shared 5th-element insertion tail `B166..B170 → B171` for `sort5`. -/
private theorem wpNb_B166_ins5 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first : BitVec 64} {a b c v4 v5 : BitVec 64} {orig : List (BitVec 64)}
    (hab : a ≤ b) (hbc : b ≤ c) (hc4 : c ≤ v4) (hPerm : [a, b, c, v4, v5].Perm orig)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm orig → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes [a, b, c, v4, v5]) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 166
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 5)), .int .w64 v4] := by
  prog_enter; prog_pure_n 2
  refine wpNbOps_load_u64 (i := 4) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases h54 : v4.ule v5 with
  | true =>
    have h45 : v4 ≤ v5 := (nb_bv64_ule_iff_le v4 v5).mp h54
    refine nb_entails_ite_true rfl ?_
    exact wpNb_B171 (hPost [a, b, c, v4, v5] hPerm (nb_pw5 hab hbc hc4 h45))
  | false =>
    have h5lt4 : v5 < v4 := (nb_bv64_ule_false_iff_lt v4 v5).mp h54
    refine nb_entails_ite_false rfl ?_
    -- B167
    prog_enter; prog_pure_n 2
    refine wpNbOps_store_u64 (i := 3) (v := v5) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_pure_n 2
    refine wpNbOps_store_u64 (i := 4) (v := v4) (by simp [envGet, Val.as64]; try bv_omega)
      (by simp [envGet]) (by simp) (by simp) ?_
    dsimp only [List.set]
    prog_pure_n 2
    refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
    prog_pure_n 2
    refine wpNbOps_load_u64 (i := 3) (by simp [envGet, Val.as64]; try bv_omega) (by simp) ?_
    prog_steps_block
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    cases h5C : c.ule v5 with
    | true =>
      have hc5 : c ≤ v5 := (nb_bv64_ule_iff_le c v5).mp h5C
      refine nb_entails_ite_true rfl ?_
      exact wpNb_B171 (hPost [a, b, c, v5, v4]
        ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
        (nb_pw5 hab hbc hc5 (BitVec.le_of_lt h5lt4)))
    | false =>
      have h5c : v5 < c := (nb_bv64_ule_false_iff_lt c v5).mp h5C
      refine nb_entails_ite_false rfl ?_
      -- B168
      prog_enter; prog_pure_n 2
      refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := v5) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 3) (v := c) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      cases h5B : b.ule v5 with
      | true =>
        have hb5 : b ≤ v5 := (nb_bv64_ule_iff_le b v5).mp h5B
        refine nb_entails_ite_true rfl ?_
        exact wpNb_B171 (hPost [a, b, v5, c, v4]
          ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
          (nb_pw5 hab hb5 (BitVec.le_of_lt h5c) hc4))
      | false =>
        have h5b : v5 < b := (nb_bv64_ule_false_iff_lt b v5).mp h5B
        refine nb_entails_ite_false rfl ?_
        -- B169
        prog_enter
        refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := v5) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64]; try bv_omega)
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        dsimp only [List.set]
        simp only [List.getElem_cons_zero]
        cases h5A : a.ule v5 with
        | true =>
          have ha5 : a ≤ v5 := (nb_bv64_ule_iff_le a v5).mp h5A
          refine nb_entails_ite_true rfl ?_
          exact wpNb_B171 (hPost [a, v5, b, c, v4]
            ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
            (nb_pw5 ha5 (BitVec.le_of_lt h5b) hbc hc4))
        | false =>
          have h5a : v5 < a := (nb_bv64_ule_false_iff_lt a v5).mp h5A
          refine nb_entails_ite_false rfl ?_
          -- B170
          prog_enter
          refine wpNbOps_store_u64 (i := 0) (v := v5) (by simp [envGet, Val.as64])
            (by simp [envGet]) (by simp) (by simp) ?_
          prog_pure_n 2
          refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
            (by simp [envGet]) (by simp) (by simp) ?_
          prog_steps_block
          dsimp only [List.set]
          exact hPost [v5, a, b, c, v4]
            ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm)
            (nb_pw5 (BitVec.le_of_lt h5a) hab hbc hc4)

/-- Shared 4th+5th element insertion `B161..B165 → B166` for `sort5`. -/
private theorem wpNb_B161_ins45 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first : BitVec 64} {a b c v4 v5 : BitVec 64} {orig : List (BitVec 64)}
    (hab : a ≤ b) (hbc : b ≤ c) (hPerm : [a, b, c, v4, v5].Perm orig)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm orig → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes [a, b, c, v4, v5]) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 161
        [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 5)),
         .int .w64 a, .int .w64 c, .int .w64 b] := by
  prog_enter; prog_pure_n 2
  refine wpNbOps_load_u64 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases h4C : c.ule v4 with
  | true =>
    have hc4 : c ≤ v4 := (nb_bv64_ule_iff_le c v4).mp h4C
    refine nb_entails_ite_true rfl ?_
    -- B165 -> B166
    prog_enter; prog_steps_block
    exact wpNb_B166_ins5 hab hbc hc4 hPerm hPost
  | false =>
    have h4c : v4 < c := (nb_bv64_ule_false_iff_lt c v4).mp h4C
    refine nb_entails_ite_false rfl ?_
    -- B162
    prog_enter; prog_pure_n 8
    refine wpNbOps_store_u64 (i := 2) (v := v4) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_pure_n 2
    refine wpNbOps_store_u64 (i := 3) (v := c) (by simp [envGet, Val.as64]; try bv_omega)
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_steps_block
    dsimp only [List.set]
    cases h4B : b.ule v4 with
    | true =>
      have hb4 : b ≤ v4 := (nb_bv64_ule_iff_le b v4).mp h4B
      refine nb_entails_ite_true rfl ?_
      exact wpNb_B166_ins5 hab hb4 (BitVec.le_of_lt h4c)
        ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm) hPost
    | false =>
      have h4b : v4 < b := (nb_bv64_ule_false_iff_lt b v4).mp h4B
      refine nb_entails_ite_false rfl ?_
      -- B163
      prog_enter; prog_pure_n 8
      refine wpNbOps_store_u64 (i := 1) (v := v4) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      cases h4A : a.ule v4 with
      | true =>
        have ha4 : a ≤ v4 := (nb_bv64_ule_iff_le a v4).mp h4A
        refine nb_entails_ite_true rfl ?_
        exact wpNb_B166_ins5 ha4 (BitVec.le_of_lt h4b) hbc
          ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm) hPost
      | false =>
        have h4a : v4 < a := (nb_bv64_ule_false_iff_lt a v4).mp h4A
        refine nb_entails_ite_false rfl ?_
        -- B164 -> B166
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := v4) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_term; prog_term
        dsimp only [List.set]
        exact wpNb_B166_ins5 (BitVec.le_of_lt h4a) hab hbc
          ((nb_perm_of_count fun z => by simp [List.count_cons]; omega).trans hPerm) hPost

theorem wpNb_B104_sort5 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)}
    (hLen : xs.length = 5) (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 104 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  cases hBA : a.ule b with
  | true =>
    have hab : a ≤ b := (nb_bv64_ule_iff_le a b).mp hBA
    refine nb_entails_ite_true rfl ?_
    -- B128
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B147 -> B160 -> B161
      prog_enter; prog_steps_block
      prog_enter; prog_steps_block
      exact wpNb_B161_ins45 hab hbc (List.Perm.refl _) hPost
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B129
      prog_enter; prog_pure_n 8
      refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64]; try bv_omega)
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        -- B158 -> B161
        prog_enter; prog_steps_block
        exact wpNb_B161_ins45 hac (BitVec.le_of_lt hcb)
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B130 -> B161
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_pure_n 2
        refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        dsimp only [List.set]
        exact wpNb_B161_ins45 (BitVec.le_of_lt hca) hab
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
  | false =>
    have hba : b < a := (nb_bv64_ule_false_iff_lt a b).mp hBA
    refine nb_entails_ite_false rfl ?_
    -- B105
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B144
      prog_enter; prog_pure_n 6
      refine wpNbOps_store_u64 (i := 0) (v := b) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_pure_n 2
      refine wpNbOps_store_u64 (i := 1) (v := a) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      dsimp only [List.set]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        -- B159 -> B160 -> B161
        prog_enter; prog_steps_block
        prog_enter; prog_steps_block
        exact wpNb_B161_ins45 (BitVec.le_of_lt hba) hac
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B145 -> B146 -> B161
        prog_enter; prog_pure_n 6
        refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_steps_block
        refine wpNbOps_store_u64 (i := 2) (v := a) (by simp [envGet, Val.as64])
          (by simp [envGet]) (by simp) (by simp) ?_
        prog_term; prog_term
        dsimp only [List.set]
        exact wpNb_B161_ins45 hbc (BitVec.le_of_lt hca)
          (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B106 -> B146 -> B161
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_steps_block
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := 2) (v := a) (by simp [envGet, Val.as64])
        (by simp [envGet]) (by simp) (by simp) ?_
      prog_term; prog_term
      dsimp only [List.set]
      exact wpNb_B161_ins45 (BitVec.le_of_lt hcb) (BitVec.le_of_lt hba)
        (nb_perm_of_count fun z => by simp [List.count_cons]; omega) hPost

end VerifiedLibraries.Libcxx.SortU64

end
