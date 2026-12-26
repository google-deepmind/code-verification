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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndIntrosortCommon
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp

/-!
# Small-Array, Inline Insertion-Sort, & Heapsort Fallback Proofs for `Pod16Ind` `__introsort`

Verifies all base-case subgraphs of `stdIntrosortPod16Ind_l2`:
- `wpIntro_B73_sort2`: `n = 2` (`B73`–`B74` → `B103`)
- `wpIntro_B69_sort3`: `n = 3` (`B69`–`B71`, `B91`–`B93`, `B101`–`B102` → `B103`)
- `wpIntro_B75_sort4`: `n = 4` (`B75` tail call to `__sort4` with alloca reclamation)
- `wpIntro_B72_sort5`: `n = 5` (`B72` tail call to `__sort5` with alloca reclamation)
- `wpIntro_B76_insSort`: `6 ≤ n ≤ 23` guarded (`leftmost = true`, `B77`–`B86`) and unguarded
  (`leftmost = false`, `B94`–`B100`) inline insertion sort
- `wpIntro_B87_heapsort`: `n ≥ 24, depth = 0` (`B87`–`B89` `sift_down` loop + `B90` tail call to
  `__sort_heap` with alloca reclamation).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp

/-! ## 1. Local Pure Helpers -/

private theorem sortedBy_triple_sm {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    {a b c : Pod16} (h01 : lt b a = false) (h12 : lt c b = false) :
    SortedBy lt [a, b, c] :=
  sortedBy_of_adjacent hord fun i hi => by
    match i with
    | 0 => exact h01
    | 1 => exact h12
    | _ + 2 => simp at hi; omega

private theorem bv64_w32_zext_or0_and1_zero {r0 : BitVec 64} {b : Bool}
    (hr : r0.getLsbD 0 = b) :
    ((BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 r0) &&& 1#64) == 0#64) = !b := by
  apply bv64_and1_eq_zero_iff
  rw [bv64_zext_or0_trunc32_getLsbD0, hr]

private theorem bv64_fp_sub16 (ab : AllocaId → BitVec 64) :
    ab 0 + 96#64 + 0xfffffffffffffff0#64 = ab 0 + 80#64 := by
  bv_omega

private theorem bv64_first_add_16_eq_idx1 (first : BitVec 64) :
    first + 16#64 = first + BitVec.ofNat 64 (16 * 1) := by bv_omega

private theorem bv64_first_add_24_eq_idx1_hi (first : BitVec 64) :
    first + 24#64 = first + BitVec.ofNat 64 (16 * 1) + 8#64 := by bv_omega

private theorem bv64_first_add_32_eq_idx2 (first : BitVec 64) :
    first + 32#64 = first + BitVec.ofNat 64 (16 * 2) := by bv_omega

private theorem bv64_first_add_0 (first : BitVec 64) :
    first = first + BitVec.ofNat 64 (16 * 0) := by bv_omega

private theorem bv64_first_add_8_eq_idx0_hi (first : BitVec 64) :
    first + 8#64 = first + BitVec.ofNat 64 (16 * 0) + 8#64 := by bv_omega

private theorem bv64_add_16_sub16_eq_self (p : BitVec 64) :
    p + 16#64 + 0xfffffffffffffff0#64 = p := by bv_omega

private theorem bv64_add_16_mul_add24 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 24#64 = base + BitVec.ofNat 64 (16 * (i + 1)) + 8#64 := by
  rw [show 16 * (i + 1) = 16 * i + 16 by omega]; bv_omega

private theorem bv64_sub16_eq_neg16 (p : BitVec 64) :
    p + 0xfffffffffffffff0#64 = p - 16#64 := by bv_omega

private theorem bv64_sub32_eq_sub16_sub16 (first : BitVec 64) :
    first + 16#64 + 0xffffffffffffffe0#64 = first - 16#64 := by bv_omega

/-! ## 2. `n = 2` (`B73`–`B74`) -/

/-- `B73` (`n = 2`): compares `xs[1] < xs[0]` and conditionally swaps them via `B74`. -/
theorem wpIntro_B73_sort2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLen : xs.length = 2)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        IntroAlloca ab (last - 16#64) ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      IntroAlloca ab (last - 16#64) ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 73
        [.int .w64 compSlot, .int .w64 last, .int .w64 first, .int .w64 (ab 0 + 96#64)] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  all_goals try (simp at hLen)
  have hv0 : valid a0 := hValid a0 (by simp)
  have hv1 : valid a1 := hValid a1 (by simp)
  have hLastEq : last = first + 32#64 := by simp [hLast]
  have hLastM16 : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (16 * 1) := by
    rw [hLastEq]; bv_omega
  have hBound : 16 * [a0, a1].length ≤ 2 ^ 64 := by simp
  prog_enter
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := 1) (by simp) hBound (by simp [envGet, hLastM16]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 1) (by simp) hBound (by simp [envGet, hLastM16]) ?_
  refine wpIntroOps_load_pod16_lo (i := 0) (by simp) hBound (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 0) (by simp) hBound (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
  refine Entails.trans sep_pull2 ?_
  refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
  refine Entails.trans sep_pull3 ?_
  refine wpIntroOps_callInd_cmp hBase.indCmp (a := a1) (b := a0) (by simp [envGet])
    (by simp [envGetList, envGet]) hv1 hv0 fun r0 hr0 => ?_
  prog_pure_n 4
  prog_term; prog_term
  rw [bv64_and1_eq_zero_iff hr0]
  cases hc : lt a1 a0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact wpIntro_B103 (Entails.trans (by sep_perm)
      (hPost [a0, a1] (List.Perm.refl _) (sortedBy_two hc)))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- B74: swap xs[0] and xs[1] using Temp16 (ab 0 + 80)
    prog_enter
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_load_pod16_v128 (i := 0) (by simp) hBound (by simp [envGet]) ?_
    prog_pure_n 2
    rw [introAlloca_frame_temp16]
    refine Entails.trans sep_pull4 ?_
    rw [sepConj_assoc]
    refine wpIntroOps_store_temp16 (a := ab 0 + 80#64) (v := a0) ?_ ?_ ?_
    · simp [envGet]
    · simp [envGet]
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_load_pod16_v128 (i := 1) (by simp) hBound (by simp [envGet, hLastM16]) ?_
    refine wpIntroOps_store_pod16_v128 (i := 0) (v := a1) (by simp) hBound
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    refine Entails.trans sep_pull2 ?_
    refine wpIntroOps_load_temp16_release (a := ab 0 + 80#64) (v := a0)
      (by simp [envGet]) ?_
    refine Entails.trans sep_pull2 ?_
    refine wpIntroOps_store_pod16_v128 (i := 1) (v := a0) (by simp) (by simp)
      (by simp [envGet, hLastM16]) (by simp [envGet]) ?_
    prog_term; prog_term
    have hSet : (([a0, a1].set 0 a1).set 1 a0) = [a1, a0] := rfl
    rw [hSet]
    exact wpIntro_B103 (Entails.trans (by rw [introAlloca_frame_temp16]; sep_perm)
      (hPost [a1, a0] (List.Perm.swap a0 a1 []) (sortedBy_two (hord.asymm _ _ hc))))

/-! ## 3. `n = 3` (`B69`–`B71`, `B91`–`B93`, `B101`–`B102`) -/

/-- `B69` (`n = 3`): inlined `__sort3` on `[a0, a1, a2]`. -/
theorem wpIntro_B69_sort3
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLen : xs.length = 3)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        IntroAlloca ab (last - 16#64) ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      IntroAlloca ab (last - 16#64) ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 69
        [.int .w64 compSlot, .int .w64 last, .int .w64 first, .int .w64 (ab 0 + 96#64)] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  all_goals try (simp at hLen)
  have hv0 : valid a0 := hValid a0 (by simp)
  have hv1 : valid a1 := hValid a1 (by simp)
  have hv2 : valid a2 := hValid a2 (by simp)
  have hLastEq : last = first + 48#64 := by simp [hLast]
  have hIdx1 : first + 16#64 = first + BitVec.ofNat 64 (16 * 1) := by bv_omega
  have hIdx1Hi : first + 24#64 = first + BitVec.ofNat 64 (16 * 1) + 8#64 := by bv_omega
  have hIdx2 : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (16 * 2) := by
    rw [hLastEq]; bv_omega
  have hBound : 16 * [a0, a1, a2].length ≤ 2 ^ 64 := by simp
  -- B69: cmp1 = lt a1 a0, cmp2 = lt a2 a1
  prog_enter
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := 0) (by simp) hBound (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 0) (by simp) hBound (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
  refine Entails.trans sep_pull2 ?_
  refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
  prog_pure_n 2
  refine Entails.trans sep_pull2 ?_
  refine wpIntroOps_load_pod16_lo (i := 1) (by simp) hBound (by simp [envGet, hIdx1]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 1) (by simp) hBound (by simp [envGet, hIdx1Hi]) ?_
  refine Entails.trans sep_pull3 ?_
  refine wpIntroOps_callInd_cmp hBase.indCmp (a := a1) (b := a0) (by simp [envGet])
    (by simp [envGetList, envGet]) hv1 hv0 fun r01 hr01 => ?_
  prog_pure_n 2
  refine Entails.trans sep_pull3 ?_
  refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
  refine Entails.trans sep_pull3 ?_
  refine wpIntroOps_load_pod16_lo (i := 1) (by simp) hBound (by simp [envGet, hIdx1]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_lo (i := 2) (by simp) hBound (by simp [envGet, hIdx2]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 2) (by simp) hBound (by simp [envGet, hIdx2]) ?_
  prog_pure_n 2
  refine wpIntroOps_load_pod16_hi (i := 1) (by simp) hBound (by simp [envGet, hIdx1Hi]) ?_
  prog_pure_n 6
  refine Entails.trans sep_pull3 ?_
  refine wpIntroOps_callInd_cmp hBase.indCmp (a := a2) (b := a1) (by simp [envGet])
    (by simp [envGetList, envGet]) hv2 hv1 fun r12 hr12 => ?_
  prog_pure_n 4
  prog_term; prog_term
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 r01) &&& 1#64 == 0#64) = !lt a1 a0 by
    have h0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 r01)).getLsbD 0 = lt a1 a0 := by
      simpa using hr01
    exact bv64_and1_eq_zero_iff h0]
  cases hc01 : lt a1 a0 with
  | false =>
    -- B91: a0 ≤ a1; test lt a2 a1
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases hc12 : lt a2 a1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact wpIntro_B103 (Entails.trans (by sep_perm)
        (hPost [a0, a1, a2] (List.Perm.refl _) (sortedBy_triple_sm hord hc01 hc12)))
    | true =>
      -- B92: swap (1, 2) -> [a0, a2, a1], then cmp(a2, a0)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_pod16_v128 (i := 2) (by simp) hBound (by simp [envGet, hIdx2]) ?_
      refine wpIntroOps_load_pod16_v128 (i := 1) (by simp) hBound (by simp [envGet, hIdx1]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 1) (v := a2) (by simp) hBound (by simp [envGet, hIdx1])
        (by simp [envGet]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 2) (v := a1) (by simp) (by simp) (by simp [envGet, hIdx2])
        (by simp [envGet]) ?_
      have hS1 : (([a0, a1, a2].set 1 a2).set 2 a1) = [a0, a2, a1] := rfl
      rw [hS1]
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := 1) (by simp) (by simp) (by simp [envGet, hIdx1]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 1) (by simp) (by simp) (by simp [envGet, hIdx1Hi]) ?_
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_pod16_lo (i := 0) (by simp) (by simp) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 0) (by simp) (by simp) (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) ?_
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_callInd_cmp hBase.indCmp (a := a2) (b := a0) (by simp [envGet])
        (by simp [envGetList, envGet]) hv2 hv0 fun r02 hr02 => ?_
      prog_pure_n 4
      prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr02]
      have hP1 : [a0, a2, a1].Perm [a0, a1, a2] := List.Perm.cons a0 (List.Perm.swap a1 a2 [])
      cases hc02 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact wpIntro_B103 (Entails.trans (by sep_perm)
          (hPost [a0, a2, a1] hP1 (sortedBy_triple_sm hord hc02 (hord.asymm _ _ hc12))))
      | true =>
        -- B93: swap (0, 1) -> [a2, a0, a1]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine Entails.trans sep_pull2 ?_
        refine wpIntroOps_load_pod16_v128 (i := 0) (by simp) (by simp) (by simp [envGet]) ?_
        refine wpIntroOps_load_pod16_v128 (i := 1) (by simp) (by simp) (by simp [envGet, hIdx1]) ?_
        prog_pure_n 2
        rw [introAlloca_frame_temp16]
        refine Entails.trans sep_pull4 ?_
        rw [sepConj_assoc]
        refine wpIntroOps_store_temp16 (a := ab 0 + 80#64) (v := a0) ?_ ?_ ?_
        · simp [envGet]
        · simp [envGet]
        refine Entails.trans sep_pull3 ?_
        refine wpIntroOps_store_pod16_v128 (i := 0) (v := a2) (by simp) (by simp)
          (by simp [envGet]) (by simp [envGet]) ?_
        prog_pure_n 2
        refine Entails.trans sep_pull2 ?_
        refine wpIntroOps_load_temp16_release (a := ab 0 + 80#64) (v := a0)
          (by simp [envGet]) ?_
        refine Entails.trans sep_pull2 ?_
        refine wpIntroOps_store_pod16_v128 (i := 1) (v := a0) (by simp) (by simp)
          (by simp [envGet, hIdx1]) (by simp [envGet]) ?_
        prog_term; prog_term
        have hS2 : (([a0, a2, a1].set 0 a2).set 1 a0) = [a2, a0, a1] := rfl
        rw [hS2]
        have hP2 : [a2, a0, a1].Perm [a0, a1, a2] := (List.Perm.swap a0 a2 [a1]).trans hP1
        exact wpIntro_B103 (Entails.trans (by rw [introAlloca_frame_temp16]; sep_perm)
          (hPost [a2, a0, a1] hP2 (sortedBy_triple_sm hord (hord.asymm _ _ hc02) hc01)))
  | true =>
    -- B70: a1 < a0; test lt a2 a1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr12]
    cases hc12 : lt a2 a1 with
    | false =>
      -- B101: swap (0, 1) -> [a1, a0, a2], then cmp(a2, a0)
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_pod16_v128 (i := 0) (by simp) hBound (by simp [envGet]) ?_
      refine wpIntroOps_load_pod16_v128 (i := 1) (by simp) hBound (by simp [envGet, hIdx1]) ?_
      prog_pure_n 2
      rw [introAlloca_frame_temp16]
      refine Entails.trans sep_pull4 ?_
      rw [sepConj_assoc]
      refine wpIntroOps_store_temp16 (a := ab 0 + 80#64) (v := a0) ?_ ?_ ?_
      · simp [envGet]
      · simp [envGet]
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_store_pod16_v128 (i := 0) (v := a1) (by simp) hBound
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_temp16_release (a := ab 0 + 80#64) (v := a0)
        (by simp [envGet]) ?_
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_store_pod16_v128 (i := 1) (v := a0) (by simp) (by simp)
        (by simp [envGet, hIdx1]) (by simp [envGet]) ?_
      have hS1 : (([a0, a1, a2].set 0 a1).set 1 a0) = [a1, a0, a2] := rfl
      rw [hS1]
      prog_pure_n 2
      refine wpIntroOps_load_pod16_lo (i := 2) (by simp) (by simp) (by simp [envGet, hIdx2]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 2) (by simp) (by simp) (by simp [envGet, hIdx2]) ?_
      refine Entails.trans sep_pull5 ?_
      refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
      prog_pure_n 2
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_pod16_lo (i := 1) (by simp) (by simp) (by simp [envGet, hIdx1]) ?_
      prog_pure_n 2
      refine wpIntroOps_load_pod16_hi (i := 1) (by simp) (by simp) (by simp [envGet, hIdx1Hi]) ?_
      refine Entails.trans sep_pull5 ?_
      refine wpIntroOps_callInd_cmp hBase.indCmp (a := a2) (b := a0) (by simp [envGet])
        (by simp [envGetList, envGet]) hv2 hv0 fun r02 hr02 => ?_
      prog_pure_n 4
      prog_term; prog_term
      rw [bv64_and1_eq_zero_iff hr02]
      have hP1 : [a1, a0, a2].Perm [a0, a1, a2] := List.Perm.swap a0 a1 [a2]
      cases hc02 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact wpIntro_B103 (Entails.trans (by rw [introAlloca_frame_temp16]; sep_perm)
          (hPost [a1, a0, a2] hP1 (sortedBy_triple_sm hord (hord.asymm _ _ hc01) hc02)))
      | true =>
        -- B102: swap (1, 2) -> [a1, a2, a0]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine Entails.trans sep_pull2 ?_
        refine wpIntroOps_load_pod16_v128 (i := 2) (by simp) (by simp) (by simp [envGet, hIdx2]) ?_
        refine wpIntroOps_load_pod16_v128 (i := 1) (by simp) (by simp) (by simp [envGet, hIdx1]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 1) (v := a2) (by simp) (by simp)
          (by simp [envGet, hIdx1]) (by simp [envGet]) ?_
        refine wpIntroOps_store_pod16_v128 (i := 2) (v := a0) (by simp) (by simp)
          (by simp [envGet, hIdx2]) (by simp [envGet]) ?_
        prog_term; prog_term
        have hS2 : (([a1, a0, a2].set 1 a2).set 2 a0) = [a1, a2, a0] := rfl
        rw [hS2]
        have hP2 : [a1, a2, a0].Perm [a0, a1, a2] :=
          (List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans hP1
        exact wpIntro_B103 (Entails.trans (by rw [introAlloca_frame_temp16]; sep_perm)
          (hPost [a1, a2, a0] hP2 (sortedBy_triple_sm hord hc12 (hord.asymm _ _ hc02))))
    | true =>
      -- B71: a2 < a1 < a0; swap (0, 2) -> [a2, a1, a0]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_pod16_v128 (i := 0) (by simp) hBound (by simp [envGet]) ?_
      prog_pure_n 2
      rw [introAlloca_frame_temp16]
      refine Entails.trans sep_pull4 ?_
      rw [sepConj_assoc]
      refine wpIntroOps_store_temp16 (a := ab 0 + 80#64) (v := a0) ?_ ?_ ?_
      · simp [envGet]
      · simp [envGet]
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_load_pod16_v128 (i := 2) (by simp) hBound (by simp [envGet, hIdx2]) ?_
      refine wpIntroOps_store_pod16_v128 (i := 0) (v := a2) (by simp) hBound
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_load_temp16_release (a := ab 0 + 80#64) (v := a0)
        (by simp [envGet]) ?_
      refine Entails.trans sep_pull2 ?_
      refine wpIntroOps_store_pod16_v128 (i := 2) (v := a0) (by simp) (by simp)
        (by simp [envGet, hIdx2]) (by simp [envGet]) ?_
      prog_term; prog_term
      have hS1 : (([a0, a1, a2].set 0 a2).set 2 a0) = [a2, a1, a0] := rfl
      rw [hS1]
      have hP1 : [a2, a1, a0].Perm [a0, a1, a2] := by
        calc [a2, a1, a0].Perm [a1, a2, a0] := List.Perm.swap a1 a2 [a0]
          _ |>.Perm [a1, a0, a2] := List.Perm.cons a1 (List.Perm.swap a0 a2 [])
          _ |>.Perm [a0, a1, a2] := List.Perm.swap a0 a1 [a2]
      exact wpIntro_B103 (Entails.trans (by rw [introAlloca_frame_temp16]; sep_perm)
        (hPost [a2, a1, a0] hP1
          (sortedBy_triple_sm hord (hord.asymm _ _ hc12) (hord.asymm _ _ hc01))))

/-! ## 4. `n = 4` (`B75` tailCall `__sort4`) & `n = 5` (`B72` tailCall `__sort5`) -/

/-- `B75` (`n = 4`): loads `last - 16` from `[ab 0 + 8]`, reclaims local alloca, and tail-calls `__sort4`. -/
theorem wpIntro_B75_sort4
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLen : xs.length = 4)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        tailPost []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      IntroAlloca ab (last - 16#64) ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 75 [.int .w64 compSlot, .int .w64 first] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hLen)
  have hLastM16 : last - 16#64 = first + 48#64 := by rw [hLast]; simp; bv_omega
  prog_enter
  prog_pure_n 9
  rw [introAlloca_frame_lastSlot]
  refine Entails.trans sep_pull4 ?_
  rw [sepConj_assoc]
  refine wpIntroOps_load_u64 (a := ab 0 + 8#64) (dq := .full) (v := last - 16#64) ?_ ?_
  · simp [envGet]
  prog_term
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
      (V4CallSpec.ofCallSpecExact 4 5 0
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack)))
    (F := F) (hBase.sort4 a0 a1 a2 a3) ?_ ?_
  · simp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort4Pod16IndSpec, CallSpec.fn5_void, envGetList, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList,
      List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hLastM16, ptsTo_pod16List_four]
    have hV : valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp), hValid a3 (by simp)⟩
    refine Entails.trans (Q := (IntroAlloca ab (last - 16#64) ∗
        (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
          ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ∗ F)
      (by rw [introAlloca_frame_lastSlot, hLastM16]; sep_perm) ?_
    exact sepConj_mono_left F (sepConj_mono (allocaRes_of_introAlloca ab (last - 16#64))
      (pure_sepConj_intro_left hV (Entails.refl _)))
  · intro retVals
    dsimp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort4Pod16IndSpec, CallSpec.fn5_void, envGetList, envGet, matchGprList, List.map,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
    cases retVals with
    | cons _ _ =>
      dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
      dsimp only [matchGprList]
      rw [hLastM16]
      refine sepExists_sepConj_elim_left fun b0 => ?_
      refine sepExists_sepConj_elim_left fun b1 => ?_
      refine sepExists_sepConj_elim_left fun b2 => ?_
      refine sepExists_sepConj_elim_left fun b3 => ?_
      refine Entails.trans
        (Q := ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy lt [b0, b1, b2, b3]⌝ ∗
          (ptsTo first .full (pod16ListBytes [b0, b1, b2, b3]) ∗
            ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F)) ?_ ?_
      · rw [ptsTo_pod16List_four]; sep_perm
      · refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
        exact hTail [b0, b1, b2, b3] hP hS

/-- `B72` (`n = 5`): loads `last - 16` from `[ab 0 + 8]`, reclaims local alloca, and tail-calls `__sort5`. -/
theorem wpIntro_B72_sort5
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLen : xs.length = 5)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        tailPost []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      IntroAlloca ab (last - 16#64) ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 72 [.int .w64 compSlot, .int .w64 first] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp at hLen)
  have hLastM16 : last - 16#64 = first + 64#64 := by rw [hLast]; simp; bv_omega
  prog_enter
  prog_pure_n 11
  rw [introAlloca_frame_lastSlot]
  refine Entails.trans sep_pull4 ?_
  rw [sepConj_assoc]
  refine wpIntroOps_load_u64 (a := ab 0 + 8#64) (dq := .full) (v := last - 16#64) ?_ ?_
  · simp [envGet]
  prog_term
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
      (V4CallSpec.ofCallSpecExact 5 6 0
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)))
    (F := F) (hBase.sort5 a0 a1 a2 a3 a4) ?_ ?_
  · simp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort5Pod16IndSpec, CallSpec.fn6_void, envGetList, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList,
      List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hLastM16, ptsTo_pod16List_five]
    have hV : valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3 ∧ valid a4 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp),
        hValid a3 (by simp), hValid a4 (by simp)⟩
    refine Entails.trans (Q := (IntroAlloca ab (last - 16#64) ∗
        (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
          ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
          ptsTo (first + 64#64) .full (pod16Bytes a4) ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ∗ F)
      (by rw [introAlloca_frame_lastSlot, hLastM16]; sep_perm) ?_
    exact sepConj_mono_left F (sepConj_mono (allocaRes_of_introAlloca ab (last - 16#64))
      (pure_sepConj_intro_left hV (Entails.refl _)))
  · intro retVals
    dsimp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort5Pod16IndSpec, CallSpec.fn6_void, envGetList, envGet, matchGprList, List.map,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
    cases retVals with
    | cons _ _ =>
      dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
      dsimp only [matchGprList]
      rw [hLastM16]
      refine sepExists_sepConj_elim_left fun b0 => ?_
      refine sepExists_sepConj_elim_left fun b1 => ?_
      refine sepExists_sepConj_elim_left fun b2 => ?_
      refine sepExists_sepConj_elim_left fun b3 => ?_
      refine sepExists_sepConj_elim_left fun b4 => ?_
      refine Entails.trans
        (Q := ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧ SortedBy lt [b0, b1, b2, b3, b4]⌝ ∗
          (ptsTo first .full (pod16ListBytes [b0, b1, b2, b3, b4]) ∗
            ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F)) ?_ ?_
      · rw [ptsTo_pod16List_five]; sep_perm
      · refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
        exact hTail [b0, b1, b2, b3, b4] hP hS

/-! ## 5. Inline Insertion Sort (`6 ≤ n ≤ 23`, Guarded `B77`–`B86` & Unguarded `B94`–`B100`) -/

/-- Guarded inner hole-shift loop (`B84`–`B86` → `B79`/`B80` → `B81`): shifts elements right while
    `hole > 0` and `lt v cur[hole - 1] = true`, then deposits `v` into the hole. -/
private theorem wpIntro_B84_guarded_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {orig : List Pod16} {first last compSlot : BitVec 64} {i : Nat} {v : Pod16} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, valid x)
    (hvValid : valid v)
    (hCont : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted lt ys (i + 1) →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 81
          [.int .w64 compSlot, .int .w64 last, .int .w64 first,
           .int .w64 (BitVec.ofNat 64 (16 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))]) :
    ∀ (j : Nat) (cur : List Pod16),
      1 ≤ i → (hiLen : i < orig.length) → (hjLe : j + 1 ≤ i) →
      (hinv : InsHoleInv lt orig cur i (j + 1) v) →
      lt v (cur[j]'(by have := hinv.1; omega)) = true →
      (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 84
          [.int .w64 compSlot, .int .w64 last, .int .w64 v.2, .int .w64 first,
           .int .w64 (BitVec.ofNat 64 (16 * j)), .int .w64 v.1,
           .int .w64 (BitVec.ofNat 64 (16 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  intro j
  induction j with
  | zero =>
    intro cur hi1 hiLen _ hinv hlt0
    have hLenCur : cur.length = orig.length := hinv.1
    have hBndCur : 16 * cur.length ≤ 2 ^ 64 := by omega
    have hInvShift := insHoleInv_step_shift hinv hlt0
    have ⟨hPermFin, hPrefFin⟩ := insHoleInv_finish_zero hord hInvShift
    -- B84: shift cur[0] -> cur[1], offset = 0 -> branch to B79 -> B80 (write v at 0) -> B81
    prog_enter
    prog_pure_n 1
    refine wpIntroOps_load_pod16_v128 (i := 0) (by omega) hBndCur (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpIntroOps_store_pod16_v128 (i := 1) (v := cur[0]'(by omega)) (by omega) hBndCur
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    prog_term; prog_term
    -- B79 -> B80
    prog_enter; prog_pure_n 2; prog_term; prog_term
    prog_enter
    refine wpIntroOps_store_pod16_lo (i := 0) (lo' := v.1) (by simp; omega) (by simp; omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpIntroOps_store_pod16_hi (i := 0) (hi' := v.2) (by simp; omega) (by simp; omega)
      (by simp [envGet, bv64_first_add_8_eq_idx0_hi]) (by simp [envGet]) ?_
    prog_term; prog_term
    rw [list_set_lo_hi_eq (by simp; omega) v]
    exact hCont _ hPermFin hPrefFin
  | succ j' ih =>
    intro cur hi1 hiLen hjLe hinv hltJ
    have hLenCur : cur.length = orig.length := hinv.1
    have hBndCur : 16 * cur.length ≤ 2 ^ 64 := by omega
    have hInvShift := insHoleInv_step_shift hinv hltJ
    let cur1 := cur.set (j' + 2) (cur[j' + 1]'(by omega))
    have hLenCur1 : cur1.length = orig.length := by simp [cur1, hLenCur]
    have hBndCur1 : 16 * cur1.length ≤ 2 ^ 64 := by omega
    have hElemPrev : cur1[j']'(by omega) = cur[j']'(by omega) := by
      simp [cur1, List.getElem_set_ne (show j' + 2 ≠ j' by omega)]
    have hValPrev : valid (cur1[j']'(by omega)) := by
      have hMemSet : cur1[j']'(by omega) ∈ cur1.set (j' + 1) v := by
        have hEq : (cur1.set (j' + 1) v)[j']'(by simp; omega) = cur1[j']'(by omega) :=
          List.getElem_set_ne (by omega) _
        rw [← hEq]
        exact List.getElem_mem _
      exact hValidOrig _ (hInvShift.2.2.2.1.subset hMemSet)
    -- B84: shift cur[j'+1] -> cur[j'+2], offset = 16*(j'+1) ≠ 0 -> B85
    prog_enter
    prog_pure_n 1
    refine wpIntroOps_load_pod16_v128 (i := j' + 1) (by omega) hBndCur (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpIntroOps_store_pod16_v128 (i := j' + 2) (v := cur[j' + 1]'(by omega)) (by omega) hBndCur
      (by simp [envGet]; rw [show 16 * (j' + 2) = 16 * (j' + 1) + 16 by omega]; bv_omega)
      (by simp [envGet]) ?_
    prog_pure_n 2
    prog_term; prog_term
    have hNeZero : (BitVec.ofNat 64 (16 * (j' + 1)) == 0#64) = false := by
      change (BitVec.ofNat 64 (16 * (j' + 1)) == BitVec.ofNat 64 0) = false
      rw [bv64_len_eq (by omega) (by omega)]; simp
    rw [hNeZero]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- B85: compare lt v cur1[j']
    prog_enter
    prog_pure_n 2
    have hPrevAddr : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
        first + BitVec.ofNat 64 (16 * j') := by
      rw [show 16 * (j' + 1) = 16 * j' + 16 by omega]; bv_omega
    refine wpIntroOps_load_pod16_lo (i := j') (by simp; omega) (by simp; omega) (by simp [envGet, hPrevAddr]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_hi (i := j') (by simp; omega) (by simp; omega) (by simp [envGet, hPrevAddr]) ?_
    prog_pure_n 2
    refine Entails.trans sep_pull2 ?_
    refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
    prog_pure_n 2
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_callInd_cmp hBase.indCmp (a := v) (b := cur1[j']'(by omega))
      (by simp [envGet]) (by simp [envGetList, envGet, cur1]) hvValid hValPrev fun r0 hr0 => ?_
    prog_pure_n 6
    prog_term; prog_term
    rw [bv64_and1_ne_zero_iff hr0]
    have hSub16 : BitVec.ofNat 64 (16 * (j' + 1)) - 16#64 = BitVec.ofNat 64 (16 * j') := by
      rw [show 16 * (j' + 1) = 16 * j' + 16 by omega]; bv_omega
    cases hc : lt v (cur1[j']'(by omega)) with
    | true =>
      simp only [↓reduceIte, hSub16]
      exact Entails.trans (by sep_perm) (ih cur1 hi1 hiLen (by omega) hInvShift hc)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hSub16]
      -- B86 -> B80: store v at index j' + 1
      have ⟨hPermFin, hPrefFin⟩ := insHoleInv_finish_ge hord hInvShift hc
      prog_enter; prog_pure_n 3; prog_term; prog_term
      prog_enter
      have hDstAddr : first + BitVec.ofNat 64 (16 * j') + 16#64 =
          first + BitVec.ofNat 64 (16 * (j' + 1)) := by
        rw [show 16 * (j' + 1) = 16 * j' + 16 by omega]; bv_omega
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_store_pod16_lo (i := j' + 1) (lo' := v.1) (by rw [hLenCur1]; omega) hBndCur1 ?_ ?_ ?_
      · simp [envGet, hDstAddr]
      · simp [envGet]
      prog_pure_n 2
      refine wpIntroOps_store_pod16_hi (i := j' + 1) (hi' := v.2) (by simp []; omega)
        (by simp []; omega) ?_ ?_ ?_
      · simp [envGet]; rw [show 16 * (j' + 1) = 16 * j' + 16 by omega]; bv_omega
      · simp [envGet]
      prog_term; prog_term
      rw [list_set_lo_hi_eq (by rw [hLenCur1]; omega) v]
      exact Entails.trans (by sep_perm) (hCont _ hPermFin hPrefFin)

/-- Guarded outer insertion-sort loop (`B82` → `B81`/`B83`..`B86` → `B103`). -/
private theorem wpIntro_B82_guarded_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {orig : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLast : last = first + BitVec.ofNat 64 (16 * orig.length))
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm orig → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        post []) :
    ∀ (rem : Nat) (i : Nat) (cur : List Pod16),
      1 ≤ i → i < orig.length → orig.length - i = rem →
      cur.Perm orig → PrefixSorted lt cur i →
      (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 82
          [.int .w64 compSlot, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (BitVec.ofNat 64 (16 * (i - 1)))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hi hrem; omega
  | succ rem' ih =>
    intro i cur hi1 hiLen hrem hPerm hPref
    have hLenCur : cur.length = orig.length := hPerm.length_eq
    have hBndCur : 16 * cur.length ≤ 2 ^ 64 := by omega
    have hValidCur : ∀ x ∈ cur, valid x := valid_of_perm hValidOrig hPerm
    have hIdxCur : first + BitVec.ofNat 64 (16 * (i - 1)) + 16#64 =
        first + BitVec.ofNat 64 (16 * i) := by
      rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
    have hIdxCurHi : first + BitVec.ofNat 64 (16 * (i - 1)) + 24#64 =
        first + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
    -- B81 step helper (advances i -> i+1 or finishes to B103)
    have hB81 : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted lt ys (i + 1) →
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
          wpIntroBlk ext onExit ab post tailPost 81
            [.int .w64 compSlot, .int .w64 last, .int .w64 first,
             .int .w64 (BitVec.ofNat 64 (16 * (i - 1))),
             .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
      intro ys hPermY hPrefY
      prog_enter; prog_pure_n 7; prog_term; prog_term
      have hNextPtr : first + BitVec.ofNat 64 (16 * i) + 16#64 =
          first + BitVec.ofNat 64 (16 * (i + 1)) := by
        rw [show 16 * (i + 1) = 16 * i + 16 by omega]; bv_omega
      have hNextOff : BitVec.ofNat 64 (16 * (i - 1)) + 16#64 = BitVec.ofNat 64 (16 * i) := by
        rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
      rw [hNextPtr, hLast, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
      by_cases hDone : i + 1 = orig.length
      · simp only [hDone, decide_true, ↓reduceIte]
        have hSortY : SortedBy lt ys :=
          sortedBy_of_prefixSorted_ge (by rw [hPermY.length_eq]; omega) hPrefY
        exact wpIntro_B103 (hPost ys hPermY hSortY)
      · simp only [decide_eq_false hDone, Bool.false_eq_true, ↓reduceIte, hNextOff]
        have hSub : i + 1 - 1 = i := by omega
        have hNext := ih (i + 1) ys (by omega) (by omega) (by omega) hPermY hPrefY
        simpa only [hSub, hNextPtr, ← hLast] using hNext
    -- B82: compare lt cur[i] cur[i - 1]
    prog_enter
    prog_pure_n 2
    refine wpIntroOps_load_pod16_lo (i := i) (by omega) hBndCur (by simp [envGet, hIdxCur]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_hi (i := i) (by omega) hBndCur (by simp [envGet, hIdxCurHi]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_lo (i := i - 1) (by omega) hBndCur (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_hi (i := i - 1) (by omega) hBndCur (by simp [envGet]) ?_
    refine Entails.trans sep_pull2 ?_
    refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_callInd_cmp hBase.indCmp
      (a := cur[i]'(by omega)) (b := cur[i - 1]'(by omega))
      (by simp [envGet]) (by simp [envGetList, envGet])
      (hValidCur _ (List.getElem_mem _)) (hValidCur _ (List.getElem_mem _)) fun r0 hr0 => ?_
    prog_pure_n 4
    prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr0]
    cases hc : lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (hB81 cur hPerm (prefixSorted_step_no_shift hord (by omega) (by omega) hPref hc))
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- B83: load v = cur[i], enter B84 with j = i - 1
      prog_enter
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_load_pod16_lo (i := i) (by omega) hBndCur (by simp [envGet]) ?_
      prog_pure_n 2
      have hHiAddr : first + BitVec.ofNat 64 (16 * (i - 1)) + 24#64 =
          first + BitVec.ofNat 64 (16 * i) + 8#64 := by
        rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
      refine wpIntroOps_load_pod16_hi (i := i) (by omega) hBndCur (by simp [envGet, hHiAddr]) ?_
      prog_pure_n 2
      prog_term; prog_term
      have hInit : InsHoleInv lt orig cur i ((i - 1) + 1) (cur[i]'(by omega)) := by
        have hEq : (i - 1) + 1 = i := by omega
        rw [hEq]
        exact insHoleInv_init hPerm (by omega) hPref
      exact Entails.trans (by sep_perm) (wpIntro_B84_guarded_inner hord hBase hBound hValidOrig
        (hValidCur _ (List.getElem_mem _)) hB81 (i - 1) cur hi1 hiLen (by omega) hInit hc)

/-- Unguarded inner hole-shift loop (`B99` → `B100` → `B96`) using the left sentinel `sentVal` at
    `first - 16` (`leftmost = false`). -/
private theorem wpIntro_B99_unguarded_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp dqSent : Dfrac} {cmpFn : BitVec 64} {sentVal : Pod16} {cmpStack : Nat}
    {orig : List Pod16} {first last compSlot : BitVec 64} {i : Nat} {v : Pod16} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, valid x)
    (hSentValid : valid sentVal)
    (hSentLe : ∀ x ∈ orig, lt x sentVal = false)
    (hvMem : v ∈ orig)
    (hCont : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted lt ys (i + 1) →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 96
          [.int .w64 compSlot, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (16 * i))]) :
    ∀ (j : Nat) (cur : List Pod16),
      1 ≤ i → (hiLen : i < orig.length) → (hjLe : j + 1 ≤ i) →
      (hinv : InsHoleInv lt orig cur i (j + 1) v) →
      lt v (cur[j]'(by have := hinv.1; omega)) = true →
      (ptsTo first .full (pod16ListBytes cur) ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 99
          [.int .w64 compSlot, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))),
           .int .w64 v.1, .int .w64 v.2] := by
  intro j
  induction j with
  | zero =>
    intro cur hi1 hiLen _ hinv hlt0
    have hLenCur : cur.length = orig.length := hinv.1
    have hBndCur : 16 * cur.length ≤ 2 ^ 64 := by omega
    have hInvShift := insHoleInv_step_shift hinv hlt0
    have ⟨hPermFin, hPrefFin⟩ := insHoleInv_finish_zero hord hInvShift
    -- B99 with hole = 1: reads cur[0], reads sentinel at first - 16, shifts cur[0] -> cur[1],
    -- calls cmp(v, sentVal) = false -> B100 stores v at first (index 0) -> B96
    prog_enter
    prog_pure_n 2
    have hM16 : first + BitVec.ofNat 64 (16 * 1) + 0xfffffffffffffff0#64 =
        first + BitVec.ofNat 64 (16 * 0) := by bv_omega
    have hM32 : first + BitVec.ofNat 64 (16 * 1) + 0xffffffffffffffe0#64 = first - 16#64 := by
      bv_omega
    refine wpIntroOps_load_pod16_v128 (i := 0) (by omega) hBndCur (by simp [envGet]) ?_
    prog_pure_n 2
    refine Entails.trans sep_pull2 ?_
    refine wpIntroOps_load_elem_lo (a := first - 16#64) (dq := dqSent) (x := sentVal) ?_ ?_
    · simp [envGet]; bv_omega
    prog_pure_n 2
    refine wpIntroOps_load_elem_hi (a := first - 16#64) (dq := dqSent) (x := sentVal) ?_ ?_
    · simp [envGet]; bv_omega
    prog_pure_n 6
    refine Entails.trans sep_pull2 ?_
    refine wpIntroOps_store_pod16_v128 (i := 1) (v := cur[0]'(by omega)) (by omega) hBndCur
      (by simp [envGet]) (by simp [envGet]) ?_
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
    refine Entails.trans sep_pull4 ?_
    refine wpIntroOps_callInd_cmp hBase.indCmp (a := v) (b := sentVal)
      (by simp [envGet]) (by simp [envGetList, envGet]) (hValidOrig v hvMem) hSentValid
      fun r0 hr0 => ?_
    prog_pure_n 6
    prog_term; prog_term
    rw [bv64_and1_ne_zero_iff hr0, hSentLe v hvMem]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- B100: store v at first + 16 - 16 = first (index 0)
    prog_enter
    have hIdx0 : first + BitVec.ofNat 64 (16 * 1) - 16#64 = first + BitVec.ofNat 64 (16 * 0) := by
      bv_omega
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_store_pod16_lo (i := 0) (lo' := v.1) (by simp; omega) (by simp; omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpIntroOps_store_pod16_hi (i := 0) (hi' := v.2) (by simp; omega) (by simp; omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_term; prog_term
    rw [list_set_lo_hi_eq (by simp; omega) v]
    exact Entails.trans (by sep_perm) (hCont _ hPermFin hPrefFin)
  | succ j' ih =>
    intro cur hi1 hiLen hjLe hinv hltJ
    have hLenCur : cur.length = orig.length := hinv.1
    have hBndCur : 16 * cur.length ≤ 2 ^ 64 := by omega
    have hInvShift := insHoleInv_step_shift hinv hltJ
    let cur1 := cur.set (j' + 2) (cur[j' + 1]'(by omega))
    have hLenCur1 : cur1.length = orig.length := by simp [cur1, hLenCur]
    have hBndCur1 : 16 * cur1.length ≤ 2 ^ 64 := by omega
    have hElemPrev : cur1[j']'(by omega) = cur[j']'(by omega) := by
      simp [cur1, List.getElem_set_ne (show j' + 2 ≠ j' by omega)]
    have hValPrev : valid (cur[j']'(by omega)) := by
      rw [← hElemPrev]
      have hMemSet : cur1[j']'(by omega) ∈ cur1.set (j' + 1) v := by
        have hEq : (cur1.set (j' + 1) v)[j']'(by simp; omega) = cur1[j']'(by omega) :=
          List.getElem_set_ne (by omega) _
        rw [← hEq]
        exact List.getElem_mem _
      exact hValidOrig _ (hInvShift.2.2.2.1.subset hMemSet)
    -- B99 with hole = j' + 2: reads cur[j'+1], reads cur[j'], shifts cur[j'+1] -> cur[j'+2],
    -- compares lt v cur[j']
    prog_enter
    prog_pure_n 2
    have hM16 : first + BitVec.ofNat 64 (16 * (j' + 2)) + 0xfffffffffffffff0#64 =
        first + BitVec.ofNat 64 (16 * (j' + 1)) := by
      rw [show 16 * (j' + 2) = 16 * (j' + 1) + 16 by omega]; bv_omega
    have hM32 : first + BitVec.ofNat 64 (16 * (j' + 2)) + 0xffffffffffffffe0#64 =
        first + BitVec.ofNat 64 (16 * j') := by
      rw [show 16 * (j' + 2) = 16 * j' + 32 by omega]; bv_omega
    have hSub16 : first + BitVec.ofNat 64 (16 * (j' + 2)) - 16#64 =
        first + BitVec.ofNat 64 (16 * (j' + 1)) := by
      rw [show 16 * (j' + 2) = 16 * (j' + 1) + 16 by omega]; bv_omega
    refine wpIntroOps_load_pod16_v128 (i := j' + 1) (by omega) hBndCur (by simp [envGet, hM16]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_lo (i := j') (by omega) hBndCur (by simp [envGet, hM32]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_hi (i := j') (by omega) hBndCur (by simp [envGet, hM32]) ?_
    prog_pure_n 6
    refine wpIntroOps_store_pod16_v128 (i := j' + 2) (v := cur[j' + 1]'(by omega)) (by omega) hBndCur
      (by simp [envGet]) (by simp [envGet]) ?_
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
    refine Entails.trans sep_pull4 ?_
    refine wpIntroOps_callInd_cmp hBase.indCmp (a := v) (b := cur[j']'(by omega))
      (by simp [envGet]) (by simp [envGetList, envGet]) (hValidOrig v hvMem) hValPrev
      fun r0 hr0 => ?_
    prog_pure_n 6
    prog_term; prog_term
    rw [bv64_and1_ne_zero_iff hr0, hSub16]
    cases hc : lt v (cur[j']'(by omega)) with
    | true =>
      simp only [↓reduceIte]
      have hltNext : lt v (cur1[j']'(by omega)) = true := by rw [hElemPrev]; exact hc
      exact Entails.trans (by sep_perm) (ih cur1 hi1 hiLen (by omega) hInvShift hltNext)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hc' : lt v (cur1[j']'(by omega)) = false := by rw [hElemPrev]; exact hc
      have ⟨hPermFin, hPrefFin⟩ := insHoleInv_finish_ge hord hInvShift hc'
      -- B100: store v at index j' + 1
      prog_enter
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_store_pod16_lo (i := j' + 1) (lo' := v.1) (by simp; omega) (by simp; omega)
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpIntroOps_store_pod16_hi (i := j' + 1) (hi' := v.2) (by simp; omega) (by simp; omega)
        (by simp [envGet]) (by simp [envGet]) ?_
      prog_term; prog_term
      rw [list_set_lo_hi_eq (by simp; omega) v]
      exact Entails.trans (by sep_perm) (hCont _ hPermFin hPrefFin)

/-- Unguarded outer insertion-sort loop (`B97` → `B96`/`B98`..`B100` → `B103`). -/
private theorem wpIntro_B97_unguarded_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp dqSent : Dfrac} {cmpFn : BitVec 64} {sentVal : Pod16} {cmpStack : Nat}
    {orig : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLast : last = first + BitVec.ofNat 64 (16 * orig.length))
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, valid x)
    (hSentValid : valid sentVal)
    (hSentLe : ∀ x ∈ orig, lt x sentVal = false)
    (hPost : ∀ ys : List Pod16, ys.Perm orig → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢ post []) :
    ∀ (rem : Nat) (i : Nat) (cur : List Pod16),
      1 ≤ i → i < orig.length → orig.length - i = rem →
      cur.Perm orig → PrefixSorted lt cur i →
      (ptsTo first .full (pod16ListBytes cur) ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 97
          [.int .w64 compSlot, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hi hrem; omega
  | succ rem' ih =>
    intro i cur hi1 hiLen hrem hPerm hPref
    have hLenCur : cur.length = orig.length := hPerm.length_eq
    have hBndCur : 16 * cur.length ≤ 2 ^ 64 := by omega
    have hValidCur : ∀ x ∈ cur, valid x := valid_of_perm hValidOrig hPerm
    have hIdxCur : first + BitVec.ofNat 64 (16 * (i - 1)) + 16#64 =
        first + BitVec.ofNat 64 (16 * i) := by
      rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
    have hIdxCurHi : first + BitVec.ofNat 64 (16 * (i - 1)) + 24#64 =
        first + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
    have hB96 : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted lt ys (i + 1) →
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
          wpIntroBlk ext onExit ab post tailPost 96
            [.int .w64 compSlot, .int .w64 last,
             .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
      intro ys hPermY hPrefY
      prog_enter; prog_pure_n 5; prog_term; prog_term
      have hNextPtr : first + BitVec.ofNat 64 (16 * i) + 16#64 =
          first + BitVec.ofNat 64 (16 * (i + 1)) := by
        rw [show 16 * (i + 1) = 16 * i + 16 by omega]; bv_omega
      rw [hNextPtr, hLast, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
      by_cases hDone : i + 1 = orig.length
      · simp only [hDone, decide_true, ↓reduceIte]
        have hSortY : SortedBy lt ys :=
          sortedBy_of_prefixSorted_ge (by rw [hPermY.length_eq]; omega) hPrefY
        exact wpIntro_B103 (hPost ys hPermY hSortY)
      · simp only [decide_eq_false hDone, Bool.false_eq_true, ↓reduceIte]
        have hSub : i + 1 - 1 = i := by omega
        have hNext := ih (i + 1) ys (by omega) (by omega) (by omega) hPermY hPrefY
        simpa only [hSub, hNextPtr, ← hLast] using hNext
    -- B97: compare lt cur[i] cur[i - 1]
    prog_enter
    prog_pure_n 2
    refine wpIntroOps_load_pod16_lo (i := i) (by omega) hBndCur (by simp [envGet, hIdxCur]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_hi (i := i) (by omega) hBndCur (by simp [envGet, hIdxCurHi]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_lo (i := i - 1) (by omega) hBndCur (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpIntroOps_load_pod16_hi (i := i - 1) (by omega) hBndCur (by simp [envGet]) ?_
    refine Entails.trans sep_pull3 ?_
    refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn) (by simp [envGet]) ?_
    refine Entails.trans sep_pull4 ?_
    refine wpIntroOps_callInd_cmp hBase.indCmp
      (a := cur[i]'(by omega)) (b := cur[i - 1]'(by omega))
      (by simp [envGet]) (by simp [envGetList, envGet])
      (hValidCur _ (List.getElem_mem _)) (hValidCur _ (List.getElem_mem _)) fun r0 hr0 => ?_
    prog_pure_n 4
    prog_term; prog_term
    rw [bv64_and1_eq_zero_iff hr0]
    cases hc : lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (hB96 cur hPerm (prefixSorted_step_no_shift hord (by omega) (by omega) hPref hc))
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- B98: load v = cur[i], jump to B99 with j = i - 1
      prog_enter
      refine Entails.trans sep_pull3 ?_
      refine wpIntroOps_load_pod16_lo (i := i) (by omega) hBndCur (by simp [envGet]) ?_
      prog_pure_n 2
      have hHiAddr : first + BitVec.ofNat 64 (16 * (i - 1)) + 24#64 =
          first + BitVec.ofNat 64 (16 * i) + 8#64 := by
        rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega
      refine wpIntroOps_load_pod16_hi (i := i) (by omega) hBndCur (by simp [envGet, hHiAddr]) ?_
      prog_pure_n 2
      prog_term; prog_term
      have hSub : (i - 1) + 1 = i := by omega
      have hInit : InsHoleInv lt orig cur i ((i - 1) + 1) (cur[i]'(by omega)) := by
        rw [hSub]; exact insHoleInv_init hPerm (by omega) hPref
      have hMemOrig : cur[i]'(by omega) ∈ orig := hPerm.subset (List.getElem_mem _)
      have hInner := wpIntro_B99_unguarded_inner hord hBase hBound hValidOrig
        hSentValid hSentLe hMemOrig hB96 (i - 1) cur hi1 hiLen (by omega) hInit hc
      rw [hSub] at hInner
      exact Entails.trans (by sep_perm) hInner

/-- `B76` (`6 ≤ n ≤ 23`): dispatches on `leftmost` to guarded (`B77`–`B86`) or unguarded
    (`B94`–`B100`) inline insertion sort. -/
theorem wpIntro_B76_insSort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp dqSent : Dfrac} {cmpFn : BitVec 64} {sentVal : Pod16} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot lmVal : BitVec 64} {leftmost : Bool} {F : SepProp}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe2 : 2 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, valid x)
    (hSent : leftmost = false → valid sentVal ∧ ∀ x ∈ xs, lt x sentVal = false)
    (hPost : ∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗
        (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 76
        [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first] := by
  have hNe0 : (first != last) = true := by
    rw [bne, show (first == last) = (first + BitVec.ofNat 64 (16 * 0) == first + BitVec.ofNat 64 (16 * xs.length)) by
        rw [hLast]; simp,
      bv64_add_16_mul_eq_iff first (by omega) (by omega)]
    simp; omega
  have hNe1 : (first + 16#64 == last) = false := by
    rw [hLast, bv64_first_add_16_eq_idx1, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
    simp; omega
  have hPref1 : PrefixSorted lt xs 1 := by
    intro a b _ _ hab hb; omega
  prog_enter; prog_pure_n 15; prog_term; prog_term
  rw [bv64_and1_eq_zero_iff hLm]
  cases leftmost with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPost ⊢
    -- B77 -> B78 -> B82 (guarded)
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [hNe0, hNe1]
    simp only [↓reduceIte, Bool.not_false,
      show (BitVec.zeroExtend 64 0#32 &&& 1#64 != 0#64) = false by decide,
      Bool.false_eq_true]
    prog_enter; prog_pure_n 3; prog_term; prog_term
    have hOuter := wpIntro_B82_guarded_outer (onExit := onExit) (tailPost := tailPost)
      (compSlot := compSlot) (F := emp ∗ F) hord hBase hLast hBound hValid
      (fun ys hP hS => Entails.trans (by sep_perm) (hPost ys hP hS))
      (xs.length - 1) 1 xs (by omega) (by omega) rfl (List.Perm.refl xs) hPref1
    rw [Nat.sub_self, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      ← bv64_first_add_16_eq_idx1] at hOuter
    exact Entails.trans (by sep_perm) hOuter
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hPost ⊢
    have ⟨hSV, hSL⟩ := hSent rfl
    -- B94 -> B97 (unguarded)
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [hNe0, hNe1]
    simp only [↓reduceIte, Bool.not_false,
      show (BitVec.zeroExtend 64 0#32 &&& 1#64 == 0#64) = true by decide]
    have hOuter := wpIntro_B97_unguarded_outer (onExit := onExit) (tailPost := tailPost)
      hord hBase hLast hBound hValid hSV hSL hPost
      (xs.length - 1) 1 xs (by omega) (by omega) rfl (List.Perm.refl xs) hPref1
    rw [Nat.sub_self, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      ← bv64_first_add_16_eq_idx1] at hOuter
    exact hOuter

/-! ## 6. Heapsort Fallback (`depth = 0`, `B87`–`B90`) -/

/-- `B89` `make_heap` countdown loop calling `__sift_down` from `start` down to `0`, then jumping
    to `B90` (`tailCall __sort_heap`). -/
private theorem wpIntro_B89_makeHeap
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {orig : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hLast : last = first + BitVec.ofNat 64 (16 * orig.length))
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm orig → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        tailPost []) :
    ∀ (start : Nat) (cur : List Pod16),
      start < orig.length →
      cur.Perm orig →
      IsMaxHeapFrom lt cur (start + 1) orig.length →
      (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        IntroAlloca ab (last - 16#64) ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 89
          [.int .w64 compSlot, .int .w64 last, .int .w64 first,
           .int .w64 (BitVec.ofNat 64 start), .int .w64 (BitVec.ofNat 64 orig.length)] := by
  intro start
  induction start with
  | zero =>
    intro cur h0 hPerm hHeap
    have hLenCur : cur.length = orig.length := hPerm.length_eq
    have hValidCur : ∀ x ∈ cur, valid x := valid_of_perm hValidOrig hPerm
    prog_enter; prog_pure_n 8
    refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
      (spec := V4CallSpec.ofCallSpecExact 6 4 0
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn cur 0 cmpStack))
      (F := IntroAlloca ab (last - 16#64) ∗ F) (hBase.siftDown cur 0) ?_ ?_
    · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16IndSpec,
        CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
      rw [← hLenCur] at hHeap
      refine Entails.trans (by sep_perm :
        (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          IntroAlloca ab (last - 16#64) ∗ F) ⊢
        (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
          (IntroAlloca ab (last - 16#64) ∗ F)) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [CallSpec.listGetD, hLenCur], by simp [CallSpec.listGetD], by omega, hHeap, hValidCur⟩
        (Entails.refl _))
    · intro rets
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16IndSpec,
        CallSpec.fn4_void, envGetList, envGet, matchGprList]
      cases rets with
      | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
      | nil =>
        dsimp only [matchGprList, List.reverse_nil, List.nil_append]
        refine sepExists_sepConj_elim_left fun ys => ?_
        refine Entails.trans (Q := ⌜ys.Perm cur ∧ IsMaxHeapFrom lt ys 0 ys.length⌝ ∗
          (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
            IntroAlloca ab (last - 16#64) ∗ F)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hPY, hHY⟩ => ?_
        prog_pure_n 6; prog_term; prog_term
        -- B90: tailCall __sort_heap
        have hPermY : ys.Perm orig := hPY.trans hPerm
        have hValidY : ∀ x ∈ ys, valid x := valid_of_perm hValidOrig hPermY
        have hLastY : last = first + BitVec.ofNat 64 (16 * ys.length) := by
          rw [hPermY.length_eq]; exact hLast
        prog_enter; prog_pure_n 6; prog_term
        refine wpTerm_tailCall_erased (A := arm64V4Arch)
          (spec := V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
            (V4CallSpec.ofCallSpecExact 7 3 0
              (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)))
          (F := F) (hBase.sortHeap ys) ?_ ?_
        · simp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
            stdSortHeapPod16IndSpec, CallSpec.fn3_void, envGetList, envGet, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList,
            List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
          refine Entails.trans (Q := (IntroAlloca ab (last - 16#64) ∗
              (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ∗ F)
            (by sep_perm) ?_
          exact sepConj_mono_left F (sepConj_mono (allocaRes_of_introAlloca ab (last - 16#64))
            (pure_sepConj_intro_left ⟨hLastY, hHY, hValidY⟩ (Entails.refl _)))
        · intro retVals
          dsimp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
            stdSortHeapPod16IndSpec, CallSpec.fn3_void, envGetList, envGet, matchGprList]
          cases retVals with
          | cons _ _ =>
            dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
          | nil =>
            dsimp only [matchGprList]
            refine sepExists_sepConj_elim_left fun zs => ?_
            refine Entails.trans (Q := ⌜zs.Perm ys ∧ SortedBy lt zs⌝ ∗
              (ptsTo first .full (pod16ListBytes zs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F))
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hPZ, hSZ⟩ => ?_
            exact hTail zs (hPZ.trans hPermY) hSZ
  | succ s' ih =>
    intro cur hLt hPerm hHeap
    have hLenCur : cur.length = orig.length := hPerm.length_eq
    have hValidCur : ∀ x ∈ cur, valid x := valid_of_perm hValidOrig hPerm
    prog_enter; prog_pure_n 8
    refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
      (spec := V4CallSpec.ofCallSpecExact 6 4 0
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn cur (s' + 1) cmpStack))
      (F := IntroAlloca ab (last - 16#64) ∗ F) (hBase.siftDown cur (s' + 1)) ?_ ?_
    · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16IndSpec,
        CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
      rw [← hLenCur] at hHeap
      refine Entails.trans (by sep_perm :
        (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          IntroAlloca ab (last - 16#64) ∗ F) ⊢
        (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
          (IntroAlloca ab (last - 16#64) ∗ F)) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [CallSpec.listGetD, hLenCur], by simp [CallSpec.listGetD], by omega, hHeap, hValidCur⟩
        (Entails.refl _))
    · intro rets
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16IndSpec,
        CallSpec.fn4_void, envGetList, envGet, matchGprList]
      cases rets with
      | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
      | nil =>
        dsimp only [matchGprList, List.reverse_nil, List.nil_append]
        refine sepExists_sepConj_elim_left fun ys => ?_
        refine Entails.trans (Q := ⌜ys.Perm cur ∧ IsMaxHeapFrom lt ys (s' + 1) ys.length⌝ ∗
          (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
            IntroAlloca ab (last - 16#64) ∗ F)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hPY, hHY⟩ => ?_
        prog_pure_n 6; prog_term; prog_term
        have hSub1 : BitVec.ofNat 64 (s' + 1) - 1#64 = BitVec.ofNat 64 s' := by
          rw [BitVec.ofNat_add]; bv_omega
        have hNe0 : (BitVec.ofNat 64 (s' + 1) != 0#64) = true := by
          rw [bne]
          change !(BitVec.ofNat 64 (s' + 1) == BitVec.ofNat 64 0) = true
          rw [bv64_len_eq (by omega) (by omega)]; simp
        rw [hNe0, hSub1]; simp only [↓reduceIte]
        have hPermY : ys.Perm orig := hPY.trans hPerm
        rw [hPermY.length_eq] at hHY
        exact ih ys (by omega) hPermY hHY

/-- `B87` (`n ≥ 24, depth = 0`): heapsort fallback (`make_heap` + tailCall `__sort_heap`). -/
theorem wpIntro_B87_heapsort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {first last compSlot : BitVec 64} {F : SepProp}
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hGe2 : 2 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢
        tailPost []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      IntroAlloca ab (last - 16#64) ∗ F) ⊢
      wpIntroBlk ext onExit ab post tailPost 87
        [.int .w64 compSlot, .int .w64 last, .int .w64 first,
         .int .w64 (BitVec.ofNat 64 xs.length - 2#64), .int .w64 (BitVec.ofNat 64 xs.length)] := by
  prog_enter; prog_pure_n 1; prog_term; prog_term
  have hNe : (first == last) = false := by
    rw [show (first == last) = (first + BitVec.ofNat 64 (16 * 0) == first + BitVec.ofNat 64 (16 * xs.length)) by
        rw [hLast]; simp,
      bv64_add_16_mul_eq_iff first (by omega) (by omega)]
    simp; omega
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- B88: start = (n - 2) >>> 1 = (n - 2) / 2
  prog_enter; prog_pure_n 2; prog_term; prog_term
  have hSub2 : BitVec.ofNat 64 xs.length - 2#64 = BitVec.ofNat 64 (xs.length - 2) := by
    rw [show xs.length = (xs.length - 2) + 2 by omega, BitVec.ofNat_add]; bv_omega
  rw [hSub2, bv64_lshr1_ofNat (xs.length - 2) (by omega)]
  have hStartLt : (xs.length - 2) / 2 < xs.length := by omega
  have hVac : IsMaxHeapFrom lt xs ((xs.length - 2) / 2 + 1) xs.length :=
    isMaxHeapFrom_vacuous lt xs (by omega)
  exact wpIntro_B89_makeHeap hBase hLast hBound hValid hTail
    ((xs.length - 2) / 2) xs hStartLt (List.Perm.refl xs) hVac

end VerifiedLibraries.Libcxx.Sort

end
