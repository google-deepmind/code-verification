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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeBufBack
import ProofLib.Arm64.IPM

/-!
# Forward Buffered Merge (`B65..B92`) & Buffered Entry (`B43`)

Proves:
- `wpMerge_B65`: forward buffered merge (`len1 ≤ len2`, `len1 ≤ buffSize`):
  move-constructs `xs1` into `buff` (`B67`), merges `[buff, buff + 64 * len1)` and `[middle, last)`
  left-to-right (`B71..B85`, `B69..B70`), and copies any remaining buffer suffix forward (`B86..B92`).
- `wpMerge_B43`: initializes the `unique_ptr` guard on stack and dispatches `len1 ≤ len2` to
  `wpMerge_B65` (forward) vs `wpMerge_B44` (backward).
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

/-! ## 1. Forward Move-Construct Loop (`B67 → B68 → B71`) -/

private theorem wpMerge_B67_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first last buff : BitVec 64} {xs1 : List Movable64Sp3Val} {F : SepProp}
    (hLen56 : xs1.length < 2 ^ 56)
    (hCont :
      (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs1.length) ∗
       Movable64Sp3MovedArray first xs1.length ∗
       Movable64Sp3Array buff xs1 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 71
          [.int .w64 (ab 0 + 80#64), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 buff, .int .w64 last,
           .int .w64 (buff + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * xs1.length) - 64#64)]) :
    ∀ (rem k : Nat), k + rem = xs1.length → 0 < rem →
      (ptsToU64 (ab 0 + 72#64) .full 0#64 ∗
       Movable64Sp3MovedArray first k ∗
       Movable64Sp3Array (first + BitVec.ofNat 64 (64 * k)) (xs1.drop k) ∗
       Movable64Sp3Array buff (xs1.take k) ∗
       ptsToUninit (buff + BitVec.ofNat 64 (64 * k)) (64 * rem) ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 67
          [.int .w64 (ab 0 + 80#64), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 buff, .int .w64 last,
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (first + BitVec.ofNat 64 (64 * k)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * k))] := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro k hk _
    have hkl : k < xs1.length := by omega
    let e := xs1[k]'hkl
    have hdrop : xs1.drop k = e :: xs1.drop (k + 1) := List.drop_eq_getElem_cons hkl
    rw [hdrop, mov64Sp3Array_cons,
        ptsToUninit_mov64Sp3_succ (buff + BitVec.ofNat 64 (64 * k)) r (by omega),
        ptsToUninit_mov64Sp3_split_fields]
    unfold Movable64Sp3At
    prog_steps_block
    refine Entails.trans (by sep_perm)
      (wpMergeOps_store_w128_zero_pair_at (first + BitVec.ofNat 64 (64 * k) + 24#64)
        (first + BitVec.ofNat 64 (64 * k) + 32#64) e.p3 e.c3 (by bv_omega) rfl rfl ?_)
    prog_steps_block
    refine Entails.trans (by sep_perm)
      (wpMergeOps_store_w128_zero_pair_at (first + BitVec.ofNat 64 (64 * k) + 40#64)
        (first + BitVec.ofNat 64 (64 * k) + 48#64) e.p5 e.c5 (by bv_omega) rfl rfl ?_)
    prog_steps_block
    have hDstEq :
        (ptsToU64 (buff + BitVec.ofNat 64 (64 * k)) .full e.p0 ∗
         ptsToU64 (buff + BitVec.ofNat 64 (64 * k) + 8#64) .full e.c0 ∗
         ptsToU64 (buff + BitVec.ofNat 64 (64 * k) + 16#64) .full e.w2 ∗
         ptsToU64 (buff + BitVec.ofNat 64 (64 * k) + 24#64) .full e.p3 ∗
         ptsToU64 (buff + BitVec.ofNat 64 (64 * k) + 32#64) .full e.c3 ∗
         ptsToU64 (buff + BitVec.ofNat 64 (64 * k) + 40#64) .full e.p5 ∗
         ptsToU64 (buff + BitVec.ofNat 64 (64 * k) + 48#64) .full e.c5 ∗
         ptsToU32 (buff + BitVec.ofNat 64 (64 * k) + 56#64) .full e.w7 ∗
         ptsToUninit (buff + BitVec.ofNat 64 (64 * k) + 60#64) 4) =
        Movable64Sp3At (buff + BitVec.ofNat 64 (64 * k)) e := rfl
    have hNextCnt := bv64_add_1_ofNat k
    have hNextSrc := bv64_add_64_succ first k
    have hNextDst := bv64_add_64_succ buff k
    cases r with
    | zero =>
      have hk1 : k + 1 = xs1.length := by omega
      have hEqSrc : first + BitVec.ofNat 64 (64 * k) + 64#64 =
          first + BitVec.ofNat 64 (64 * xs1.length) := by rw [hNextSrc, hk1]
      prog_branch_false
      prog_steps_block
      rw [hNextDst, hNextCnt, hk1, List.drop_length, mov64Sp3Array_nil, ptsToUninit_zero]
      have htake : xs1.take k ++ [e] = xs1 := by
        have := take_succ_eq_snoc xs1 hkl; rw [hk1, List.take_length] at this; exact this.symm
      have hLastK : buff + BitVec.ofNat 64 (64 * k) =
          buff + BitVec.ofNat 64 (64 * xs1.length) - 64#64 := by
        rw [← hk1, bv64_sub_64_succ]
      rw [← hLastK] at hCont
      refine Entails.trans ?_ hCont
      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
      simp only [↓reduceDIte]
      ipm enter as [h72, hDw7, hS40, hS48, hDc5, hDp5, hS24, hS32, hDc3, hDp3, hDw2, hS0,
                    hDc0, hDp0, hMov, hSw2, hSw7, hSpad, hDropEmp, hBufPre, hDpad, hUnEmp, hF]
      ipm ctx clear [hDropEmp, hUnEmp]
      ipm have hMovSlot consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
        (mov64Sp3_zeroed128_to_movedAt (first + BitVec.ofNat 64 (64 * k)) e)
      ipm have hDstSlot consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstEq)
      ipm have hMovAll consuming [hMov, hMovSlot] by
        (Entails.of_eq (mov64Sp3MovedArray_snoc first k).symm)
      ipm have hBufAll consuming [hBufPre, hDstSlot] by (by
        have h := mov64Sp3Array_snoc buff (xs1.take k) e
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl), htake] at h
        exact Entails.of_eq h.symm)
      rw [← hk1]; ipm frame!
    | succ r' =>
      have hNeSrc : first + BitVec.ofNat 64 (64 * k) + 64#64 ≠
          first + BitVec.ofNat 64 (64 * xs1.length) := by
        rw [hNextSrc]
        exact bv64_ptr_ne first (by omega) hLen56 (by omega)
      prog_branch_true
      rw [hNextSrc, hNextDst, hNextCnt]
      refine Entails.trans ?_ (ih (k + 1) (by omega) (Nat.succ_pos r'))
      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
      ipm enter as [hDw7, hS40, hS48, hDc5, hDp5, hS24, hS32, hDc3, hDp3, hDw2, hS0,
                    hDc0, hDp0, h72, hMov, hSw2, hSw7, hSpad, hDrop, hBufPre, hDpad, hUnTail, hF]
      ipm have hMovSlot consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
        (mov64Sp3_zeroed128_to_movedAt (first + BitVec.ofNat 64 (64 * k)) e)
      ipm have hDstSlot consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstEq)
      ipm have hMovAll consuming [hMov, hMovSlot] by
        (Entails.of_eq (mov64Sp3MovedArray_snoc first k).symm)
      ipm have hBufAll consuming [hBufPre, hDstSlot] by (by
        have h := mov64Sp3Array_snoc buff (xs1.take k) e
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl), ← take_succ_eq_snoc xs1 hkl] at h
        exact Entails.of_eq h.symm)
      ipm frame!

/-! ## 2. Framed Single-Element Forward Move-Assign Steps (`B87`, `B80`, `B73`) -/

private theorem wpMerge_B87_step {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fp dst cur1 bufLast : BitVec 64} {e : Movable64Sp3Val} {F : SepProp}
    (hDone : cur1 = bufLast →
      (Movable64Sp3MovedAt cur1 ∗ Movable64Sp3At dst e ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 103 [.int .w64 fp])
    (hNext : cur1 ≠ bufLast →
      (Movable64Sp3MovedAt cur1 ∗ Movable64Sp3At dst e ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 87
          [.int .w64 fp, .int .w64 (dst + 64#64), .int .w64 (cur1 + 64#64), .int .w64 bufLast]) :
    (Movable64Sp3At cur1 e ∗ Movable64Sp3MovedAt dst ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 87
        [.int .w64 fp, .int .w64 dst, .int .w64 cur1, .int .w64 bufLast] := by
  unfold Movable64Sp3MovedAt
  ipm enter as [hSrc, ⟨pure m, pure hm, hmAt⟩, hF]
  rcases hm with ⟨hm0, hm3, hm5⟩
  ipm exit
  unfold Movable64Sp3At
  rw [hm0, hm3, hm5]
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur1 + 24#64) (cur1 + 32#64)
      e.p3 e.c3 (by bv_omega) rfl rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur1 + 40#64) (cur1 + 48#64)
      e.p5 e.c5 (by bv_omega) rfl rfl ?_)
  prog_steps_block
  prog_steps_block
  have hDstVal :
      (ptsToU64 dst .full e.p0 ∗ ptsToU64 (dst + 8#64) .full e.c0 ∗
       ptsToU64 (dst + 16#64) .full e.w2 ∗ ptsToU64 (dst + 24#64) .full e.p3 ∗
       ptsToU64 (dst + 32#64) .full e.c3 ∗ ptsToU64 (dst + 40#64) .full e.p5 ∗
       ptsToU64 (dst + 48#64) .full e.c5 ∗ ptsToU32 (dst + 56#64) .full e.w7 ∗
       ptsToUninit (dst + 60#64) 4) = Movable64Sp3At dst e := rfl
  by_cases hEq : cur1 = bufLast
  · prog_branch_true
    refine Entails.trans ?_ (hDone hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed128_to_movedAt cur1 e)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!
  · prog_branch_false
    refine Entails.trans ?_ (hNext hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed128_to_movedAt cur1 e)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!

private theorem wpMerge_B80_step {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fp dst cur2 cur1 last bufEnd bufLast : BitVec 64} {e1 : Movable64Sp3Val} {F : SepProp}
    (hDone : cur1 + 64#64 = bufEnd →
      (Movable64Sp3MovedAt cur1 ∗ Movable64Sp3At dst e1 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 103 [.int .w64 fp])
    (hNext : cur1 + 64#64 ≠ bufEnd →
      (Movable64Sp3MovedAt cur1 ∗ Movable64Sp3At dst e1 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 71
          [.int .w64 fp, .int .w64 (dst + 64#64), .int .w64 cur2, .int .w64 (cur1 + 64#64),
           .int .w64 last, .int .w64 bufEnd, .int .w64 bufLast]) :
    (Movable64Sp3At cur1 e1 ∗ Movable64Sp3MovedAt dst ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 80
        [.int .w64 fp, .int .w64 dst, .int .w64 cur2, .int .w64 cur1,
         .int .w64 last, .int .w64 bufEnd, .int .w64 bufLast] := by
  unfold Movable64Sp3MovedAt
  ipm enter as [hSrc, ⟨pure m, pure hm, hmAt⟩, hF]
  rcases hm with ⟨hm0, hm3, hm5⟩
  ipm exit
  unfold Movable64Sp3At
  rw [hm0, hm3, hm5]
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur1 + 24#64) (cur1 + 32#64)
      e1.p3 e1.c3 (by bv_omega) rfl rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur1 + 40#64) (cur1 + 48#64)
      e1.p5 e1.c5 (by bv_omega) rfl rfl ?_)
  prog_steps_block
  prog_steps_block
  prog_steps_block
  have hDstVal :
      (ptsToU64 dst .full e1.p0 ∗ ptsToU64 (dst + 8#64) .full e1.c0 ∗
       ptsToU64 (dst + 16#64) .full e1.w2 ∗ ptsToU64 (dst + 24#64) .full e1.p3 ∗
       ptsToU64 (dst + 32#64) .full e1.c3 ∗ ptsToU64 (dst + 40#64) .full e1.p5 ∗
       ptsToU64 (dst + 48#64) .full e1.c5 ∗ ptsToU32 (dst + 56#64) .full e1.w7 ∗
       ptsToUninit (dst + 60#64) 4) = Movable64Sp3At dst e1 := rfl
  by_cases hEq : cur1 + 64#64 = bufEnd
  · prog_branch_true
    dsimp only [Val.encodeLE]
    refine Entails.trans ?_ (hDone hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed128_to_movedAt cur1 e1)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!
  · prog_branch_false
    dsimp only [Val.encodeLE]
    refine Entails.trans ?_ (hNext hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed128_to_movedAt cur1 e1)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!

private theorem wpMerge_B73_step {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fp dst cur2 cur1 last bufEnd bufLast : BitVec 64} {e2 : Movable64Sp3Val} {F : SepProp}
    (hNe : cur1 ≠ bufEnd)
    (hNext :
      (Movable64Sp3MovedAt cur2 ∗ Movable64Sp3At dst e2 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 71
          [.int .w64 fp, .int .w64 (dst + 64#64), .int .w64 (cur2 + 64#64), .int .w64 cur1,
           .int .w64 last, .int .w64 bufEnd, .int .w64 bufLast]) :
    (Movable64Sp3At cur2 e2 ∗ Movable64Sp3MovedAt dst ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 73
        [.int .w64 fp, .int .w64 dst, .int .w64 cur2, .int .w64 cur1,
         .int .w64 last, .int .w64 bufEnd, .int .w64 bufLast] := by
  unfold Movable64Sp3MovedAt
  ipm enter as [hSrc, ⟨pure m, pure hm, hmAt⟩, hF]
  rcases hm with ⟨hm0, hm3, hm5⟩
  ipm exit
  unfold Movable64Sp3At
  rw [hm0, hm3, hm5]
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur2 + 24#64) (cur2 + 32#64)
      e2.p3 e2.c3 (by bv_omega) rfl rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur2 + 40#64) (cur2 + 48#64)
      e2.p5 e2.c5 (by bv_omega) rfl rfl ?_)
  prog_steps_block
  prog_steps_block
  prog_steps_block
  prog_branch_false
  dsimp only [Val.encodeLE]
  have hDstVal :
      (ptsToU64 dst .full e2.p0 ∗ ptsToU64 (dst + 8#64) .full e2.c0 ∗
       ptsToU64 (dst + 16#64) .full e2.w2 ∗ ptsToU64 (dst + 24#64) .full e2.p3 ∗
       ptsToU64 (dst + 32#64) .full e2.c3 ∗ ptsToU64 (dst + 40#64) .full e2.p5 ∗
       ptsToU64 (dst + 48#64) .full e2.c5 ∗ ptsToU32 (dst + 56#64) .full e2.w7 ∗
       ptsToUninit (dst + 60#64) 4) = Movable64Sp3At dst e2 := rfl
  refine Entails.trans ?_ hNext
  ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
  ipm ctx clear [hEmp]
  ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
    (mov64Sp3_zeroed128_to_movedAt cur2 e2)
  ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
  ipm frame!

/-! ## 3. Forward Tail-Copy Loop (`B87`) & Merge Loop (`B71`) -/

private theorem wpMerge_B87_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 merged : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen1Pos : 0 < xs1.length)
    (hLen1Le : xs1.length ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < xs1.length → buff ≠ 0#64)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗ Movable64Sp3Array first merged ∗ cmpMem)) :
    ∀ (rem i : Nat) (out : List Movable64Sp3Val),
      i + rem = xs1.length → 0 < rem → out ++ xs1.drop i = merged →
      (ptsToUninit (ab 0) 40 ∗
       ptsToU64 (ab 0 + 40#64) .full s40 ∗
       ptsToU64 (ab 0 + 48#64) .full s48 ∗
       ptsToU64 (ab 0 + 56#64) .full buff ∗
       ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs1.length) ∗
       Movable64Sp3Array first out ∗
       Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * out.length)) rem ∗
       Movable64Sp3MovedArray buff i ∗
       Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * i)) (xs1.drop i) ∗
       ptsToUninit (buff + BitVec.ofNat 64 (64 * xs1.length)) (64 * (buffSize - xs1.length)) ∗
       cmpMem) ⊢
        wpMergeBlk ext onExit d ab post 87
          [.int .w64 (ab 0 + 80#64),
           .int .w64 (first + BitVec.ofNat 64 (64 * out.length)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * i)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * (xs1.length - 1)))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro i out hir _ hOut
    have hi : i < xs1.length := by omega
    let e := xs1[i]'hi
    have hdrop : xs1.drop i = e :: xs1.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop, mov64Sp3Array_cons, mov64Sp3MovedArray_succ]
    refine Entails.trans (by sep_perm)
      (wpMerge_B87_step (e := e) (F := ptsToUninit (ab 0) 40 ∗
        ptsToU64 (ab 0 + 40#64) .full s40 ∗ ptsToU64 (ab 0 + 48#64) .full s48 ∗
        ptsToU64 (ab 0 + 56#64) .full buff ∗ ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs1.length) ∗
        Movable64Sp3Array first out ∗
        Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * out.length) + 64#64) r ∗
        Movable64Sp3MovedArray buff i ∗
        Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * i) + 64#64) (xs1.drop (i + 1)) ∗
        ptsToUninit (buff + BitVec.ofNat 64 (64 * xs1.length)) (64 * (buffSize - xs1.length)) ∗ cmpMem)
      ?_ ?_)
    · intro hEqLast
      have hr0 : r = 0 := by
        by_cases h : r = 0
        · exact h
        · exact False.elim (bv64_ptr_ne buff (i := i) (j := xs1.length - 1) (by omega) (by omega)
            (by omega) hEqLast)
      subst hr0
      have hi1 : i + 1 = xs1.length := by omega
      rw [hi1, List.drop_length, mov64Sp3Array_nil, mov64Sp3MovedArray_zero]
      have hOutE : out ++ [e] = merged := by
        rw [hdrop, hi1, List.drop_length] at hOut; exact hOut
      refine Entails.trans ?_ (wpMerge_B103 (s40 := s40) (s48 := s48)
        hExt hBound hLen1Le hBuff56 hBufNz
        (P := Movable64Sp3Array first (out ++ [e]) ∗ cmpMem)
        (Q := Movable64Sp3Array first merged ∗ cmpMem)
        (by rw [hOutE]; exact Entails.refl _) hEq)
      ipm enter as [hSM, hDV, h0, h40, h48, h56, h64, h72, hOutPre, hH0, hBufMov, hD0, hUnTail, hCmp]
      ipm ctx clear [hH0, hD0]
      ipm have hMovAll consuming [hBufMov, hSM] by (by
        have h := mov64Sp3MovedArray_snoc buff i
        rw [hi1] at h; exact Entails.of_eq h.symm)
      ipm have hOutAll consuming [hOutPre, hDV] by (Entails.of_eq (mov64Sp3Array_snoc first out e).symm)
      ipm frame!
    · intro hNeLast
      have hrPos : 0 < r := by
        cases r with
        | zero =>
          have hiLast : i = xs1.length - 1 := by omega
          exact False.elim (hNeLast (by rw [hiLast]))
        | succ r' => exact Nat.succ_pos r'
      have hOut' : (out ++ [e]) ++ xs1.drop (i + 1) = merged := by
        rw [List.append_assoc]; simpa [hdrop] using hOut
      have hLenOut : (out ++ [e]).length = out.length + 1 := by simp
      rw [bv64_add_64_succ first out.length, bv64_add_64_succ buff i, ← hLenOut]
      refine Entails.trans ?_ (ih (i + 1) (out ++ [e]) (by omega) hrPos hOut')
      ipm enter as [hSM, hDV, h0, h40, h48, h56, h64, h72, hOutPre, hHole, hBufMov, hBufRest, hUnTail, hCmp]
      ipm have hMovAll consuming [hBufMov, hSM] by (Entails.of_eq (mov64Sp3MovedArray_snoc buff i).symm)
      ipm have hOutAll consuming [hOutPre, hDV] by (Entails.of_eq (mov64Sp3Array_snoc first out e).symm)
      ipm frame!

private theorem wpMerge_B71_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen1Pos : 0 < xs1.length)
    (hLen1Le : xs1.length ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < xs1.length → buff ≠ 0#64)
    (hVal1 : ∀ x ∈ xs1, valid x) (hVal2 : ∀ x ∈ xs2, valid x)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)) :
    ∀ (fuel i j : Nat) (out : List Movable64Sp3Val),
      (xs1.length - i) + (xs2.length - j) ≤ fuel →
      i < xs1.length → j ≤ xs2.length → out.length = i + j →
      out ++ stableMerge lt (xs1.drop i) (xs2.drop j) = stableMerge lt xs1 xs2 →
      (ptsToUninit (ab 0) 40 ∗
       ptsToU64 (ab 0 + 40#64) .full s40 ∗
       ptsToU64 (ab 0 + 48#64) .full s48 ∗
       ptsToU64 (ab 0 + 56#64) .full buff ∗
       ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs1.length) ∗
       Movable64Sp3Array first out ∗
       Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * (i + j))) (xs1.length - i) ∗
       Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (xs1.length + j))) (xs2.drop j) ∗
       Movable64Sp3MovedArray buff i ∗
       Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * i)) (xs1.drop i) ∗
       ptsToUninit (buff + BitVec.ofNat 64 (64 * xs1.length)) (64 * (buffSize - xs1.length)) ∗
       cmpMem) ⊢
        wpMergeBlk ext onExit d ab post 71
          [.int .w64 (ab 0 + 80#64),
           .int .w64 (first + BitVec.ofNat 64 (64 * (i + j))),
           .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + j))),
           .int .w64 (buff + BitVec.ofNat 64 (64 * i)),
           .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
           .int .w64 (buff + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * (xs1.length - 1)))] := by
  intro fuel
  induction fuel with
  | zero => intro i j _ hf hi _; omega
  | succ f ih =>
    intro i j out hFuel hi hjLe hOutLen hInv
    prog_steps_block
    by_cases hjEq : j = xs2.length
    · subst hjEq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [List.drop_length, mov64Sp3Array_nil, ← hOutLen]
      have hOutM : out ++ xs1.drop i = stableMerge lt xs1 xs2 := by
        simpa [List.drop_length, stableMerge_nil_right] using hInv
      refine Entails.trans ?_ (wpMerge_B87_loop (s40 := s40) (s48 := s48)
        hExt hBound hLen1Pos hLen1Le hBuff56 hBufNz hEq
        (xs1.length - i) i out (by omega) (by omega) hOutM)
      ipm enter as [h0, h40, h48, h56, h64, h72, hOut, hHole, hEmp, hBufMov, hBufRem, hUn, hCmp]
      ipm ctx clear [hEmp]
      ipm frame!
    · have hj : j < xs2.length := by omega
      have hNeJ : first + BitVec.ofNat 64 (64 * (xs1.length + j)) ≠
          first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) :=
        bv64_ptr_ne first (by omega) hLen56 (by omega)
      prog_branch_false
      let e1 := xs1[i]'hi
      let e2 := xs2[j]'hj
      have hdrop1 : xs1.drop i = e1 :: xs1.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hdrop2 : xs2.drop j = e2 :: xs2.drop (j + 1) := List.drop_eq_getElem_cons hj
      have hholePos : xs1.length - i = (xs1.length - (i + 1)) + 1 := by omega
      rw [hdrop1, mov64Sp3Array_cons, hdrop2, mov64Sp3Array_cons, hholePos, mov64Sp3MovedArray_succ]
      prog_steps_block
      refine Entails.trans (by sep_perm)
        (wpMergeOps_call_cmp hExt (pA := first + BitVec.ofNat 64 (64 * (xs1.length + j)))
          (pB := buff + BitVec.ofNat 64 (64 * i)) (eA := e2) (eB := e1) rfl
          (hVal2 e2 (List.getElem_mem hj)) (hVal1 e1 (List.getElem_mem hi))
          fun r0 hr0 => ?_)
      prog_steps_block
      cases hlt : lt e2 e1
      · -- lt e2 e1 = false -> B80_step (take e1 from buff)
        have hEq0 : ((r0 &&& 1#64) == 0#64) = true := by rw [bv64_and1_eq0_iff, hr0, hlt]; rfl
        prog_branch_true
        have hInv' : (out ++ [e1]) ++ stableMerge lt (xs1.drop (i + 1)) (xs2.drop j) =
            stableMerge lt xs1 xs2 := by
          rw [hdrop1, hdrop2, stableMerge] at hInv
          simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hInv
          rw [List.append_assoc]; simpa [hdrop2] using hInv
        refine Entails.trans (by sep_perm)
          (wpMerge_B80_step (e1 := e1) (F :=
            Movable64Sp3At (first + BitVec.ofNat 64 (64 * (xs1.length + j))) e2 ∗ cmpMem ∗
            ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full s40 ∗
            ptsToU64 (ab 0 + 48#64) .full s48 ∗ ptsToU64 (ab 0 + 56#64) .full buff ∗
            ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs1.length) ∗
            Movable64Sp3Array first out ∗
            Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * (i + j)) + 64#64) (xs1.length - (i + 1)) ∗
            Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (xs1.length + j)) + 64#64) (xs2.drop (j + 1)) ∗
            Movable64Sp3MovedArray buff i ∗
            Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * i) + 64#64) (xs1.drop (i + 1)) ∗
            ptsToUninit (buff + BitVec.ofNat 64 (64 * xs1.length)) (64 * (buffSize - xs1.length)))
          ?_ ?_)
        · intro hEqEnd
          have hi1 : i + 1 = xs1.length := by
            rw [bv64_add_64_succ] at hEqEnd
            by_cases h : i + 1 = xs1.length
            · exact h
            · exact False.elim (bv64_ptr_ne buff (by omega) (by omega) h hEqEnd)
          rw [hi1, Nat.sub_self, mov64Sp3MovedArray_zero, List.drop_length, mov64Sp3Array_nil]
          have hM : (out ++ [e1]) ++ xs2.drop j = stableMerge lt xs1 xs2 := by
            simpa [hi1, List.drop_length, stableMerge_nil_left] using hInv'
          refine Entails.trans ?_ (wpMerge_B103 (s40 := s40) (s48 := s48)
            hExt hBound hLen1Le hBuff56 hBufNz
            (P := Movable64Sp3Array first ((out ++ [e1]) ++ xs2.drop j) ∗ cmpMem)
            (Q := Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)
            (by rw [hM]; exact Entails.refl _) hEq)
          ipm enter as [hSM, hDV, h2V, hCmp, h0, h40, h48, h56, h64, h72, hOutPre, hH0, h2Rest, hBufMov, hB0, hUnTail]
          ipm ctx clear [hH0, hB0]
          ipm have hMovAll consuming [hBufMov, hSM] by (by
            have h := mov64Sp3MovedArray_snoc buff i; rw [hi1] at h; exact Entails.of_eq h.symm)
          ipm have hOutAll consuming [hOutPre, hDV] by (by
            have h := mov64Sp3Array_snoc first out e1; rw [hOutLen] at h; exact Entails.of_eq h.symm)
          ipm have h2All consuming [h2V, h2Rest] by (by
            have h := mov64Sp3Array_cons (first + BitVec.ofNat 64 (64 * (xs1.length + j))) e2 (xs2.drop (j + 1))
            rw [← hdrop2] at h; exact Entails.of_eq h.symm)
          ipm have hFull consuming [hOutAll, h2All] by (by
            have h := mov64Sp3Array_append first (out ++ [e1]) (xs2.drop j)
            have hlen : (out ++ [e1]).length = xs1.length + j := by simp [hOutLen]; omega
            rw [hlen] at h; exact Entails.of_eq h.symm)
          ipm frame!
        · intro hNeEnd
          have hi1 : i + 1 < xs1.length := by
            cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with
            | inl h => exact h
            | inr h =>
              have h' : i + 1 = xs1.length := h
              rw [bv64_add_64_succ, h'] at hNeEnd; exact False.elim (hNeEnd rfl)
          have hIdx : i + j + 1 = (i + 1) + j := by omega
          rw [bv64_add_64_succ first (i + j), bv64_add_64_succ buff i, hIdx]
          refine Entails.trans ?_ (ih (i + 1) j (out ++ [e1]) (by omega) hi1 hjLe (by simp [hOutLen]; omega) hInv')
          ipm enter as [hSM, hDV, h2V, hCmp, h0, h40, h48, h56, h64, h72, hOutPre, hHole, h2Rest, hBufMov, hBufRest, hUnTail]
          ipm have hMovAll consuming [hBufMov, hSM] by (Entails.of_eq (mov64Sp3MovedArray_snoc buff i).symm)
          ipm have hOutAll consuming [hOutPre, hDV] by (by
            have h := mov64Sp3Array_snoc first out e1; rw [hOutLen] at h; exact Entails.of_eq h.symm)
          ipm have h2All consuming [h2V, h2Rest] by (by
            have h := mov64Sp3Array_cons (first + BitVec.ofNat 64 (64 * (xs1.length + j))) e2 (xs2.drop (j + 1))
            rw [← hdrop2] at h; exact Entails.of_eq h.symm)
          ipm frame!
      · -- lt e2 e1 = true -> B73_step (take e2 from xs2)
        have hNe0 : ((r0 &&& 1#64) == 0#64) = false := by rw [bv64_and1_eq0_iff, hr0, hlt]; rfl
        prog_branch_false
        have hNeEnd : buff + BitVec.ofNat 64 (64 * i) ≠ buff + BitVec.ofNat 64 (64 * xs1.length) :=
          bv64_ptr_ne buff (by omega) (by omega) (by omega)
        have hInv' : (out ++ [e2]) ++ stableMerge lt (xs1.drop i) (xs2.drop (j + 1)) =
            stableMerge lt xs1 xs2 := by
          rw [hdrop1, hdrop2, stableMerge] at hInv
          simp only [hlt, ↓reduceIte] at hInv
          rw [List.append_assoc]; simpa [hdrop1] using hInv
        refine Entails.trans (by sep_perm)
          (wpMerge_B73_step (e2 := e2) (F :=
            Movable64Sp3At (buff + BitVec.ofNat 64 (64 * i)) e1 ∗ cmpMem ∗
            ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full s40 ∗
            ptsToU64 (ab 0 + 48#64) .full s48 ∗ ptsToU64 (ab 0 + 56#64) .full buff ∗
            ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs1.length) ∗
            Movable64Sp3Array first out ∗
            Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * (i + j)) + 64#64) (xs1.length - (i + 1)) ∗
            Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (xs1.length + j)) + 64#64) (xs2.drop (j + 1)) ∗
            Movable64Sp3MovedArray buff i ∗
            Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * i) + 64#64) (xs1.drop (i + 1)) ∗
            ptsToUninit (buff + BitVec.ofNat 64 (64 * xs1.length)) (64 * (buffSize - xs1.length)))
          hNeEnd ?_)
        have hIdx1 : i + j + 1 = i + (j + 1) := by omega
        have hIdx2 : xs1.length + j + 1 = xs1.length + (j + 1) := by omega
        rw [bv64_add_64_succ first (i + j), bv64_add_64_succ first (xs1.length + j), hIdx1, hIdx2]
        refine Entails.trans ?_ (ih i (j + 1) (out ++ [e2]) (by omega) hi (by omega) (by simp [hOutLen]; omega) hInv')
        ipm enter as [hSM, hDV, h1V, hCmp, h0, h40, h48, h56, h64, h72, hOutPre, hHole, h2Rest, hBufMov, hBufRest, hUnTail]
        ipm have hOutAll consuming [hOutPre, hDV] by (by
          have h := mov64Sp3Array_snoc first out e2; rw [hOutLen] at h; exact Entails.of_eq h.symm)
        ipm have h1All consuming [h1V, hBufRest] by (by
          have h := mov64Sp3Array_cons (buff + BitVec.ofNat 64 (64 * i)) e1 (xs1.drop (i + 1))
          rw [← hdrop1] at h; exact Entails.of_eq h.symm)
        ipm have hHoleAll consuming [hHole, hSM] by (by
          have h := mov64Sp3MovedArray_snoc (first + BitVec.ofNat 64 (64 * (i + (j + 1)))) (xs1.length - (i + 1))
          rw [← hholePos, bv64_add_64_mul] at h
          have ha : i + (j + 1) + (xs1.length - (i + 1)) = xs1.length + j := by omega
          rw [ha] at h; exact Entails.of_eq h.symm)
        ipm frame!

/-! ## 4. Forward Entry (`B65`) & Buffered Dispatch (`B43`) -/

private theorem wpMerge_B65 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen1Le : xs1.length ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < buffSize → buff ≠ 0#64)
    (hVal1 : ∀ x ∈ xs1, valid x) (hVal2 : ∀ x ∈ xs2, valid x)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)) :
    (ptsToUninit (ab 0) 40 ∗
     ptsToU64 (ab 0 + 40#64) .full s40 ∗
     ptsToU64 (ab 0 + 48#64) .full s48 ∗
     ptsToU64 (ab 0 + 56#64) .full buff ∗
     ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
     ptsToU64 (ab 0 + 72#64) .full 0#64 ∗
     Movable64Sp3Array first (xs1 ++ xs2) ∗
     ptsToUninit buff (64 * buffSize) ∗ cmpMem) ⊢
      wpMergeBlk ext onExit d ab post 65
        [.int .w64 (ab 0 + 80#64), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
         .int .w64 buff,
         .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)))] := by
  prog_steps_block
  by_cases hNil : xs1.length = 0
  · have hxs1 : xs1 = [] := List.eq_nil_of_length_eq_zero hNil
    subst hxs1
    rw [stableMerge_nil_left] at hEq
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append,
      beq_self_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (wpMerge_B103 (s40 := s40) (s48 := s48)
      hExt hBound (Nat.zero_le buffSize) hBuff56 (fun h => by omega)
      (P := Movable64Sp3Array first xs2 ∗ cmpMem) (Q := Movable64Sp3Array first xs2 ∗ cmpMem)
      (Entails.refl _) hEq)
    rw [mov64Sp3MovedArray_zero]
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    ipm frame!
  · have hLen1Pos : 0 < xs1.length := Nat.pos_of_ne_zero hNil
    have hNe : first ≠ first + BitVec.ofNat 64 (64 * xs1.length) := by
      simpa using bv64_ptr_ne first (i := 0) (j := xs1.length) (by omega) (by omega) (by omega)
    prog_branch_false
    prog_steps_block
    rw [mov64Sp3Array_append, ptsToUninit_mov64Sp3_split_at buff xs1.length buffSize hLen1Le (by omega)]
    have hLoop := wpMerge_B67_loop (ext := ext) (onExit := onExit) (d := d) (ab := ab) (post := post)
      (first := first) (last := first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)))
      (buff := buff) (xs1 := xs1)
      (F := ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full s40 ∗
            ptsToU64 (ab 0 + 48#64) .full s48 ∗ ptsToU64 (ab 0 + 56#64) .full buff ∗
            ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
            Movable64Sp3Array (first + BitVec.ofNat 64 (64 * xs1.length)) xs2 ∗
            ptsToUninit (buff + BitVec.ofNat 64 (64 * xs1.length)) (64 * (buffSize - xs1.length)) ∗
            cmpMem)
      (by omega) ?_ xs1.length 0 (by omega) hLen1Pos
    · simp only [Nat.mul_zero, BitVec.add_zero, mov64Sp3MovedArray_zero, List.drop_zero,
        List.take_zero, mov64Sp3Array_nil] at hLoop
      refine Entails.trans ?_ hLoop
      ipm frame!
    · have hBufLast : buff + BitVec.ofNat 64 (64 * xs1.length) - 64#64 =
          buff + BitVec.ofNat 64 (64 * (xs1.length - 1)) := by
        have h : xs1.length = (xs1.length - 1) + 1 := by omega
        conv => lhs; rw [h]
        exact bv64_sub_64_succ buff (xs1.length - 1)
      rw [hBufLast]
      have h71 := wpMerge_B71_loop (onExit := onExit) (d := d) (s40 := s40) (s48 := s48)
        hExt hBound hLen56 hLen1Pos hLen1Le hBuff56 (fun h => hBufNz (by omega)) hVal1 hVal2 hEq
        (xs1.length + xs2.length) 0 0 [] (by omega) hLen1Pos (Nat.zero_le _) rfl (by simp)
      simp only [Nat.add_zero, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero,
        mov64Sp3Array_nil, mov64Sp3MovedArray_zero, List.drop_zero] at h71
      refine Entails.trans ?_ h71
      ipm frame!

/-- Buffered merge dispatcher `B43`: stores the `unique_ptr` guard and runs forward (`len1 ≤ len2`)
    or backward (`len2 < len1`) buffered merge when `min(len1, len2) ≤ buffSize` and `0 < len2`. -/
theorem wpMerge_B43 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen2Pos : 0 < xs2.length)
    (hFit : xs1.length ≤ buffSize ∨ xs2.length ≤ buffSize)
    (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < buffSize → buff ≠ 0#64)
    (hSort1 : SortedBy lt xs1) (hSort2 : SortedBy lt xs2)
    (hVal1 : ∀ x ∈ xs1, valid x) (hVal2 : ∀ x ∈ xs2, valid x)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)) :
    (MergeFrame ab s40 s48 ∗
     Movable64Sp3Array first (xs1 ++ xs2) ∗
     ptsToUninit buff (64 * buffSize) ∗ cmpMem) ⊢
      wpMergeBlk ext onExit d ab post 43
        [.int .w64 (ab 0 + 80#64), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
         .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 buff,
         .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
         .int .w64 (BitVec.ofNat 64 xs2.length)] := by
  unfold MergeFrame
  rw [ptsToUninit_24_split (ab 0 + 56#64)]
  have h64 : ab 0 + 56#64 + 8#64 = ab 0 + 64#64 := by bv_omega
  have h72 : ab 0 + 56#64 + 16#64 = ab 0 + 72#64 := by bv_omega
  rw [h64, h72]
  prog_steps_block
  have hSle := bv64_sle_ofNat (a := xs1.length) (b := xs2.length) (by omega) (by omega)
  by_cases h12 : xs1.length ≤ xs2.length
  · have hTrue : (BitVec.ofNat 64 xs1.length).sle (BitVec.ofNat 64 xs2.length) = true := by
      simpa [h12] using hSle
    prog_branch_true
    refine Entails.trans ?_ (wpMerge_B65 (s40 := s40) (s48 := s48) hExt hBound hLen56
      (by omega) hBuff56 hBufNz hVal1 hVal2 hEq)
    dsimp only [Val.encodeLE, Val.as64]
    ipm frame!
  · have hFalse : (BitVec.ofNat 64 xs1.length).sle (BitVec.ofNat 64 xs2.length) = false := by
      simpa [h12] using hSle
    prog_branch_false
    refine Entails.trans ?_ (wpMerge_B44 (s40 := s40) (s48 := s48) hord hExt hBound hLen56
      hLen2Pos (by omega) hBuff56 hBufNz hSort1 hSort2 hVal1 hVal2 hEq)
    dsimp only [Val.encodeLE, Val.as64]
    ipm frame!

end VerifiedLibraries.Libcxx.Sort

end
