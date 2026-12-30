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
# Backward Buffered Merge (`B44..B64`, `B94..B103`) for `std::__1::__inplace_merge<Movable64Sp3*>`

Proves:
- `wpMerge_B103`: shared `~unique_ptr()` destructor exit and scratch/frame reclamation.
- `wpMerge_B44`: backward buffered merge (`len1 > len2`, `0 < len2 ≤ buffSize`):
  move-constructs `xs2` into `buff` (`B46`), merges `[first, middle)` and `[buff, buff + 64 * len2)`
  right-to-left (`B50..B64`, `B48..B49`), and copies any remaining buffer prefix backward (`B94..B102`).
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

/-! ## 1. Shared Destructor Exit (`B103 → B104`) -/

theorem wpMerge_B103 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 buff : BitVec 64} {count buffSize : Nat} {P Q : SepProp}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hCountLe : count ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < count → buff ≠ 0#64)
    (hQ : P ⊢ Q)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗ Q)) :
    (ptsToUninit (ab 0) 40 ∗
     ptsToU64 (ab 0 + 40#64) .full s40 ∗
     ptsToU64 (ab 0 + 48#64) .full s48 ∗
     ptsToU64 (ab 0 + 56#64) .full buff ∗
     ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 count) ∗
     Movable64Sp3MovedArray buff count ∗
     ptsToUninit (buff + BitVec.ofNat 64 (64 * count)) (64 * (buffSize - count)) ∗
     P) ⊢
      wpMergeBlk ext onExit d ab post 103 [.int .w64 (ab 0 + 80#64)] := by
  have h64 : ab 0 + 56#64 + 8#64 = ab 0 + 64#64 := by bv_omega
  have h72 : ab 0 + 56#64 + 16#64 = ab 0 + 72#64 := by bv_omega
  prog_steps_block
  by_cases hZero : buff = 0#64
  · have hCnt0 : count = 0 := by
      cases count with
      | zero => rfl
      | succ k => exact False.elim (hBufNz (Nat.succ_pos k) hZero)
    subst hCnt0; subst hZero
    refine Entails.trans (by sep_perm)
      (wpMergeOps_call_dtor_zero hExt (uptrPtr := ab 0 + 56#64) (countPtr := ab 0 + 72#64) rfl ?_)
    prog_steps_block
    rw [hEq, allocaRes_merge_eq, mov64Sp3MovedArray_zero]
    ipm enter as [h56', h0, h40, h48, h64', h72', hEmp, hTail, hP]
    ipm ctx clear [hEmp]
    ipm update hu24 consuming [h56', h64', h72'] by (by
      have h := uptr_u64_to_uninit24 (ab 0 + 56#64) 0#64 (ab 0 + 72#64) (BitVec.ofNat 64 0)
      simpa [h64, h72] using h)
    ipm update hu80 consuming [h0, h40, h48, hu24] by (by
      simpa [MergeFrame] using mergeFrame_to_uninit80 ab s40 s48)
    ipm update intro
    ipm goal split left [hu80]
    · ipm goal split
      · exact hBound
      · ipm goal exact hu80
    · ipm goal split left [hTail]
      · have hT : ptsToUninit (0#64 + BitVec.ofNat 64 (64 * 0)) (64 * (buffSize - 0)) =
            ptsToUninit 0#64 (64 * buffSize) := by simp
        rw [← hT]; ipm goal exact hTail
      · ipm have hq consuming hP by hQ; ipm goal exact hq
  · rw [← h64]
    refine Entails.trans (by sep_perm)
      (wpMergeOps_call_dtor_nz hExt (uptrPtr := ab 0 + 56#64) (bufPtr := buff)
        (countPtr := ab 0 + 72#64) (dqDel := .full) (n := count) rfl hZero (by omega) ?_)
    rw [h64]
    prog_steps_block
    rw [hEq, allocaRes_merge_eq]
    ipm enter as [h56', h64', h72', hMov, h0, h40, h48, hTail, hP]
    ipm update hBufHead consuming hMov by (mov64Sp3MovedArray_to_uninit buff count (by omega))
    ipm update hu24 consuming [h56', h64', h72'] by (by
      have h := uptr_u64_to_uninit24 (ab 0 + 56#64) 0#64 (ab 0 + 72#64) (BitVec.ofNat 64 count)
      simpa [h64, h72] using h)
    ipm update hu80 consuming [h0, h40, h48, hu24] by (by
      simpa [MergeFrame] using mergeFrame_to_uninit80 ab s40 s48)
    ipm update intro
    ipm goal split left [hu80]
    · ipm goal split
      · exact hBound
      · ipm goal exact hu80
    · ipm goal split left [hBufHead, hTail]
      · rw [ptsToUninit_mov64Sp3_split_at buff count buffSize hCountLe (by omega)]
        ipm frame!
      · ipm have hq consuming hP by hQ; ipm goal exact hq

/-! ## 2. Backward Move-Construct Loop (`B46 → B47 → B50`) -/

private theorem wpMerge_B46_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {first middle buff : BitVec 64} {xs2 : List Movable64Sp3Val} {F : SepProp}
    (hLen56 : xs2.length < 2 ^ 56)
    (hCont :
      (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs2.length) ∗
       Movable64Sp3MovedArray middle xs2.length ∗
       Movable64Sp3Array buff xs2 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 50
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 middle,
           .int .w64 buff, .int .w64 (middle + BitVec.ofNat 64 (64 * xs2.length)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * xs2.length))]) :
    ∀ (rem k : Nat), k + rem = xs2.length → 0 < rem →
      (ptsToU64 (ab 0 + 72#64) .full 0#64 ∗
       Movable64Sp3MovedArray middle k ∗
       Movable64Sp3Array (middle + BitVec.ofNat 64 (64 * k)) (xs2.drop k) ∗
       Movable64Sp3Array buff (xs2.take k) ∗
       ptsToUninit (buff + BitVec.ofNat 64 (64 * k)) (64 * rem) ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 46
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 middle,
           .int .w64 buff, .int .w64 (middle + BitVec.ofNat 64 (64 * xs2.length)),
           .int .w64 (BitVec.ofNat 64 (64 * k)), .int .w64 (BitVec.ofNat 64 k)] := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro k hk _
    have hkl : k < xs2.length := by omega
    let e := xs2[k]'hkl
    have hdrop : xs2.drop k = e :: xs2.drop (k + 1) := List.drop_eq_getElem_cons hkl
    rw [hdrop, mov64Sp3Array_cons,
        ptsToUninit_mov64Sp3_succ (buff + BitVec.ofNat 64 (64 * k)) r (by omega),
        ptsToUninit_mov64Sp3_split_fields]
    unfold Movable64Sp3At
    prog_steps_block
    refine Entails.trans (by sep_perm)
      (wpMergeOps_store_w128_zero_pair_at (middle + BitVec.ofNat 64 (64 * k) + 24#64)
        (middle + BitVec.ofNat 64 (64 * k) + 32#64) e.p3 e.c3 (by bv_omega) rfl rfl ?_)
    prog_steps_block
    refine Entails.trans (by sep_perm)
      (wpMergeOps_store_w128_zero_pair_at (middle + BitVec.ofNat 64 (64 * k) + 40#64)
        (middle + BitVec.ofNat 64 (64 * k) + 48#64) e.p5 e.c5 (by bv_omega) rfl rfl ?_)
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
    have hNextOff := bv64_add_64_ofNat k
    have hNextCnt := bv64_add_1_ofNat k
    cases r with
    | zero =>
      have hk1 : k + 1 = xs2.length := by omega
      have hEqSrc : middle + BitVec.ofNat 64 (64 * k) + 64#64 =
          middle + BitVec.ofNat 64 (64 * xs2.length) := by rw [bv64_add_64_succ, hk1]
      prog_branch_false
      prog_steps_block
      rw [hNextOff, hNextCnt, hk1, List.drop_length, mov64Sp3Array_nil, ptsToUninit_zero]
      have htake : xs2.take k ++ [e] = xs2 := by
        have := take_succ_eq_snoc xs2 hkl; rw [hk1, List.take_length] at this; exact this.symm
      refine Entails.trans ?_ hCont
      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
      simp only [↓reduceDIte]
      ipm enter as [h72, hDw7, hS40, hS48, hDc5, hDp5, hS24, hS32, hDc3, hDp3, hDw2, hS0,
                    hDc0, hDp0, hMov, hSw2, hSw7, hSpad, hDropEmp, hBufPre, hDpad, hUnEmp, hF]
      ipm ctx clear [hDropEmp, hUnEmp]
      ipm have hMovSlot consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
        (mov64Sp3_zeroed128_to_movedAt (middle + BitVec.ofNat 64 (64 * k)) e)
      ipm have hDstSlot consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstEq)
      ipm have hMovAll consuming [hMov, hMovSlot] by
        (Entails.of_eq (mov64Sp3MovedArray_snoc middle k).symm)
      ipm have hBufAll consuming [hBufPre, hDstSlot] by (by
        have h := mov64Sp3Array_snoc buff (xs2.take k) e
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl), htake] at h
        exact Entails.of_eq h.symm)
      rw [← hk1]; ipm frame!
    | succ r' =>
      have hNeSrc : middle + BitVec.ofNat 64 (64 * k) + 64#64 ≠
          middle + BitVec.ofNat 64 (64 * xs2.length) := by
        rw [bv64_add_64_succ]
        exact bv64_ptr_ne middle (by omega) hLen56 (by omega)
      prog_branch_true
      rw [hNextOff, hNextCnt]
      refine Entails.trans ?_ (ih (k + 1) (by omega) (Nat.succ_pos r'))
      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
      ipm enter as [hDw7, hS40, hS48, hDc5, hDp5, hS24, hS32, hDc3, hDp3, hDw2, hS0,
                    hDc0, hDp0, h72, hMov, hSw2, hSw7, hSpad, hDrop, hBufPre, hDpad, hUnTail, hF]
      ipm have hMovSlot consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
        (mov64Sp3_zeroed128_to_movedAt (middle + BitVec.ofNat 64 (64 * k)) e)
      ipm have hDstSlot consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstEq)
      ipm have hMovAll consuming [hMov, hMovSlot] by
        (Entails.of_eq (mov64Sp3MovedArray_snoc middle k).symm)
      ipm have hBufAll consuming [hBufPre, hDstSlot] by (by
        have h := mov64Sp3Array_snoc buff (xs2.take k) e
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl), ← take_succ_eq_snoc xs2 hkl] at h
        exact Entails.of_eq h.symm)
      rw [bv64_add_64_succ middle k, bv64_add_64_succ buff k]
      ipm frame!

/-! ## 3. Framed Single-Element Backward Move-Assign Steps (`B97`, `B58`, `B52`) -/

private theorem wpMerge_B97_step {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fp buff dst src : BitVec 64} {e : Movable64Sp3Val} {F : SepProp}
    (hDone : src - 64#64 = buff →
      (Movable64Sp3MovedAt (src - 64#64) ∗ Movable64Sp3At (dst - 64#64) e ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 103 [.int .w64 fp])
    (hNext : src - 64#64 ≠ buff →
      (Movable64Sp3MovedAt (src - 64#64) ∗ Movable64Sp3At (dst - 64#64) e ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 97
          [.int .w64 fp, .int .w64 (src - 64#64), .int .w64 (dst - 64#64),
           .int .w64 buff, .int .w64 (dst - 64#64), .int .w64 (src - 64#64)]) :
    (Movable64Sp3At (src - 64#64) e ∗ Movable64Sp3MovedAt (dst - 64#64) ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 97
        [.int .w64 fp, .int .w64 src, .int .w64 dst,
         .int .w64 buff, .int .w64 dst, .int .w64 src] := by
  unfold Movable64Sp3MovedAt
  ipm enter as [hSrc, ⟨pure m, pure hm, hmAt⟩, hF]
  rcases hm with ⟨hm0, hm3, hm5⟩
  ipm exit
  unfold Movable64Sp3At
  rw [hm0, hm3, hm5]
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (src - 64#64) (src - 64#64 + 8#64)
      e.p0 e.c0 rfl (by simp [envGet, bv64_add_neg64]) rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (src - 64#64 + 24#64) (src - 64#64 + 32#64)
      e.p3 e.c3 (by bv_omega) (by simp [envGet, bv64_add_neg40]) rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (src - 64#64 + 40#64) (src - 64#64 + 48#64)
      e.p5 e.c5 (by bv_omega) (by simp [envGet, bv64_add_neg24]) rfl ?_)
  prog_steps_block
  prog_steps_block
  have hDstVal :
      (ptsToU64 (dst - 64#64) .full e.p0 ∗ ptsToU64 (dst - 64#64 + 8#64) .full e.c0 ∗
       ptsToU64 (dst - 64#64 + 16#64) .full e.w2 ∗ ptsToU64 (dst - 64#64 + 24#64) .full e.p3 ∗
       ptsToU64 (dst - 64#64 + 32#64) .full e.c3 ∗ ptsToU64 (dst - 64#64 + 40#64) .full e.p5 ∗
       ptsToU64 (dst - 64#64 + 48#64) .full e.c5 ∗ ptsToU32 (dst - 64#64 + 56#64) .full e.w7 ∗
       ptsToUninit (dst - 64#64 + 60#64) 4) = Movable64Sp3At (dst - 64#64) e := rfl
  rw [bv64_add_neg64 src, bv64_add_neg64 dst]
  by_cases hEq : src - 64#64 = buff
  · prog_branch_true
    refine Entails.trans ?_ (hDone hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hS8, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hS8, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed64_to_movedAt (src - 64#64) e)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!
  · prog_branch_false
    refine Entails.trans ?_ (hNext hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hS8, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hS8, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed64_to_movedAt (src - 64#64) e)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!

private theorem wpMerge_B58_step {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fp first cur1 buff dst cur2 : BitVec 64} {e2 : Movable64Sp3Val} {F : SepProp}
    (hDone : cur2 - 64#64 = buff →
      (Movable64Sp3MovedAt (cur2 - 64#64) ∗ Movable64Sp3At (dst - 64#64) e2 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 103 [.int .w64 fp])
    (hNext : cur2 - 64#64 ≠ buff →
      (Movable64Sp3MovedAt (cur2 - 64#64) ∗ Movable64Sp3At (dst - 64#64) e2 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 50
          [.int .w64 fp, .int .w64 first, .int .w64 cur1,
           .int .w64 buff, .int .w64 (dst - 64#64), .int .w64 (cur2 - 64#64)]) :
    (Movable64Sp3At (cur2 - 64#64) e2 ∗ Movable64Sp3MovedAt (dst - 64#64) ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 58
        [.int .w64 fp, .int .w64 first, .int .w64 cur1, .int .w64 buff,
         .int .w64 dst, .int .w64 (cur2 - 64#64), .int .w64 cur2] := by
  unfold Movable64Sp3MovedAt
  ipm enter as [hSrc, ⟨pure m, pure hm, hmAt⟩, hF]
  rcases hm with ⟨hm0, hm3, hm5⟩
  ipm exit
  unfold Movable64Sp3At
  rw [hm0, hm3, hm5]
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur2 - 64#64 + 24#64) (cur2 - 64#64 + 32#64)
      e2.p3 e2.c3 (by bv_omega) (by simp [envGet, bv64_add_neg40]) rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur2 - 64#64 + 40#64) (cur2 - 64#64 + 48#64)
      e2.p5 e2.c5 (by bv_omega) (by simp [envGet, bv64_add_neg24]) rfl ?_)
  prog_steps_block
  prog_steps_block
  prog_steps_block
  have hDstVal :
      (ptsToU64 (dst - 64#64) .full e2.p0 ∗ ptsToU64 (dst - 64#64 + 8#64) .full e2.c0 ∗
       ptsToU64 (dst - 64#64 + 16#64) .full e2.w2 ∗ ptsToU64 (dst - 64#64 + 24#64) .full e2.p3 ∗
       ptsToU64 (dst - 64#64 + 32#64) .full e2.c3 ∗ ptsToU64 (dst - 64#64 + 40#64) .full e2.p5 ∗
       ptsToU64 (dst - 64#64 + 48#64) .full e2.c5 ∗ ptsToU32 (dst - 64#64 + 56#64) .full e2.w7 ∗
       ptsToUninit (dst - 64#64 + 60#64) 4) = Movable64Sp3At (dst - 64#64) e2 := rfl
  by_cases hEq : cur2 - 64#64 = buff
  · prog_branch_true
    refine Entails.trans ?_ (hDone hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed128_to_movedAt (cur2 - 64#64) e2)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!
  · prog_branch_false
    refine Entails.trans ?_ (hNext hEq)
    ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                  hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
    ipm ctx clear [hEmp]
    ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
      (mov64Sp3_zeroed128_to_movedAt (cur2 - 64#64) e2)
    ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
    ipm frame!

private theorem wpMerge_B52_step {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fp first cur1 buff dst cur2 : BitVec 64} {e1 : Movable64Sp3Val} {F : SepProp}
    (hNe : cur2 ≠ buff)
    (hNext :
      (Movable64Sp3MovedAt (cur1 - 64#64) ∗ Movable64Sp3At (dst - 64#64) e1 ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 50
          [.int .w64 fp, .int .w64 first, .int .w64 (cur1 - 64#64),
           .int .w64 buff, .int .w64 (dst - 64#64), .int .w64 cur2]) :
    (Movable64Sp3At (cur1 - 64#64) e1 ∗ Movable64Sp3MovedAt (dst - 64#64) ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 52
        [.int .w64 fp, .int .w64 first, .int .w64 cur1, .int .w64 buff,
         .int .w64 dst, .int .w64 (cur1 - 64#64), .int .w64 cur2] := by
  unfold Movable64Sp3MovedAt
  ipm enter as [hSrc, ⟨pure m, pure hm, hmAt⟩, hF]
  rcases hm with ⟨hm0, hm3, hm5⟩
  ipm exit
  unfold Movable64Sp3At
  rw [hm0, hm3, hm5]
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur1 - 64#64 + 24#64) (cur1 - 64#64 + 32#64)
      e1.p3 e1.c3 (by bv_omega) (by simp [envGet, bv64_add_neg40]) rfl ?_)
  prog_steps_block
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpMergeOps_store_w128_zero_pair_at (cur1 - 64#64 + 40#64) (cur1 - 64#64 + 48#64)
      e1.p5 e1.c5 (by bv_omega) (by simp [envGet, bv64_add_neg24]) rfl ?_)
  prog_steps_block
  prog_steps_block
  prog_steps_block
  prog_branch_false
  have hDstVal :
      (ptsToU64 (dst - 64#64) .full e1.p0 ∗ ptsToU64 (dst - 64#64 + 8#64) .full e1.c0 ∗
       ptsToU64 (dst - 64#64 + 16#64) .full e1.w2 ∗ ptsToU64 (dst - 64#64 + 24#64) .full e1.p3 ∗
       ptsToU64 (dst - 64#64 + 32#64) .full e1.c3 ∗ ptsToU64 (dst - 64#64 + 40#64) .full e1.p5 ∗
       ptsToU64 (dst - 64#64 + 48#64) .full e1.c5 ∗ ptsToU32 (dst - 64#64 + 56#64) .full e1.w7 ∗
       ptsToUninit (dst - 64#64 + 60#64) 4) = Movable64Sp3At (dst - 64#64) e1 := rfl
  refine Entails.trans ?_ hNext
  ipm enter as [hDw7, hDc5, hDp5, hS40, hS48, hDc3, hDp3, hS24, hS32, hDw2, hDc0,
                hDp0, hS0, hEmp, hSw2, hSw7, hSpad, hDpad, hF]
  ipm ctx clear [hEmp]
  ipm have hSM consuming [hS0, hSw2, hS24, hS32, hS40, hS48, hSw7, hSpad] by
    (mov64Sp3_zeroed128_to_movedAt (cur1 - 64#64) e1)
  ipm have hDV consuming [hDp0, hDc0, hDw2, hDp3, hDc3, hDp5, hDc5, hDw7, hDpad] by (Entails.of_eq hDstVal)
  ipm frame!

/-! ## 4. Backward Tail-Copy Loop (`B97`) & Merge Loop (`B50`) -/

private theorem wpMerge_B97_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs2 merged : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen2Le : xs2.length ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < xs2.length → buff ≠ 0#64)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗ Movable64Sp3Array first merged ∗ cmpMem)) :
    ∀ (j : Nat) (out : List Movable64Sp3Val),
      0 < j → j ≤ xs2.length → xs2.take j ++ out = merged →
      (ptsToUninit (ab 0) 40 ∗
       ptsToU64 (ab 0 + 40#64) .full s40 ∗
       ptsToU64 (ab 0 + 48#64) .full s48 ∗
       ptsToU64 (ab 0 + 56#64) .full buff ∗
       ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs2.length) ∗
       Movable64Sp3MovedArray first j ∗
       Movable64Sp3Array (first + BitVec.ofNat 64 (64 * j)) out ∗
       Movable64Sp3Array buff (xs2.take j) ∗
       Movable64Sp3MovedArray (buff + BitVec.ofNat 64 (64 * j)) (xs2.length - j) ∗
       ptsToUninit (buff + BitVec.ofNat 64 (64 * xs2.length)) (64 * (buffSize - xs2.length)) ∗
       cmpMem) ⊢
        wpMergeBlk ext onExit d ab post 97
          [.int .w64 (ab 0 + 80#64),
           .int .w64 (buff + BitVec.ofNat 64 (64 * j)),
           .int .w64 (first + BitVec.ofNat 64 (64 * j)),
           .int .w64 buff,
           .int .w64 (first + BitVec.ofNat 64 (64 * j)),
           .int .w64 (buff + BitVec.ofNat 64 (64 * j))] := by
  intro j
  induction j with
  | zero => intro _ h; omega
  | succ k ih =>
    intro out _ hkLe hOut
    have hkl : k < xs2.length := by omega
    let e := xs2[k]'hkl
    have htake : xs2.take (k + 1) = xs2.take k ++ [e] := take_succ_eq_snoc xs2 hkl
    have hSrcSub : buff + BitVec.ofNat 64 (64 * (k + 1)) - 64#64 = buff + BitVec.ofNat 64 (64 * k) :=
      bv64_sub_64_succ buff k
    have hDstSub : first + BitVec.ofNat 64 (64 * (k + 1)) - 64#64 = first + BitVec.ofNat 64 (64 * k) :=
      bv64_sub_64_succ first k
    rw [mov64Sp3MovedArray_snoc first k, htake, mov64Sp3Array_snoc buff (xs2.take k) e,
        List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl)]
    refine Entails.trans (by rw [← hSrcSub, ← hDstSub]; sep_perm)
      (wpMerge_B97_step (e := e) (F := ptsToUninit (ab 0) 40 ∗
        ptsToU64 (ab 0 + 40#64) .full s40 ∗ ptsToU64 (ab 0 + 48#64) .full s48 ∗
        ptsToU64 (ab 0 + 56#64) .full buff ∗ ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs2.length) ∗
        Movable64Sp3MovedArray first k ∗ Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (k + 1))) out ∗
        Movable64Sp3Array buff (xs2.take k) ∗
        Movable64Sp3MovedArray (buff + BitVec.ofNat 64 (64 * (k + 1))) (xs2.length - (k + 1)) ∗
        ptsToUninit (buff + BitVec.ofNat 64 (64 * xs2.length)) (64 * (buffSize - xs2.length)) ∗ cmpMem)
      ?_ ?_)
    · intro hEqB
      rw [hSrcSub] at hEqB
      have hk0 : k = 0 := by
        by_cases h : k = 0
        · exact h
        · exact False.elim (bv64_ptr_ne buff (i := k) (j := 0) (by omega) (by omega) h (by simpa using hEqB))
      subst hk0
      rw [hSrcSub, hDstSub, mov64Sp3MovedArray_zero, List.take_zero, mov64Sp3Array_nil]
      simp only [Nat.mul_zero, BitVec.add_zero]
      have hOutE : e :: out = merged := by simpa [htake] using hOut
      refine Entails.trans ?_ (wpMerge_B103 (s40 := s40) (s48 := s48)
        hExt hBound hLen2Le hBuff56 hBufNz
        (P := Movable64Sp3Array first (e :: out) ∗ cmpMem)
        (Q := Movable64Sp3Array first merged ∗ cmpMem)
        (by rw [hOutE]; exact Entails.refl _) hEq)
      ipm enter as [hSM, hDV, h0, h40, h48, h56, h64, h72, hM0, hOutOld, hB0, hBufMov, hUnTail, hCmp]
      ipm ctx clear [hM0, hB0]
      ipm have hMovAll consuming [hSM, hBufMov] by (by
        have hsub : xs2.length = (xs2.length - 1) + 1 := by omega
        have h := mov64Sp3MovedArray_succ buff (xs2.length - 1)
        rw [← hsub] at h
        simpa [bv64_add_64_succ] using Entails.of_eq h.symm)
      ipm have hOutAll consuming [hDV, hOutOld] by (by
        simpa [mov64Sp3Array_cons] using Entails.refl (Movable64Sp3Array first (e :: out)))
      ipm frame!
    · intro hNeB
      rw [hSrcSub] at hNeB ⊢
      rw [hDstSub]
      have hkPos : 0 < k := by
        cases k with
        | zero => simp at hNeB
        | succ k' => exact Nat.succ_pos k'
      have hOut' : xs2.take k ++ (e :: out) = merged := by
        rw [htake, List.append_assoc] at hOut; simpa using hOut
      refine Entails.trans ?_ (ih (e :: out) hkPos (by omega) hOut')
      ipm enter as [hSM, hDV, h0, h40, h48, h56, h64, h72, hMovPre, hOutOld, hBufPre, hBufMov, hUnTail, hCmp]
      ipm have hMovAll consuming [hSM, hBufMov] by (by
        have hsub : xs2.length - k = (xs2.length - (k + 1)) + 1 := by omega
        have h := mov64Sp3MovedArray_succ (buff + BitVec.ofNat 64 (64 * k)) (xs2.length - (k + 1))
        rw [← hsub, bv64_add_64_succ] at h
        exact Entails.of_eq h.symm)
      ipm have hOutAll consuming [hDV, hOutOld] by (by
        have h := mov64Sp3Array_cons (first + BitVec.ofNat 64 (64 * k)) e out
        rw [bv64_add_64_succ] at h
        exact Entails.of_eq h.symm)
      ipm frame!

private theorem wpMerge_B50_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen2Le : xs2.length ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < xs2.length → buff ≠ 0#64)
    (hSort1 : SortedBy lt xs1) (hSort2 : SortedBy lt xs2)
    (hVal1 : ∀ x ∈ xs1, valid x) (hVal2 : ∀ x ∈ xs2, valid x)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      ptsToUninit buff (64 * buffSize) ∗
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)) :
    ∀ (fuel i j : Nat) (out : List Movable64Sp3Val),
      i + j ≤ fuel → i ≤ xs1.length → 0 < j → j ≤ xs2.length →
      stableMerge lt (xs1.take i) (xs2.take j) ++ out = stableMerge lt xs1 xs2 →
      (ptsToUninit (ab 0) 40 ∗
       ptsToU64 (ab 0 + 40#64) .full s40 ∗
       ptsToU64 (ab 0 + 48#64) .full s48 ∗
       ptsToU64 (ab 0 + 56#64) .full buff ∗
       ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs2.length) ∗
       Movable64Sp3Array first (xs1.take i) ∗
       Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * i)) j ∗
       Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (i + j))) out ∗
       Movable64Sp3Array buff (xs2.take j) ∗
       Movable64Sp3MovedArray (buff + BitVec.ofNat 64 (64 * j)) (xs2.length - j) ∗
       ptsToUninit (buff + BitVec.ofNat 64 (64 * xs2.length)) (64 * (buffSize - xs2.length)) ∗
       cmpMem) ⊢
        wpMergeBlk ext onExit d ab post 50
          [.int .w64 (ab 0 + 80#64), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (64 * i)),
           .int .w64 buff,
           .int .w64 (first + BitVec.ofNat 64 (64 * (i + j))),
           .int .w64 (buff + BitVec.ofNat 64 (64 * j))] := by
  intro fuel
  induction fuel with
  | zero => intro i j _ hf _ hj; omega
  | succ f ih =>
    intro i j out hFuel hiLe hjPos hjLe hInv
    prog_steps_block
    cases i with
    | zero =>
      prog_branch_true
      prog_steps_block
      have hNe : buff ≠ buff + BitVec.ofNat 64 (64 * j) := by
        simpa using bv64_ptr_ne buff (i := 0) (j := j) (by omega) (by omega) (by omega)
      prog_branch_false
      prog_steps_block
      have hOutM : xs2.take j ++ out = stableMerge lt xs1 xs2 := by
        simpa [stableMerge_nil_left] using hInv
      simp only [Nat.zero_add]
      refine Entails.trans ?_ (wpMerge_B97_loop (s40 := s40) (s48 := s48)
        hExt hBound hLen2Le hBuff56 hBufNz hEq j out hjPos hjLe hOutM)
      rw [List.take_zero, mov64Sp3Array_nil]
      simp only [Nat.mul_zero, BitVec.add_zero]
      ipm enter as [h0, h40, h48, h56, h64, h72, hEmp, hMov, hOut, hBuf, hBufMov, hUn, hCmp]
      ipm ctx clear [hEmp]
      ipm frame!
    | succ i' =>
      have hNeI : first + BitVec.ofNat 64 (64 * (i' + 1)) ≠ first := by
        simpa using bv64_ptr_ne first (i := i' + 1) (j := 0) (by omega) (by omega) (by omega)
      prog_branch_false
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hi'lt : i' < xs1.length := by omega
      have hj'lt : j' < xs2.length := by omega
      let e1 := xs1[i']'hi'lt
      let e2 := xs2[j']'hj'lt
      have htake1 : xs1.take (i' + 1) = xs1.take i' ++ [e1] := take_succ_eq_snoc xs1 hi'lt
      have htake2 : xs2.take (j' + 1) = xs2.take j' ++ [e2] := take_succ_eq_snoc xs2 hj'lt
      have hp1Sub : first + BitVec.ofNat 64 (64 * (i' + 1)) - 64#64 = first + BitVec.ofNat 64 (64 * i') :=
        bv64_sub_64_succ first i'
      have hp2Sub : buff + BitVec.ofNat 64 (64 * (j' + 1)) - 64#64 = buff + BitVec.ofNat 64 (64 * j') :=
        bv64_sub_64_succ buff j'
      have hDstSub : first + BitVec.ofNat 64 (64 * (i' + 1 + (j' + 1))) - 64#64 =
          first + BitVec.ofNat 64 (64 * (i' + j' + 1)) := by
        have h : i' + 1 + (j' + 1) = (i' + j' + 1) + 1 := by omega
        rw [h]; exact bv64_sub_64_succ first (i' + j' + 1)
      rw [htake1, mov64Sp3Array_snoc first (xs1.take i') e1,
          List.length_take, Nat.min_eq_left (Nat.le_of_lt hi'lt),
          htake2, mov64Sp3Array_snoc buff (xs2.take j') e2,
          List.length_take, Nat.min_eq_left (Nat.le_of_lt hj'lt),
          mov64Sp3MovedArray_snoc (first + BitVec.ofNat 64 (64 * (i' + 1))) j']
      have hDstAddr : first + BitVec.ofNat 64 (64 * (i' + 1)) + BitVec.ofNat 64 (64 * j') =
          first + BitVec.ofNat 64 (64 * (i' + j' + 1)) := by
        rw [bv64_add_64_mul]; congr 2; omega
      rw [hDstAddr]
      prog_steps_block
      refine Entails.trans (by sep_perm)
        (wpMergeOps_call_cmp hExt (pA := buff + BitVec.ofNat 64 (64 * j'))
          (pB := first + BitVec.ofNat 64 (64 * i')) (eA := e2) (eB := e1)
          (by simp [envGetList, envGet, hp2Sub, hp1Sub])
          (hVal2 e2 (List.getElem_mem hj'lt))
          (hVal1 e1 (List.getElem_mem hi'lt))
          fun r0 hr0 => ?_)
      prog_steps_block
      cases hlt : lt e2 e1
      · -- lt e2 e1 = false -> B58_step
        have hEq0 : ((r0 &&& 1#64) == 0#64) = true := by rw [bv64_and1_eq0_iff, hr0, hlt]; rfl
        prog_branch_true
        have hInv' : stableMerge lt (xs1.take (i' + 1)) (xs2.take j') ++ (e2 :: out) =
            stableMerge lt xs1 xs2 := by
          have hsnoc := stableMerge_snoc_ge hord (xs := xs1.take i') (ys := xs2.take j')
            (x := e1) (y := e2) (by rw [← htake1]; exact sortedBy_take hSort1 (i' + 1)) hlt
          rw [← htake1, ← htake2] at hsnoc
          rw [hsnoc, List.append_assoc] at hInv; simpa using hInv
        refine Entails.trans (by rw [← hp2Sub, ← hDstSub]; sep_perm)
          (wpMerge_B58_step (e2 := e2) (F := Movable64Sp3At (first + BitVec.ofNat 64 (64 * i')) e1 ∗
            cmpMem ∗ ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full s40 ∗
            ptsToU64 (ab 0 + 48#64) .full s48 ∗ ptsToU64 (ab 0 + 56#64) .full buff ∗
            ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs2.length) ∗
            Movable64Sp3Array first (xs1.take i') ∗
            Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * (i' + 1))) j' ∗
            Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (i' + 1 + (j' + 1)))) out ∗
            Movable64Sp3Array buff (xs2.take j') ∗
            Movable64Sp3MovedArray (buff + BitVec.ofNat 64 (64 * (j' + 1))) (xs2.length - (j' + 1)) ∗
            ptsToUninit (buff + BitVec.ofNat 64 (64 * xs2.length)) (64 * (buffSize - xs2.length)))
          ?_ ?_)
        · intro hEqB
          rw [hp2Sub] at hEqB
          have hj0 : j' = 0 := by
            by_cases h : j' = 0
            · exact h
            · exact False.elim (bv64_ptr_ne buff (i := j') (j := 0) (by omega) (by omega) h (by simpa using hEqB))
          subst hj0
          rw [hp2Sub, hDstSub, mov64Sp3MovedArray_zero, List.take_zero, mov64Sp3Array_nil]
          simp only [Nat.mul_zero, BitVec.add_zero]
          have hM : xs1.take (i' + 1) ++ (e2 :: out) = stableMerge lt xs1 xs2 := by
            simpa [stableMerge_nil_right] using hInv'
          refine Entails.trans ?_ (wpMerge_B103 (s40 := s40) (s48 := s48)
            hExt hBound hLen2Le hBuff56 hBufNz
            (P := Movable64Sp3Array first (xs1.take (i' + 1) ++ (e2 :: out)) ∗ cmpMem)
            (Q := Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)
            (by rw [hM]; exact Entails.refl _) hEq)
          ipm enter as [hSM, hDV, h1V, hCmp, h0, h40, h48, h56, h64, h72, hLPre, hH0, hOutOld, hB0, hBufMov, hUnTail]
          ipm ctx clear [hH0, hB0]
          ipm have hMovAll consuming [hSM, hBufMov] by (by
            have hsub : xs2.length = (xs2.length - 1) + 1 := by omega
            have h := mov64Sp3MovedArray_succ buff (xs2.length - 1); rw [← hsub] at h
            simpa [bv64_add_64_succ] using Entails.of_eq h.symm)
          ipm have hOutAll consuming [hDV, hOutOld] by (by
            have h := mov64Sp3Array_cons (first + BitVec.ofNat 64 (64 * (i' + 1))) e2 out
            rw [bv64_add_64_succ] at h
            simpa [Nat.add_zero] using Entails.of_eq h.symm)
          ipm have hLeftAll consuming [hLPre, h1V] by (by
            have h := mov64Sp3Array_snoc first (xs1.take i') e1
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi'lt), ← htake1] at h
            exact Entails.of_eq h.symm)
          ipm have hFull consuming [hLeftAll, hOutAll] by (by
            have h := mov64Sp3Array_append first (xs1.take (i' + 1)) (e2 :: out)
            rw [List.length_take, Nat.min_eq_left hiLe] at h
            exact Entails.of_eq h.symm)
          ipm frame!
        · intro hNeB
          rw [hp2Sub] at hNeB ⊢
          rw [hDstSub]
          have hjPos' : 0 < j' := by
            cases j' with
            | zero => simp at hNeB
            | succ j'' => exact Nat.succ_pos j''
          have hIdx : i' + j' + 1 = i' + 1 + j' := by omega
          rw [hIdx]
          refine Entails.trans ?_ (ih (i' + 1) j' (e2 :: out) (by omega) hiLe hjPos' (by omega) hInv')
          ipm enter as [hSM, hDV, h1V, hCmp, h0, h40, h48, h56, h64, h72, hLPre, hHole, hOutOld, hBufPre, hBufMov, hUnTail]
          ipm have hMovAll consuming [hSM, hBufMov] by (by
            have hsub : xs2.length - j' = (xs2.length - (j' + 1)) + 1 := by omega
            have h := mov64Sp3MovedArray_succ (buff + BitVec.ofNat 64 (64 * j')) (xs2.length - (j' + 1))
            rw [← hsub, bv64_add_64_succ] at h; exact Entails.of_eq h.symm)
          ipm have hOutAll consuming [hDV, hOutOld] by (by
            have h := mov64Sp3Array_cons (first + BitVec.ofNat 64 (64 * (i' + 1 + j'))) e2 out
            rw [bv64_add_64_succ] at h
            have h1 : i' + 1 + j' + 1 = i' + 1 + (j' + 1) := by omega
            rw [h1] at h; exact Entails.of_eq h.symm)
          ipm have hLeftAll consuming [hLPre, h1V] by (by
            have h := mov64Sp3Array_snoc first (xs1.take i') e1
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi'lt), ← htake1] at h
            exact Entails.of_eq h.symm)
          ipm frame!
      · -- lt e2 e1 = true -> B52_step
        have hNe0 : ((r0 &&& 1#64) == 0#64) = false := by rw [bv64_and1_eq0_iff, hr0, hlt]; rfl
        prog_branch_false
        have hNeJ : buff + BitVec.ofNat 64 (64 * (j' + 1)) ≠ buff := by
          simpa using bv64_ptr_ne buff (i := j' + 1) (j := 0) (by omega) (by omega) (by omega)
        have hInv' : stableMerge lt (xs1.take i') (xs2.take (j' + 1)) ++ (e1 :: out) =
            stableMerge lt xs1 xs2 := by
          have hsnoc := stableMerge_snoc_lt hord (xs := xs1.take i') (ys := xs2.take j')
            (x := e1) (y := e2) (by rw [← htake2]; exact sortedBy_take hSort2 (j' + 1)) hlt
          rw [← htake1, ← htake2] at hsnoc
          rw [hsnoc, List.append_assoc] at hInv; simpa using hInv
        refine Entails.trans (by rw [← hp1Sub, ← hDstSub]; sep_perm)
          (wpMerge_B52_step (e1 := e1) (F := Movable64Sp3At (buff + BitVec.ofNat 64 (64 * j')) e2 ∗
            cmpMem ∗ ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full s40 ∗
            ptsToU64 (ab 0 + 48#64) .full s48 ∗ ptsToU64 (ab 0 + 56#64) .full buff ∗
            ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 xs2.length) ∗
            Movable64Sp3Array first (xs1.take i') ∗
            Movable64Sp3MovedArray (first + BitVec.ofNat 64 (64 * (i' + 1))) j' ∗
            Movable64Sp3Array (first + BitVec.ofNat 64 (64 * (i' + 1 + (j' + 1)))) out ∗
            Movable64Sp3Array buff (xs2.take j') ∗
            Movable64Sp3MovedArray (buff + BitVec.ofNat 64 (64 * (j' + 1))) (xs2.length - (j' + 1)) ∗
            ptsToUninit (buff + BitVec.ofNat 64 (64 * xs2.length)) (64 * (buffSize - xs2.length)))
          hNeJ ?_)
        rw [hp1Sub, hDstSub]
        have hIdx : i' + j' + 1 = i' + (j' + 1) := by omega
        rw [hIdx]
        refine Entails.trans ?_ (ih i' (j' + 1) (e1 :: out) (by omega) (by omega) (Nat.succ_pos j') hjLe hInv')
        ipm enter as [hSM, hDV, h2V, hCmp, h0, h40, h48, h56, h64, h72, hLPre, hHole, hOutOld, hBufPre, hBufMov, hUnTail]
        ipm have hHoleAll consuming [hSM, hHole] by (by
          have h := mov64Sp3MovedArray_succ (first + BitVec.ofNat 64 (64 * i')) j'
          rw [bv64_add_64_succ] at h; exact Entails.of_eq h.symm)
        ipm have hOutAll consuming [hDV, hOutOld] by (by
          have h := mov64Sp3Array_cons (first + BitVec.ofNat 64 (64 * (i' + (j' + 1)))) e1 out
          rw [bv64_add_64_succ] at h
          have h1 : i' + (j' + 1) + 1 = i' + 1 + (j' + 1) := by omega
          rw [h1] at h; exact Entails.of_eq h.symm)
        ipm have hBufAll consuming [hBufPre, h2V] by (by
          have h := mov64Sp3Array_snoc buff (xs2.take j') e2
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj'lt), ← htake2] at h
          exact Entails.of_eq h.symm)
        ipm frame!

/-- Entry point `B44` for backward buffered merge (`len1 > len2`, `0 < len2 ≤ buffSize`). -/
theorem wpMerge_B44 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen2Pos : 0 < xs2.length)
    (hLen2Le : xs2.length ≤ buffSize) (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < buffSize → buff ≠ 0#64)
    (hSort1 : SortedBy lt xs1) (hSort2 : SortedBy lt xs2)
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
      wpMergeBlk ext onExit d ab post 44
        [.int .w64 (ab 0 + 80#64), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
         .int .w64 buff,
         .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)))] := by
  let middle := first + BitVec.ofNat 64 (64 * xs1.length)
  have hLast : first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) =
      middle + BitVec.ofNat 64 (64 * xs2.length) :=
    (bv64_add_64_mul first xs1.length xs2.length).symm
  have hNe : middle ≠ first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) :=
    bv64_ptr_ne first (i := xs1.length) (j := xs1.length + xs2.length) (by omega) hLen56 (by omega)
  prog_steps_block
  prog_branch_false
  prog_steps_block
  rw [hLast, mov64Sp3Array_append, ptsToUninit_mov64Sp3_split_at buff xs2.length buffSize hLen2Le (by omega)]
  have hLoop := wpMerge_B46_loop (ext := ext) (onExit := onExit) (d := d) (ab := ab) (post := post)
    (first := first) (middle := middle) (buff := buff) (xs2 := xs2)
    (F := ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full s40 ∗
          ptsToU64 (ab 0 + 48#64) .full s48 ∗ ptsToU64 (ab 0 + 56#64) .full buff ∗
          ptsToU64 (ab 0 + 64#64) .full (ab 0 + 72#64) ∗
          Movable64Sp3Array first xs1 ∗
          ptsToUninit (buff + BitVec.ofNat 64 (64 * xs2.length)) (64 * (buffSize - xs2.length)) ∗
          cmpMem)
    (by omega) ?_ xs2.length 0 (by omega) hLen2Pos
  · refine Entails.trans ?_ hLoop
    rw [mov64Sp3MovedArray_zero, List.drop_zero, List.take_zero, mov64Sp3Array_nil]
    simp only [Nat.mul_zero, BitVec.add_zero]
    ipm frame!
  · rw [← hLast]
    have h50 := wpMerge_B50_loop (onExit := onExit) (d := d) (s40 := s40) (s48 := s48)
      hord hExt hBound hLen56 hLen2Le hBuff56
      (fun h => hBufNz (by omega)) hSort1 hSort2 hVal1 hVal2 hEq
      (xs1.length + xs2.length) xs1.length xs2.length [] (Nat.le_refl _) (Nat.le_refl _)
      hLen2Pos (Nat.le_refl _) (by simp)
    refine Entails.trans ?_ h50
    rw [List.take_length, List.take_length, mov64Sp3Array_nil, Nat.sub_self, mov64Sp3MovedArray_zero]
    ipm frame!

end VerifiedLibraries.Libcxx.Sort

end
