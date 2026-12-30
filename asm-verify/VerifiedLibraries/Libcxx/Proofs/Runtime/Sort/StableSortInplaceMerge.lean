/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
import ProofLib.Arm64.Logic
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5
import VerifiedLibraries.Libcxx.Generated.StdInplaceMergeMov64Sp3Decomp
import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeBufBack
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeBuffered
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeRotate
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMergeSplit

/-!
# Placement-Generic Proof of `std::__1::__inplace_merge<..., Movable64Sp3*>`

Proves functional correctness and memory safety of `std::__1::__inplace_merge` on `Movable64Sp3`
using ProofLib V5 Tier 0 (`MidProg`) with depth-indexed self-recursion (`wpProgCallN` +
`Arm64ProgLinkedDepth`) and live-only veneer assumptions (`StdInplaceMergeMov64Sp3LiveVeneersLoaded`).

Exports:
- `VerifiedLibraries.Libcxx.Sort.libcxx_std_inplace_merge_mov64_sp3_fnSpecAt`
- `VerifiedLibraries.Libcxx.Sort.libcxx_std_inplace_merge_mov64_sp3_abi_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdInplaceMergeMov64Sp3Decomp

/-! ## 1. Pure & Framing Helpers -/

private theorem sortedBy_append_left {α : Type} {lt : α → α → Bool} {a b : List α}
    (h : SortedBy lt (a ++ b)) : SortedBy lt a :=
  (List.pairwise_append.mp h).1

private theorem sortedBy_append_right {α : Type} {lt : α → α → Bool} {a b : List α}
    (h : SortedBy lt (a ++ b)) : SortedBy lt b :=
  (List.pairwise_append.mp h).2.1

private theorem bv64_rightSize_eq {len1 len2 a1 b1 a2 b2 : Nat}
    (h1 : a1 + a2 = len1) (h2 : b1 + b2 = len2) :
    BitVec.ofNat 64 len2 - (BitVec.ofNat 64 a1 + BitVec.ofNat 64 b1) + BitVec.ofNat 64 len1 =
      BitVec.ofNat 64 (a2 + b2) := by
  have h1' : BitVec.ofNat 64 len1 = BitVec.ofNat 64 a1 + BitVec.ofNat 64 a2 := by
    rw [← h1, BitVec.ofNat_add]
  have h2' : BitVec.ofNat 64 len2 = BitVec.ofNat 64 b1 + BitVec.ofNat 64 b2 := by
    rw [← h2, BitVec.ofNat_add]
  rw [h1', h2', BitVec.ofNat_add]
  bv_omega

private theorem bv64_sub_ofNat {a b : Nat} (hba : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have ha : a = b + (a - b) := by omega
  conv => lhs; rw [ha, BitVec.ofNat_add]
  bv_omega

private theorem wpMerge_B43_framed {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {s40 s48 first buff : BitVec 64} {buffSize : Nat}
    {xs1 xs2 : List Movable64Sp3Val} {F : SepProp}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen56 : xs1.length + xs2.length < 2 ^ 56)
    (hLen2Pos : 0 < xs2.length)
    (hFit : xs1.length ≤ buffSize ∨ xs2.length ≤ buffSize)
    (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < buffSize → buff ≠ 0#64)
    (hSort1 : SortedBy lt xs1) (hSort2 : SortedBy lt xs2)
    (hVal1 : ∀ x ∈ xs1, valid x) (hVal2 : ∀ x ∈ xs2, valid x)
    (hRet104 : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
      ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F)) :
    (MergeFrame ab s40 s48 ∗
     Movable64Sp3Array first (xs1 ++ xs2) ∗
     ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) ⊢
      wpMergeBlk ext onExit d ab post 43
        [.int .w64 (ab 0 + 80#64), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
         .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 buff,
         .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
         .int .w64 (BitVec.ofNat 64 xs2.length)] := by
  let postIn : List Val → SepProp := fun vs =>
    if vs = [] then
      |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
        ptsToUninit buff (64 * buffSize) ∗
        Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗ cmpMem)
    else ⌜False⌝
  have hInner := wpMerge_B43 (ext := ext) (onExit := onExit) (d := d) hord hExt
    (ab := ab) (post := postIn) (s40 := s40) (s48 := s48) (first := first) (buff := buff)
    (buffSize := buffSize) (xs1 := xs1) (xs2 := xs2)
    hBound hLen56 hLen2Pos hFit hBuff56 hBufNz hSort1 hSort2 hVal1 hVal2 rfl
  have hMono : ∀ vs, (postIn vs ∗ F) ⊢ post vs := by
    intro vs
    by_cases hvs : vs = []
    · subst hvs
      dsimp only [postIn]
      rw [hRet104]
      refine Entails.trans (bupd_frame_r _ F) (bupd_mono ?_)
      sep_perm
    · dsimp only [postIn]
      simp only [hvs, ↓reduceIte]
      exact pure_sepConj_elim_left False.elim
  refine Entails.trans (by sep_perm :
    (MergeFrame ab s40 s48 ∗ Movable64Sp3Array first (xs1 ++ xs2) ∗
      ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) ⊢
    ((MergeFrame ab s40 s48 ∗ Movable64Sp3Array first (xs1 ++ xs2) ∗
      ptsToUninit buff (64 * buffSize) ∗ cmpMem) ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left F hInner) ?_
  refine Entails.trans (wpBlockTerm_frame_r (A := inplaceMergeArch ext onExit d) F
    (hSys := fun R nr a k => arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } (fun o _ => onExit o) R nr a k)) ?_
  exact wpBlockTerm_mono_sep hMono hMono

/-! ## 2. Prefix-Strip Loop (`B6 → B7 → {B6, B8 → B104}` or `B6 → B9`) -/

private theorem wpMerge_B6_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {buff : BitVec 64} {buffSize : Nat} {xs2 : List Movable64Sp3Val}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hLen2Pos : 0 < xs2.length) (hVal2 : ∀ x ∈ xs2, valid x) :
    ∀ (xs1 : List Movable64Sp3Val) (first s48 : BitVec 64) (F : SepProp),
      xs1.length + xs2.length < 2 ^ 56 →
      0 < xs1.length →
      SortedBy lt xs1 →
      (∀ x ∈ xs1, valid x) →
      post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
        Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
        ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) →
      (∀ (f' : BitVec 64) (ys1 : List Movable64Sp3Val) (F' : SepProp),
        (hLenY : 0 < ys1.length) →
        ys1.length ≤ xs1.length →
        f' + BitVec.ofNat 64 (64 * ys1.length) = first + BitVec.ofNat 64 (64 * xs1.length) →
        lt (xs2[0]'hLen2Pos) (ys1[0]'hLenY) = true →
        SortedBy lt ys1 →
        (∀ x ∈ ys1, valid x) →
        post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
          Movable64Sp3Array f' (stableMerge lt ys1 xs2) ∗
          ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F') →
        (MergeFrame ab (f' + BitVec.ofNat 64 (64 * ys1.length)) s48 ∗
         Movable64Sp3Array f' (ys1 ++ xs2) ∗
         ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F') ⊢
          wpMergeBlk ext onExit d ab post 9
            [.int .w64 (ab 0 + 80#64), .int .w64 f', .int .w64 (BitVec.ofNat 64 buffSize),
             .int .w64 (f' + BitVec.ofNat 64 (64 * ys1.length)),
             .int .w64 (BitVec.ofNat 64 ys1.length), .int .w64 buff,
             .int .w64 (f' + BitVec.ofNat 64 (64 * (ys1.length + xs2.length))),
             .int .w64 (BitVec.ofNat 64 xs2.length), .int .w64 f']) →
      (MergeFrame ab (first + BitVec.ofNat 64 (64 * xs1.length)) s48 ∗
       Movable64Sp3Array first (xs1 ++ xs2) ∗
       ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 6
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 (BitVec.ofNat 64 buffSize),
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 buff,
           .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
           .int .w64 (BitVec.ofNat 64 xs2.length), .int .w64 first] := by
  intro xs1
  induction xs1 with
  | nil => intro _ _ _ _ hPos; simp at hPos
  | cons x rest1 ih =>
    intro first s48 F hLen56 _ hSort1 hVal1 hRet104 hCont9
    obtain ⟨y, rest2, hxs2⟩ : ∃ y rest2, xs2 = y :: rest2 := by
      cases xs2 with
      | nil => simp at hLen2Pos
      | cons y t => exact ⟨y, t, rfl⟩
    have hy0 : xs2[0]'hLen2Pos = y := by simp [hxs2]
    let middle := first + BitVec.ofNat 64 (64 * (rest1.length + 1))
    have hArrSplit : Movable64Sp3Array first ((x :: rest1) ++ xs2) =
        (Movable64Sp3At first x ∗ Movable64Sp3Array (first + 64#64) rest1 ∗
         Movable64Sp3At middle y ∗ Movable64Sp3Array (middle + 64#64) rest2) := by
      rw [mov64Sp3Array_append, mov64Sp3Array_cons]
      conv => lhs; rhs; rw [hxs2, mov64Sp3Array_cons]
      simp only [List.length_cons, middle, sepConj_assoc]
    prog_steps_block
    rw [hArrSplit]
    refine Entails.trans ?_
      (wpMergeOps_call_cmp hExt (pA := middle) (pB := first) (eA := y) (eB := x)
        (F := MergeFrame ab middle s48 ∗ Movable64Sp3Array (first + 64#64) rest1 ∗
              Movable64Sp3Array (middle + 64#64) rest2 ∗
              ptsToUninit buff (64 * buffSize) ∗ F)
        rfl (hVal2 y (by rw [hxs2]; simp)) (hVal1 x (by simp))
        fun r0 hr0 => ?_)
    · ipm frame!
    · prog_steps_block
      have hCond := bv64_and1_ne0_iff r0
      rw [hr0] at hCond
      cases hlt : lt y x
      · -- lt y x = false -> B7 (advance first += 64, len1 -= 1)
        have hF : ((r0 &&& 1#64) != 0#64) = false := by rw [hCond, hlt]
        prog_branch_false
        prog_steps_block
        have hSub1 : BitVec.ofNat 64 (rest1.length + 1) - 1#64 = BitVec.ofNat 64 rest1.length := by
          simpa using bv64_sub_ofNat (a := rest1.length + 1) (b := 1) (by omega)
        have hMidNext : first + 64#64 + BitVec.ofNat 64 (64 * rest1.length) =
            first + BitVec.ofNat 64 (64 * (rest1.length + 1)) := by
          have h := bv64_add_64_mul first 1 rest1.length
          simp only [Nat.mul_one] at h
          rw [h]; congr 2; omega
        have hLastNext : first + 64#64 + BitVec.ofNat 64 (64 * (rest1.length + xs2.length)) =
            first + BitVec.ofNat 64 (64 * (rest1.length + 1 + xs2.length)) := by
          have h := bv64_add_64_mul first 1 (rest1.length + xs2.length)
          simp only [Nat.mul_one] at h
          rw [h]; congr 2; omega
        cases rest1 with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.zero_add, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hMergeEq : stableMerge lt [x] xs2 = x :: xs2 := by
            rw [hxs2]; simp [stableMerge, hlt]
          have hArrDone : Movable64Sp3Array first (stableMerge lt [x] xs2) =
              (Movable64Sp3At first x ∗ Movable64Sp3At (first + 64#64) y ∗
               Movable64Sp3Array (first + 64#64 + 64#64) rest2) := by
            rw [hMergeEq, mov64Sp3Array_cons, hxs2, mov64Sp3Array_cons]
          refine Entails.trans ?_ (wpMerge_B104_reclaim (s40 := first + 64#64) (s48 := s48) hBound
            (P := Movable64Sp3Array first (stableMerge lt [x] xs2) ∗
                  ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) (Entails.refl _) hRet104)
          rw [hArrDone, mov64Sp3Array_nil]
          have hMid0 : middle = first + 64#64 := by dsimp only [middle]; simp
          rw [hMid0]
          ipm enter as [hY, hX, hCmp, hFr, hNil, hR2, hBuf, hF]
          ipm ctx clear [hNil]
          ipm frame!
        | cons x' rest1' =>
          have hLenC : (x :: x' :: rest1').length = (x' :: rest1').length + 1 := rfl
          have hNe1 : BitVec.ofNat 64 ((x' :: rest1').length + 1) ≠ 1#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, List.length_cons,
              Nat.mod_eq_of_lt (show rest1'.length + 1 + 1 < 2 ^ 64 by simp at hLen56; omega)] at this
            omega
          prog_branch_true
          rw [hLenC, hSub1, ← hMidNext, ← hLastNext]
          have hMergeStep : stableMerge lt (x :: x' :: rest1') xs2 =
              x :: stableMerge lt (x' :: rest1') xs2 := by
            rw [hxs2]; simp [stableMerge, hlt]
          have hRet' : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
              Movable64Sp3Array (first + 64#64) (stableMerge lt (x' :: rest1') xs2) ∗
              ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ (Movable64Sp3At first x ∗ F)) := by
            rw [hRet104, hMergeStep, mov64Sp3Array_cons]
            congr 1
            rw [sepConj_assoc (Movable64Sp3At first x),
                sepConj_left_comm (Movable64Sp3At first x)
                  (Movable64Sp3Array (first + 64#64) (stableMerge lt (x' :: rest1') xs2)),
                sepConj_left_comm (Movable64Sp3At first x) (ptsToUninit buff (64 * buffSize)),
                sepConj_left_comm (Movable64Sp3At first x) cmpMem,
                ← sepConj_assoc cmpMem]
          refine Entails.trans ?_ (ih (first + 64#64) s48 (Movable64Sp3At first x ∗ F)
            (by simp only [List.length_cons] at hLen56 ⊢; omega) (Nat.succ_pos _)
            (List.pairwise_cons.mp hSort1).2 (fun z hz => hVal1 z (by simp [hz]))
            hRet' (fun f' ys1 F' hLenY hLe hMidEq hLtY hSortY hValY hRetY =>
              hCont9 f' ys1 F' hLenY (by simp only [List.length_cons] at hLe ⊢; omega)
                (by rw [hMidEq, hMidNext]; rfl) hLtY hSortY hValY hRetY))
          have hArrRest : Movable64Sp3Array (first + 64#64) ((x' :: rest1') ++ xs2) =
              (Movable64Sp3Array (first + 64#64) (x' :: rest1') ∗
               Movable64Sp3At (first + 64#64 + BitVec.ofNat 64 (64 * (x' :: rest1').length)) y ∗
               Movable64Sp3Array (first + 64#64 + BitVec.ofNat 64 (64 * (x' :: rest1').length) + 64#64) rest2) := by
            rw [mov64Sp3Array_append]
            conv => lhs; rhs; rw [hxs2, mov64Sp3Array_cons]
          rw [hArrRest]
          dsimp only [middle]
          rw [← hMidNext]
          ipm frame!
      · -- lt y x = true -> B9
        have hT : ((r0 &&& 1#64) != 0#64) = true := by rw [hCond, hlt]
        prog_branch_true
        refine Entails.trans ?_ (hCont9 first (x :: rest1) F (Nat.succ_pos _) (Nat.le_refl _) rfl
          (by rw [hy0]; exact hlt) hSort1 hVal1 hRet104)
        rw [hArrSplit]
        ipm frame!

/-! ## 3. Outer Loop (`B2..B8`, `B9`, `B38..B42`) -/

private theorem wpMerge_B2_loop {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {buff : BitVec 64} {buffSize : Nat}
    (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hBuff56 : buffSize < 2 ^ 56)
    (hBufNz : 0 < buffSize → buff ≠ 0#64)
    (hRec : ∀ (f' : BitVec 64) (ys1 ys2 : List Movable64Sp3Val),
      0 < ys1.length + ys2.length →
      ys1.length + ys2.length < 2 ^ 56 →
      ys1.length + ys2.length < 2 ^ d →
      SortedBy lt ys1 → SortedBy lt ys2 →
      (∀ x ∈ ys1, valid x) → (∀ x ∈ ys2, valid x) →
      (Movable64Sp3Array f' (ys1 ++ ys2) ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem) ⊢
        wpProgCallN arm64V4Arch .erased inplaceMergeProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) d 2 0
          [.int .w64 f',
           .int .w64 (f' + BitVec.ofNat 64 (64 * ys1.length)),
           .int .w64 (f' + BitVec.ofNat 64 (64 * (ys1.length + ys2.length))),
           .int .w64 (BitVec.ofNat 64 ys1.length),
           .int .w64 (BitVec.ofNat 64 ys2.length),
           .int .w64 buff,
           .int .w64 (BitVec.ofNat 64 buffSize)]
          (fun rets => ⌜rets = []⌝ ∗
            Movable64Sp3Array f' (stableMerge lt ys1 ys2) ∗
            ptsToUninit buff (64 * buffSize) ∗ cmpMem)) :
    ∀ (fuel : Nat) (first s48 : BitVec 64) (xs1 xs2 : List Movable64Sp3Val) (F : SepProp),
      xs1.length + xs2.length ≤ fuel →
      xs1.length + xs2.length < 2 ^ 56 →
      xs1.length + xs2.length < 2 ^ (d + 1) →
      0 < xs2.length →
      SortedBy lt xs1 → SortedBy lt xs2 →
      (∀ x ∈ xs1, valid x) → (∀ x ∈ xs2, valid x) →
      post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
        Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
        ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) →
      (MergeFrame ab (first + BitVec.ofNat 64 (64 * xs1.length)) s48 ∗
       Movable64Sp3Array first (xs1 ++ xs2) ∗
       ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) ⊢
        wpMergeBlk ext onExit d ab post 2
          [.int .w64 (ab 0 + 80#64), .int .w64 first, .int .w64 (BitVec.ofNat 64 buffSize),
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 buff,
           .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
           .int .w64 (BitVec.ofNat 64 xs2.length)] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hF _ _ hPos; omega
  | succ f ih =>
    intro first s48 xs1 xs2 F hFuel hLen56 hDepth hLen2Pos hSort1 hSort2 hVal1 hVal2 hRet104
    prog_steps_block
    have hSle2 : (BitVec.ofNat 64 xs2.length).sle (BitVec.ofNat 64 buffSize) =
        decide (xs2.length ≤ buffSize) := bv64_sle_ofNat (by omega) (by omega)
    by_cases hFit2 : xs2.length ≤ buffSize
    · have hT : (BitVec.ofNat 64 xs2.length).sle (BitVec.ofNat 64 buffSize) = true := by
        simpa [hFit2] using hSle2
      prog_branch_true
      exact wpMerge_B43_framed hord hExt hBound hLen56 hLen2Pos (Or.inr hFit2)
        hBuff56 hBufNz hSort1 hSort2 hVal1 hVal2 hRet104
    · have hF2 : (BitVec.ofNat 64 xs2.length).sle (BitVec.ofNat 64 buffSize) = false := by
        simpa [hFit2] using hSle2
      prog_branch_false
      prog_steps_block
      have hSle1 : (BitVec.ofNat 64 xs1.length).sle (BitVec.ofNat 64 buffSize) =
          decide (xs1.length ≤ buffSize) := bv64_sle_ofNat (by omega) (by omega)
      by_cases hFit1 : xs1.length ≤ buffSize
      · have hT : (BitVec.ofNat 64 xs1.length).sle (BitVec.ofNat 64 buffSize) = true := by
          simpa [hFit1] using hSle1
        prog_branch_true
        exact wpMerge_B43_framed hord hExt hBound hLen56 hLen2Pos (Or.inl hFit1)
          hBuff56 hBufNz hSort1 hSort2 hVal1 hVal2 hRet104
      · have hF1 : (BitVec.ofNat 64 xs1.length).sle (BitVec.ofNat 64 buffSize) = false := by
          simpa [hFit1] using hSle1
        prog_branch_false
        prog_steps_block
        cases xs1 with
        | nil =>
          simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (wpMerge_B104_reclaim
            (s40 := first + BitVec.ofNat 64 (64 * 0)) (s48 := s48) hBound
            (P := Movable64Sp3Array first (stableMerge lt [] xs2) ∗
                  ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F) (Entails.refl _) hRet104)
          simp only [List.nil_append, stableMerge_nil_left]
          ipm frame!
        | cons x0 rest0 =>
          have hLen1Pos : 0 < (x0 :: rest0).length := Nat.succ_pos _
          have hNe0 : BitVec.ofNat 64 (x0 :: rest0).length ≠ 0#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show (x0 :: rest0).length < 2 ^ 64 by omega)] at this
            omega
          prog_branch_false
          prog_steps_block
          refine wpMerge_B6_loop hExt (buff := buff) (buffSize := buffSize)
            hBound hLen2Pos hVal2 (x0 :: rest0) first s48 F hLen56 hLen1Pos hSort1 hVal1 hRet104
            fun f1 ys1 F1 hLenY hLeY _ hLtY hSortY hValY hRetY => ?_
          have hRetB9 : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
              Movable64Sp3Array f1 (stableMerge lt ys1 xs2) ∗
              cmpMem ∗ (ptsToUninit buff (64 * buffSize) ∗ F1)) := by
            rw [hRetY]; congr 1
            rw [sepConj_left_comm (ptsToUninit buff (64 * buffSize)) cmpMem]
          refine Entails.trans (by sep_perm) (wpMerge_B9 (s48 := s48) hord hExt hBound (by omega)
            hLenY hLen2Pos hLtY hSortY hSort2 hValY hVal2 hRetB9
            fun a1 a2 b1 b2 s8 haEq hbEq hLeftPos hRightPos hSplitM => ?_)
          have haLen : a1.length + a2.length = ys1.length := by rw [← List.length_append, haEq]
          have hbLen : b1.length + b2.length = xs2.length := by rw [← List.length_append, hbEq]
          have hSortA1 : SortedBy lt a1 := sortedBy_append_left (haEq ▸ hSortY)
          have hSortA2 : SortedBy lt a2 := sortedBy_append_right (haEq ▸ hSortY)
          have hSortB1 : SortedBy lt b1 := sortedBy_append_left (hbEq ▸ hSort2)
          have hSortB2 : SortedBy lt b2 := sortedBy_append_right (hbEq ▸ hSort2)
          have hValA1 : ∀ x ∈ a1, valid x := fun x hx => hValY x (haEq ▸ List.mem_append_left a2 hx)
          have hValA2 : ∀ x ∈ a2, valid x := fun x hx => hValY x (haEq ▸ List.mem_append_right a1 hx)
          have hValB1 : ∀ x ∈ b1, valid x := fun x hx => hVal2 x (hbEq ▸ List.mem_append_left b2 hx)
          have hValB2 : ∀ x ∈ b2, valid x := fun x hx => hVal2 x (hbEq ▸ List.mem_append_right b1 hx)
          -- Shared B41 handler for both B39 (loop on right) and B40 (loop on left)
          have hB41 : ∀ (f' s40' s48' : BitVec 64) (u1 u2 : List Movable64Sp3Val) (Fu : SepProp),
              u1.length + u2.length ≤ f →
              u1.length + u2.length < 2 ^ 56 →
              u1.length + u2.length < 2 ^ (d + 1) →
              SortedBy lt u1 → SortedBy lt u2 →
              (∀ x ∈ u1, valid x) → (∀ x ∈ u2, valid x) →
              post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
                Movable64Sp3Array f' (stableMerge lt u1 u2) ∗
                ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ Fu) →
              (MergeFrame ab s40' s48' ∗ Movable64Sp3Array f' (u1 ++ u2) ∗
               ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ Fu) ⊢
                wpMergeBlk ext onExit d ab post 41
                  [.int .w64 (ab 0 + 80#64), .int .w64 f', .int .w64 (BitVec.ofNat 64 buffSize),
                   .int .w64 (BitVec.ofNat 64 u1.length), .int .w64 buff,
                   .int .w64 (f' + BitVec.ofNat 64 (64 * (u1.length + u2.length))),
                   .int .w64 (f' + BitVec.ofNat 64 (64 * u1.length)),
                   .int .w64 (BitVec.ofNat 64 u2.length)] := by
            intro f' s40' s48' u1 u2 Fu hFu hU56 hUD hSU1 hSU2 hVU1 hVU2 hRetU
            unfold MergeFrame
            prog_steps_block
            dsimp only [Val.encodeLE, Val.as64]
            cases u2 with
            | nil =>
              simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_ (wpMerge_B104_reclaim
                (s40 := f' + BitVec.ofNat 64 (64 * u1.length)) (s48 := s48') hBound
                (P := Movable64Sp3Array f' (stableMerge lt u1 []) ∗
                      ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ Fu) (Entails.refl _) hRetU)
              simp only [List.append_nil, stableMerge_nil_right, MergeFrame]
              ipm frame!
            | cons y0 restU2 =>
              have hU2Pos : 0 < (y0 :: restU2).length := Nat.succ_pos _
              have hNe0' : BitVec.ofNat 64 (y0 :: restU2).length ≠ 0#64 := fun heq => by
                have := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show (y0 :: restU2).length < 2 ^ 64 by omega)] at this
                omega
              prog_branch_true
              refine Entails.trans ?_ (ih f' s48' u1 (y0 :: restU2) Fu hFu hU56 hUD hU2Pos hSU1 hSU2 hVU1 hVU2 hRetU)
              unfold MergeFrame; ipm frame!
          -- Step B38: compare leftSize vs rightSize
          prog_steps_block
          have hRightSz := bv64_rightSize_eq haLen hbLen
          have hLeftSz : BitVec.ofNat 64 a1.length + BitVec.ofNat 64 b1.length =
              BitVec.ofNat 64 (a1.length + b1.length) := (BitVec.ofNat_add _ _).symm
          have hLen12 : BitVec.ofNat 64 ys1.length - BitVec.ofNat 64 a1.length =
              BitVec.ofNat 64 a2.length := by
            rw [bv64_sub_ofNat (by omega)]; congr 1; omega
          have hLen21 : BitVec.ofNat 64 xs2.length - BitVec.ofNat 64 b1.length =
              BitVec.ofNat 64 b2.length := by
            rw [bv64_sub_ofNat (by omega)]; congr 1; omega
          rw [hRightSz, hLeftSz, hLen12, hLen21]
          let newMid := f1 + BitVec.ofNat 64 (64 * (a1.length + b1.length))
          have hM2Addr : f1 + BitVec.ofNat 64 (64 * (ys1.length + b1.length)) =
              newMid + BitVec.ofNat 64 (64 * a2.length) := by
            dsimp only [newMid]; rw [bv64_add_64_mul]; congr 2; omega
          have hLastAddr : f1 + BitVec.ofNat 64 (64 * (ys1.length + xs2.length)) =
              newMid + BitVec.ofNat 64 (64 * (a2.length + b2.length)) := by
            dsimp only [newMid]; rw [bv64_add_64_mul]; congr 2; omega
          have hSleRL : (BitVec.ofNat 64 (a2.length + b2.length)).sle
              (BitVec.ofNat 64 (a1.length + b1.length)) =
              decide (a2.length + b2.length ≤ a1.length + b1.length) :=
            bv64_sle_ofNat (by omega) (by omega)
          have hLeftLen : (stableMerge lt a1 b1).length = a1.length + b1.length :=
            stableMerge_length lt a1 b1
          by_cases hRL : a2.length + b2.length ≤ a1.length + b1.length
          · -- B40: right half smaller -> recurse on (a2, b2) at newMid, loop on (a1, b1) at f1
            have hT : (BitVec.ofNat 64 (a2.length + b2.length)).sle
                (BitVec.ofNat 64 (a1.length + b1.length)) = true := by simpa [hRL] using hSleRL
            prog_branch_true
            have hRightDepth : a2.length + b2.length < 2 ^ d := by
              have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by omega
              omega
            prog_steps_block
            refine wpProgOps_call_depth_lemma_bupd (A := arm64V4Arch) (lm := .erased)
              (P := inplaceMergeProg) (ext := ext) (cfg := { tlsBase := 0#64 })
              (onExit := fun o _ => onExit o) (d := d)
              (F := MergeFrame ab (f1 + BitVec.ofNat 64 (64 * ys1.length)) f1 ∗
                    Movable64Sp3Array f1 (a1 ++ b1) ∗ F1)
              (by
                have hCall := hRec newMid a2 b2 hRightPos (by omega) hRightDepth hSortA2 hSortB2 hValA2 hValB2
                simpa [envGetList, envGet, newMid, hM2Addr, hLastAddr] using hCall)
              ?_ (fun rets => ?_)
            · change _ ⊢ |==> (_ ∗ _)
              ipm enter as [h0, hS8, h16, h24, h32, h40, h48, h56, hArr1, hArr2, hCmp, hBuf, hF1]
              ipm update h40u consuming [h0, hS8, h16, h24, h32] by
                (spills_u64_slot8_to_uninit40 (ab 0) s8 (BitVec.ofNat 64 buffSize)
                  (f1 + BitVec.ofNat 64 (64 * (ys1.length + xs2.length))) buff)
              ipm update h56u consuming h56 by (Entails.refl _)
              ipm update intro
              unfold MergeFrame
              ipm frame!
            · change (_ ∗ _) ⊢ _
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hRets => ?_
              subst hRets
              simp only [List.reverse_nil, List.nil_append]
              prog_steps_block
              have hRetLeft : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
                  Movable64Sp3Array f1 (stableMerge lt a1 b1) ∗
                  ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗
                  (Movable64Sp3Array newMid (stableMerge lt a2 b2) ∗ F1)) := by
                rw [hRetY, hSplitM, mov64Sp3Array_append, hLeftLen]
                congr 1
                rw [sepConj_assoc (Movable64Sp3Array f1 (stableMerge lt a1 b1)),
                    sepConj_left_comm (Movable64Sp3Array newMid (stableMerge lt a2 b2))
                      (ptsToUninit buff (64 * buffSize)),
                    sepConj_left_comm (Movable64Sp3Array newMid (stableMerge lt a2 b2)) cmpMem,
                    ← sepConj_assoc cmpMem]
              refine Entails.trans ?_ (hB41 f1 (f1 + BitVec.ofNat 64 (64 * ys1.length)) f1
                a1 b1 (Movable64Sp3Array newMid (stableMerge lt a2 b2) ∗ F1)
                (by omega) (by omega) (by omega) hSortA1 hSortB1 hValA1 hValB1 hRetLeft)
              ipm frame!
          · -- B39: left half strictly smaller -> recurse on (a1, b1) at f1, loop on (a2, b2) at newMid
            have hF : (BitVec.ofNat 64 (a2.length + b2.length)).sle
                (BitVec.ofNat 64 (a1.length + b1.length)) = false := by simpa [hRL] using hSleRL
            prog_branch_false
            have hLeftDepth : a1.length + b1.length < 2 ^ d := by
              have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by omega
              omega
            prog_steps_block
            refine wpProgOps_call_depth_lemma_bupd (A := arm64V4Arch) (lm := .erased)
              (P := inplaceMergeProg) (ext := ext) (cfg := { tlsBase := 0#64 })
              (onExit := fun o _ => onExit o) (d := d)
              (F := ptsToUninit (ab 0) 8 ∗ slot8 (ab 0 + 8#64) s8 ∗
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 buffSize) ∗
                    ptsToU64 (ab 0 + 24#64) .full (f1 + BitVec.ofNat 64 (64 * (ys1.length + xs2.length))) ∗
                    ptsToU64 (ab 0 + 32#64) .full buff ∗
                    ptsToU64 (ab 0 + 40#64) .full (f1 + BitVec.ofNat 64 (64 * ys1.length)) ∗
                    ptsToU64 (ab 0 + 48#64) .full f1 ∗
                    ptsToUninit (ab 0 + 56#64) 24 ∗
                    Movable64Sp3Array newMid (a2 ++ b2) ∗ F1)
              (by
                have hCall := hRec f1 a1 b1 hLeftPos (by omega) hLeftDepth hSortA1 hSortB1 hValA1 hValB1
                simpa [envGetList, envGet, newMid] using hCall)
              ?_ (fun rets => ?_)
            · change _ ⊢ |==> (_ ∗ _)
              ipm enter as [h0, hS8, h16, h24, h32, h40, h48, h56, hArr1, hArr2, hCmp, hBuf, hF1]
              ipm update h56u consuming h56 by (Entails.refl _)
              ipm update intro
              ipm frame!
            · change (_ ∗ _) ⊢ _
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hRets => ?_
              subst hRets
              simp only [List.reverse_nil, List.nil_append]
              prog_steps_block
              dsimp only [Val.encodeLE, Val.as64]
              rw [hM2Addr, hLastAddr]
              have hRetRight : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
                  Movable64Sp3Array newMid (stableMerge lt a2 b2) ∗
                  ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗
                  (Movable64Sp3Array f1 (stableMerge lt a1 b1) ∗ F1)) := by
                rw [hRetY, hSplitM, mov64Sp3Array_append, hLeftLen]
                congr 1
                rw [sepConj_assoc (Movable64Sp3Array f1 (stableMerge lt a1 b1)),
                    sepConj_left_comm (Movable64Sp3Array f1 (stableMerge lt a1 b1))
                      (Movable64Sp3Array newMid (stableMerge lt a2 b2)),
                    sepConj_left_comm (Movable64Sp3Array f1 (stableMerge lt a1 b1))
                      (ptsToUninit buff (64 * buffSize)),
                    sepConj_left_comm (Movable64Sp3Array f1 (stableMerge lt a1 b1)) cmpMem,
                    ← sepConj_assoc cmpMem]
              refine Entails.trans ?_
                (wpBlockTerm_bupd_of_absorbsN_false (A := arm64V4Arch) (P := inplaceMergeProg)
                  (ext := ext) (cfg := { tlsBase := 0#64 }) (fn := stdInplaceMergeMov64Sp3_l2)
                  (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
                  (d := d) (fuel := 1) (blkId := 41) (by decide))
              refine Entails.trans ?_ (bupd_mono (hB41 newMid
                (f1 + BitVec.ofNat 64 (64 * ys1.length)) newMid a2 b2
                (Movable64Sp3Array f1 (stableMerge lt a1 b1) ∗ F1)
                (by omega) (by omega) (by omega) hSortA2 hSortB2 hValA2 hValB2 hRetRight))
              ipm enter as [h48, [hArr1, hBuf, hCmp], h0, hS8, h16, h24, h32, h40, h56, hArr2, hF1]
              ipm update h40u consuming [h0, hS8, h16, h24, h32] by
                (spills_u64_slot8_to_uninit40 (ab 0) s8 (BitVec.ofNat 64 buffSize)
                  (newMid + BitVec.ofNat 64 (64 * (a2.length + b2.length))) buff)
              ipm update intro
              unfold MergeFrame
              ipm frame!

/-! ## 4. Depth-Indexed Recursive `wpProgCallN` Proof -/

private theorem wpProgCallN_inplaceMerge {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack) :
    ∀ (depth : Nat) (first buff : BitVec 64) (buffSize : Nat) (xs1 xs2 : List Movable64Sp3Val),
      xs1.length + xs2.length < 2 ^ 56 →
      buffSize < 2 ^ 56 →
      xs1.length + xs2.length < 2 ^ (depth + 1) →
      (0 < buffSize → buff ≠ 0#64) →
      SortedBy lt xs1 → SortedBy lt xs2 →
      (∀ x ∈ xs1, valid x) → (∀ x ∈ xs2, valid x) →
      (Movable64Sp3Array first (xs1 ++ xs2) ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem) ⊢
        wpProgCallN arm64V4Arch .erased inplaceMergeProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) (depth + 1) 2 0
          [.int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (64 * xs1.length)),
           .int .w64 (first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length))),
           .int .w64 (BitVec.ofNat 64 xs1.length),
           .int .w64 (BitVec.ofNat 64 xs2.length),
           .int .w64 buff,
           .int .w64 (BitVec.ofNat 64 buffSize)]
          (fun rets => ⌜rets = []⌝ ∗
            Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
            ptsToUninit buff (64 * buffSize) ∗ cmpMem) := by
  intro depth
  induction depth with
  | zero =>
    intro first buff buffSize xs1 xs2 hLen56 hBuff56 hDepth hBufNz hSort1 hSort2 hVal1 hVal2
    refine wpProgCallN_enter (A := arm64V4Arch) (lm := .erased) (P := inplaceMergeProg)
      (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o) (d := 0)
      (mf := { fn := stdInplaceMergeMov64Sp3_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((Movable64Sp3Array first (xs1 ++ xs2) ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem) ∗
      allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab) ⊢ wpMergeBlk ext onExit 0 ab _ 0 _
    rw [allocaRes_merge_eq]
    refine Entails.trans
      (Q := ⌜(ab 0).toNat ≤ 2 ^ 64 - 80⌝ ∗
        (ptsToUninit (ab 0) 80 ∗ Movable64Sp3Array first (xs1 ++ xs2) ∗
         ptsToUninit buff (64 * buffSize) ∗ cmpMem))
      (by sep_perm) (pure_sepConj_elim_left fun hBound => ?_)
    rw [ptsToUninit_80_to_init (ab 0)]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as64]
    have hPostEq :
        (|==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
          (⌜([] : List Val) = []⌝ ∗ Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
           ptsToUninit buff (64 * buffSize) ∗ cmpMem))) =
        (|==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
          Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
          ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ emp)) := by
      congr 1; simp [pure_true, emp_sepConj, sepConj_emp]
    cases xs2 with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (wpMerge_B104_reclaim
        (s40 := first + BitVec.ofNat 64 (64 * xs1.length)) (s48 := first) hBound
        (P := Movable64Sp3Array first (stableMerge lt xs1 []) ∗
              ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ emp) (Entails.refl _) hPostEq)
      simp only [List.append_nil, stableMerge_nil_right, MergeFrame, sepConj_emp]
      ipm frame!
    | cons y0 rest2 =>
      have hLen2Pos : 0 < (y0 :: rest2).length := Nat.succ_pos _
      have hNe0 : BitVec.ofNat 64 (y0 :: rest2).length ≠ 0#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (y0 :: rest2).length < 2 ^ 64 by omega)] at this
        omega
      prog_branch_false
      prog_steps_block
      refine Entails.trans ?_ (wpMerge_B2_loop (d := 0) hord hExt hBound hBuff56 hBufNz
        (fun _ ys1 ys2 hPos _ hLt1 _ _ _ _ => False.elim (by omega))
        (xs1.length + (y0 :: rest2).length) first first xs1 (y0 :: rest2) emp (Nat.le_refl _)
        hLen56 hDepth hLen2Pos hSort1 hSort2 hVal1 hVal2 hPostEq)
      unfold MergeFrame
      simp only [sepConj_emp]
      ipm frame!
  | succ d' ih =>
    intro first buff buffSize xs1 xs2 hLen56 hBuff56 hDepth hBufNz hSort1 hSort2 hVal1 hVal2
    refine wpProgCallN_enter (A := arm64V4Arch) (lm := .erased) (P := inplaceMergeProg)
      (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o) (d := d' + 1)
      (mf := { fn := stdInplaceMergeMov64Sp3_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    change ((Movable64Sp3Array first (xs1 ++ xs2) ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem) ∗
      allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab) ⊢ wpMergeBlk ext onExit (d' + 1) ab _ 0 _
    rw [allocaRes_merge_eq]
    refine Entails.trans
      (Q := ⌜(ab 0).toNat ≤ 2 ^ 64 - 80⌝ ∗
        (ptsToUninit (ab 0) 80 ∗ Movable64Sp3Array first (xs1 ++ xs2) ∗
         ptsToUninit buff (64 * buffSize) ∗ cmpMem))
      (by sep_perm) (pure_sepConj_elim_left fun hBound => ?_)
    rw [ptsToUninit_80_to_init (ab 0)]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as64]
    have hPostEq :
        (|==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
          (⌜([] : List Val) = []⌝ ∗ Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
           ptsToUninit buff (64 * buffSize) ∗ cmpMem))) =
        (|==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗
          Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
          ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ emp)) := by
      congr 1; simp [pure_true, emp_sepConj, sepConj_emp]
    cases xs2 with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (wpMerge_B104_reclaim
        (s40 := first + BitVec.ofNat 64 (64 * xs1.length)) (s48 := first) hBound
        (P := Movable64Sp3Array first (stableMerge lt xs1 []) ∗
              ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ emp) (Entails.refl _) hPostEq)
      simp only [List.append_nil, stableMerge_nil_right, MergeFrame, sepConj_emp]
      ipm frame!
    | cons y0 rest2 =>
      have hLen2Pos : 0 < (y0 :: rest2).length := Nat.succ_pos _
      have hNe0 : BitVec.ofNat 64 (y0 :: rest2).length ≠ 0#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (y0 :: rest2).length < 2 ^ 64 by omega)] at this
        omega
      prog_branch_false
      prog_steps_block
      refine Entails.trans ?_ (wpMerge_B2_loop (d := d' + 1) hord hExt hBound hBuff56 hBufNz
        (fun f' ys1 ys2 _ hY56 hYD hSY1 hSY2 hVY1 hVY2 =>
          ih f' buff buffSize ys1 ys2 hY56 hBuff56 hYD hBufNz hSY1 hSY2 hVY1 hVY2)
        (xs1.length + (y0 :: rest2).length) first first xs1 (y0 :: rest2) emp (Nat.le_refl _)
        hLen56 hDepth hLen2Pos hSort1 hSort2 hVal1 hVal2 hPostEq)
      unfold MergeFrame
      simp only [sepConj_emp]
      ipm frame!

/-! ## 5. Live-Veneer Bridge, Linking, & Public Exports -/

private theorem inplaceMerge_live_offsets_cover :
    stdInplaceMergeMov64Sp3CanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if stdInplaceMergeMov64Sp3_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          inplaceMergeMov64Sp3LiveOffsets.contains r.offset
        else true
      else true) = true := by decide

private theorem atomLiveVeneersLoaded_of_inplaceMerge {pl' : LinkPlacement} :
    StdInplaceMergeMov64Sp3LiveVeneersLoaded stdInplaceMergeMov64Sp3CanonAtom pl' ⊢
      AtomLiveVeneersLoaded stdInplaceMergeMov64Sp3CanonAtom stdInplaceMergeMov64Sp3_hints pl' := by
  unfold StdInplaceMergeMov64Sp3LiveVeneersLoaded Mov64Sp3LiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hIn : r.offset ∈ inplaceMergeMov64Sp3LiveOffsets := by
    have hall := List.all_eq_true.mp inplaceMerge_live_offsets_cover r hMem
    have hK : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hKind with h | h <;> simp [h]
    have hAny : stdInplaceMergeMov64Sp3_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
      rcases hLive with ⟨b, hbMem, hbDead, hLo, hHi⟩
      refine List.any_eq_true.mpr ⟨b, hbMem, ?_⟩
      simp [hbDead, hLo, hHi]
    rw [hK, hAny] at hall
    simpa [List.contains_iff_mem] using hall
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (pure_intro
        (φ := r ∈ stdInplaceMergeMov64Sp3CanonAtom.relocs ∧
              (r.kind = .call26 ∨ r.kind = .jump26) ∧
              r.offset ∈ inplaceMergeMov64Sp3LiveOffsets ∧
              pl'.veneerAt stdInplaceMergeMov64Sp3CanonAtom.id r.offset = some v)
        ⟨hMem, hKind, hIn, hVen⟩)) ?_
  exact sepImp_mp _ _

private def mergeStackOf (cmpStack : Nat) (d : Nat) (s : SymId) : Nat :=
  if s == 2 then 176 * d + Nat.max cmpStack 112
  else if s == 0 then cmpStack
  else if s == 1 then 112
  else 48

private def mergeExtCtx (pl' : LinkPlacement)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack : Nat) : Arm64EnvCtx where
  symAddr s :=
    if s == 0 then pl'.symAddr stdCmpMov64Sp3Sym
    else if s == 1 then pl'.symAddr stdIterSwapMov64Sp3Sym
    else if s == 2 then pl'.atomAddr stdInplaceMergeMov64Sp3CanonAtom.id
    else pl'.symAddr stdDestructNMov64Sp3Sym
  calls s ccId sp :=
    (s = 0 ∧ ccId = 1 ∧ ∃ eA eB, sp = movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack eA eB) ∨
    (s = 1 ∧ ccId = 2 ∧ ∃ dq1 dq2 p1 p2 e1 e2,
      sp = V4CallSpec.ofCallSpecExact 2 2 0 (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2)) ∨
    (s = 3 ∧ ccId = 3 ∧ ∃ bufPtr countPtr dqDel n,
      sp = V4CallSpec.ofCallSpecExact 3 1 0 (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n))
  callsInd _ _ _ := False
  callConvs := stdInplaceMergeMov64Sp3_ccTable

private theorem mergeExtCtx_extCalls (pl' : LinkPlacement)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack : Nat) :
    InplaceMergeExtCalls (mergeExtCtx pl' lt valid cmpMem cmpStack) lt valid cmpMem cmpStack where
  hCmp eA eB := Or.inl ⟨rfl, rfl, eA, eB, rfl⟩
  hSwap dq1 dq2 p1 p2 e1 e2 := Or.inr (Or.inl ⟨rfl, rfl, dq1, dq2, p1, p2, e1, e2, rfl⟩)
  hDtor bufPtr countPtr dqDel n := Or.inr (Or.inr ⟨rfl, rfl, bufPtr, countPtr, dqDel, n, rfl⟩)

private theorem ccTable_lookup_0 :
    stdInplaceMergeMov64Sp3_ccTable.lookup 0 = some (aapcs64CallConv 7 0 0 0 false) := by decide
private theorem ccTable_lookup_1 :
    stdInplaceMergeMov64Sp3_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem ccTable_lookup_2 :
    stdInplaceMergeMov64Sp3_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem ccTable_lookup_3 :
    stdInplaceMergeMov64Sp3_ccTable.lookup 3 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem stdInplaceMergeMov64Sp3_cc_eq :
    stdInplaceMergeMov64Sp3_cc = aapcs64CallConv 7 0 0 0 false := by decide

private theorem stdInplaceMergeMov64Sp3_hints_frameSize :
    stdInplaceMergeMov64Sp3_hints.frameSize = 176 := by decide

private theorem canonAtom_id_eq :
    stdInplaceMergeMov64Sp3CanonAtom.id = canonStdInplaceMergeMov64Sp3Id := rfl

private theorem stdInplaceMergeMov64Sp3_hints_callees :
    stdInplaceMergeMov64Sp3_hints.callees =
      [{ sym := 0, target := .sym stdCmpMov64Sp3Sym true, addend := 0, ccId := 1,
         stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 1, target := .sym stdIterSwapMov64Sp3Sym true, addend := 0, ccId := 2,
         stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 2, target := .atom canonStdInplaceMergeMov64Sp3Id 0, addend := 0, ccId := 0,
         stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 3, target := .sym stdDestructNMov64Sp3Sym true, addend := 0, ccId := 3,
         stackNeed := 0, flavor := .sysv, preserveDRegs := [] }] := by decide

private theorem inplaceMerge_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    {mergeAtom : CodeAtom} {cmpTgt swapTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakTgt mergeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVen : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwap : ∀ dq1 dq2 p1 p2 e1 e2,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget swapTgt 0)
        (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2))
    (hDtor : ∀ bufPtr countPtr dqDel n,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget dtorTgt 0)
        (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n)) :
    let pl' := inplaceMergeMov64Sp3Placement pl mergeAtom.id cmpTgt swapTgt dtorTgt releaseWeakTgt
    Arm64ProgLinkedDepth onExit ctx inplaceMergeProg
      (mergeExtCtx pl' lt valid cmpMem cmpStack) (mergeStackOf cmpStack) .sysv := by
  intro pl'
  have hCode' : ctx ⊢ CodeAtomLoaded stdInplaceMergeMov64Sp3CanonAtom pl' :=
    Entails.trans hCode (stdInplaceMergeMov64Sp3_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stdInplaceMergeMov64Sp3CanonAtom
      stdInplaceMergeMov64Sp3_hints pl' :=
    Entails.trans (Entails.trans hVen (stdInplaceMergeMov64Sp3_liveVeneers_transport hMatch))
      atomLiveVeneersLoaded_of_inplaceMerge
  have hCmp' : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl'.symAddr stdCmpMov64Sp3Sym)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB) := by
    intro eA eB
    have h := hCmp eA eB
    rw [LinkPlacement.resolveTarget_zero] at h
    simpa [pl', inplaceMergeMov64Sp3Placement] using h
  have hSwap' : ∀ dq1 dq2 p1 p2 e1 e2,
      ctx ⊢ FnSpecAt onExit (pl'.symAddr stdIterSwapMov64Sp3Sym)
        (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2) := by
    intro dq1 dq2 p1 p2 e1 e2
    have h := hSwap dq1 dq2 p1 p2 e1 e2
    rw [LinkPlacement.resolveTarget_zero] at h
    simpa [pl', inplaceMergeMov64Sp3Placement] using h
  have hDtor' : ∀ bufPtr countPtr dqDel n,
      ctx ⊢ FnSpecAt onExit (pl'.symAddr stdDestructNMov64Sp3Sym)
        (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n) := by
    intro bufPtr countPtr dqDel n
    have h := hDtor bufPtr countPtr dqDel n
    rw [LinkPlacement.resolveTarget_zero] at h
    simpa [pl', inplaceMergeMov64Sp3Placement] using h
  refine arm64ProgLinkedDepth_single (sym := 2) (ccId := 0)
    (cc := aapcs64CallConv 7 0 0 0 false) (fn := stdInplaceMergeMov64Sp3_l2) ?_ ccTable_lookup_0 ?_
  · intro d s cId c sig sp hCall hLk hSig
    dsimp only [mergeExtCtx] at hLk
    rcases hCall with ⟨rfl, rfl, eA, eB, rfl⟩ | ⟨rfl, rfl, dq1, dq2, p1, p2, e1, e2, rfl⟩ |
        ⟨rfl, rfl, bufPtr, countPtr, dqDel, n, rfl⟩
    · rw [ccTable_lookup_1] at hLk; cases hLk
      have hSigEq : sig = CallSig.c 2 1 cmpStack .sysv := by
        change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) cmpStack .sysv = some sig at hSig
        rw [callConvToCallSig?_aapcs64C 2 1 cmpStack .sysv (by omega) (by omega)] at hSig
        exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_toCallSpec_movable64Sp3Cmp (Nat.le_refl _) (hCmp' eA eB)
    · rw [ccTable_lookup_2] at hLk; cases hLk
      have hSigEq : sig = CallSig.c 2 0 112 .sysv := by
        change callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) 112 .sysv = some sig at hSig
        rw [callConvToCallSig?_aapcs64C 2 0 112 .sysv (by omega) (by omega)] at hSig
        exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact (ccId := 2) (nArgs := 2) (nRets := 0) (sn := 112)
        (stackNeed := 112) rfl (Nat.le_refl _) (hSwap' dq1 dq2 p1 p2 e1 e2) (by omega) (by omega)
    · rw [ccTable_lookup_3] at hLk; cases hLk
      have hSigEq : sig = CallSig.c 1 0 48 .sysv := by
        change callConvToCallSig? (aapcs64CallConv 1 0 0 0 false) 48 .sysv = some sig at hSig
        rw [callConvToCallSig?_aapcs64C 1 0 48 .sysv (by omega) (by omega)] at hSig
        exact Option.some.inj hSig.symm
      subst hSigEq
      exact fnSpecAt_ofCallSpecExact (ccId := 3) (nArgs := 1) (nRets := 0) (sn := 48)
        (stackNeed := 48) rfl (Nat.le_refl _) (hDtor' bufPtr countPtr dqDel n) (by omega) (by omega)
  · intro d envCtx _ _ _ hEnv
    let maxCS := 176 * d + Nat.max cmpStack 112
    have hLow := (stdInplaceMergeMov64Sp3_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
      maxCS (fun desc => mergeStackOf cmpStack d desc.sym) hCode' hVen'
      (by
        intro desc hMem
        rw [stdInplaceMergeMov64Sp3_hints_callees] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · change cmpStack ≤ 176 * d + Nat.max cmpStack 112
          exact Nat.le_trans (Nat.le_max_left cmpStack 112) (Nat.le_add_left _ _)
        · change 112 ≤ 176 * d + Nat.max cmpStack 112
          exact Nat.le_trans (Nat.le_max_right cmpStack 112) (Nat.le_add_left _ _)
        · change 176 * d + Nat.max cmpStack 112 ≤ 176 * d + Nat.max cmpStack 112
          exact Nat.le_refl _
        · change 48 ≤ 176 * d + Nat.max cmpStack 112
          exact Nat.le_trans (by omega : 48 ≤ 112)
            (Nat.le_trans (Nat.le_max_right cmpStack 112) (Nat.le_add_left _ _)))
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        rw [stdInplaceMergeMov64Sp3_hints_callees] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · refine ⟨by simpa [pl', inplaceMergeMov64Sp3Placement] using hWeakCmp, ?_⟩
          have h := hEnv 0 1 calleeCc sig spec hLk hSig hCall
          simpa [mergeExtCtx, LinkPlacement.resolveTarget_sym_zero] using h
        · refine ⟨by simpa [pl', inplaceMergeMov64Sp3Placement] using hWeakSwap, ?_⟩
          have h := hEnv 1 2 calleeCc sig spec hLk hSig hCall
          simpa [mergeExtCtx, LinkPlacement.resolveTarget_sym_zero] using h
        · refine ⟨rfl, ?_⟩
          have h := hEnv 2 0 calleeCc sig spec hLk hSig hCall
          simpa [mergeExtCtx, canonAtom_id_eq, LinkPlacement.resolveTarget_atom_zero] using h
        · refine ⟨by simpa [pl', inplaceMergeMov64Sp3Placement] using hWeakDtor, ?_⟩
          have h := hEnv 3 3 calleeCc sig spec hLk hSig hCall
          simpa [mergeExtCtx, LinkPlacement.resolveTarget_sym_zero] using h)).forget
    have hSn : stdInplaceMergeMov64Sp3_hints.frameSize + maxCS = mergeStackOf cmpStack (d + 1) 2 := by
      rw [stdInplaceMergeMov64Sp3_hints_frameSize]
      dsimp only [maxCS, mergeStackOf]
      simp; omega
    simpa [mergeExtCtx, stdInplaceMergeMov64Sp3_cc_eq, hSn] using hLow

/-- Placement-generic `FnSpecAt` for `std::__1::__inplace_merge<..., Movable64Sp3*>`. -/
public theorem libcxx_std_inplace_merge_mov64_sp3_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat) (xs1 xs2 : List Movable64Sp3Val)
    {mergeAtom : CodeAtom} {cmpTgt swapTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakTgt mergeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVen : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwap : ∀ dq1 dq2 p1 p2 e1 e2,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget swapTgt 0)
        (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2))
    (hDtor : ∀ bufPtr countPtr dqDel n,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget dtorTgt 0)
        (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mergeAtom.id)
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs1 xs2) := by
  let pl' := inplaceMergeMov64Sp3Placement pl mergeAtom.id cmpTgt swapTgt dtorTgt releaseWeakTgt
  let ext := mergeExtCtx pl' lt valid cmpMem cmpStack
  have hLinked := inplaceMerge_progLinked (onExit := onExit) (pl := pl) (ctx := ctx)
    (lt := lt) (valid := valid) (cmpMem := cmpMem) (cmpStack := cmpStack)
    hMatch hCode hVen hWeakCmp hWeakSwap hWeakDtor hCmp hSwap hDtor
  have hSnEq : mergeStackOf cmpStack (depth + 1) 2 = mov64Sp3InplaceMergeStack cmpStack depth := by
    simp [mergeStackOf, mov64Sp3InplaceMergeStack]
  have hSig : callConvToCallSig? (aapcs64CallConv 7 0 0 0 false)
      (mergeStackOf cmpStack (depth + 1) 2) .sysv =
      some (CallSig.c 7 0 (mergeStackOf cmpStack (depth + 1) 2) .sysv) :=
    callConvToCallSig?_aapcs64C 7 0 _ .sysv (by omega) (by omega)
  have hAbi := abiCallOk_of_wpProgCallN_noTpidr hLinked (sym := 2) (ccId := 0)
    (cc := aapcs64CallConv 7 0 0 0 false)
    (spec := V4CallSpec.ofCallSpecExact 0 7 0
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs1 xs2))
    (depth + 1) ccTable_lookup_0 hSig (fun args => by
      simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdInplaceMergeMov64Sp3Spec,
        CallSpec.fn7_void]
      rcases args with _ | ⟨a0, args1⟩
      · exact pure_elim False.elim
      cases a0 with
      | bool _ | v128 _ => exact pure_elim False.elim
      | int w0 first => cases w0 with
        | w8 | w16 | w32 => exact pure_elim False.elim
        | w64 =>
          rcases args1 with _ | ⟨a1, args2⟩
          · exact pure_elim False.elim
          cases a1 with
          | bool _ | v128 _ => exact pure_elim False.elim
          | int w1 middle => cases w1 with
            | w8 | w16 | w32 => exact pure_elim False.elim
            | w64 =>
              rcases args2 with _ | ⟨a2, args3⟩
              · exact pure_elim False.elim
              cases a2 with
              | bool _ | v128 _ => exact pure_elim False.elim
              | int w2 last => cases w2 with
                | w8 | w16 | w32 => exact pure_elim False.elim
                | w64 =>
                  rcases args3 with _ | ⟨a3, args4⟩
                  · exact pure_elim False.elim
                  cases a3 with
                  | bool _ | v128 _ => exact pure_elim False.elim
                  | int w3 len1 => cases w3 with
                    | w8 | w16 | w32 => exact pure_elim False.elim
                    | w64 =>
                      rcases args4 with _ | ⟨a4, args5⟩
                      · exact pure_elim False.elim
                      cases a4 with
                      | bool _ | v128 _ => exact pure_elim False.elim
                      | int w4 len2 => cases w4 with
                        | w8 | w16 | w32 => exact pure_elim False.elim
                        | w64 =>
                          rcases args5 with _ | ⟨a5, args6⟩
                          · exact pure_elim False.elim
                          cases a5 with
                          | bool _ | v128 _ => exact pure_elim False.elim
                          | int w5 buff => cases w5 with
                            | w8 | w16 | w32 => exact pure_elim False.elim
                            | w64 =>
                              rcases args6 with _ | ⟨a6, args7⟩
                              · exact pure_elim False.elim
                              cases a6 with
                              | bool _ | v128 _ => exact pure_elim False.elim
                              | int w6 buffSizeArg => cases w6 with
                                | w8 | w16 | w32 => exact pure_elim False.elim
                                | w64 =>
                                  rcases args7 with _ | ⟨_, _⟩
                                  · simp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD,
                                      AbiVal.as64]
                                    refine pure_sepConj_elim_left fun ⟨hMid, hLast, hL1, hL2, hBS,
                                      hLen56, hBuff56, hDepth, hBufNz, hS1, hS2, hV1, hV2⟩ => ?_
                                    subst hMid; subst hLast; subst hL1; subst hL2; subst hBS
                                    refine Entails.trans
                                      (wpProgCallN_inplaceMerge (onExit := onExit) hord
                                        (mergeExtCtx_extCalls pl' lt valid cmpMem cmpStack)
                                        depth first buff buffSize xs1 xs2
                                        hLen56 hBuff56 hDepth hBufNz hS1 hS2 hV1 hV2) ?_
                                    refine wpProgCallN_mono_k arm64V4Arch .erased inplaceMergeProg
                                      ext { tlsBase := 0#64 } (fun o _ => onExit o) (depth + 1)
                                      (fun rets => ?_) 2 0 _
                                    refine pure_sepConj_elim_left fun hRets => ?_
                                    subst hRets
                                    simp only [matchGprList]
                                    exact Entails.refl _
                                  · exact pure_elim False.elim)
  have hAddr : ext.symAddr 2 = pl.atomAddr mergeAtom.id := by
    dsimp only [ext, mergeExtCtx, pl', inplaceMergeMov64Sp3Placement]
    rw [canonAtom_id_eq]
    simp [mov64Sp3Placement_atomAddr_self]
  rw [hAddr] at hAbi
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 7) (nRets := 0)
    (sn := mov64Sp3InplaceMergeStack cmpStack depth) rfl (Nat.le_of_eq hSnEq) hAbi (by omega) (by omega)

/-- Placement-generic `AbiCallOk` for `std::__1::__inplace_merge<..., Movable64Sp3*>`. -/
public theorem libcxx_std_inplace_merge_mov64_sp3_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat) (xs1 xs2 : List Movable64Sp3Val)
    {mergeAtom : CodeAtom} {cmpTgt swapTgt dtorTgt releaseWeakTgt : TargetRef}
    (hMatch : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakTgt mergeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVen : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwap : ∀ dq1 dq2 p1 p2 e1 e2,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget swapTgt 0)
        (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2))
    (hDtor : ∀ bufPtr countPtr dqDel n,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget dtorTgt 0)
        (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n)) :
    AbiCallOk onExit (pl.atomAddr mergeAtom.id) ctx
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs1 xs2).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_inplace_merge_mov64_sp3_fnSpecAt hord valid cmpMem cmpStack depth buffSize xs1 xs2
      hMatch hCode hVen hWeakCmp hWeakSwap hWeakDtor hCmp hSwap hDtor)

end VerifiedLibraries.Libcxx.Sort
