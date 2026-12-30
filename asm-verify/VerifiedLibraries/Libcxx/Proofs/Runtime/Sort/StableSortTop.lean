/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortLeafHelpers
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortInplaceMerge
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortMove
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSort

/-!
# Umbrella & Bundled End-to-End Theorems for 64-Byte 3-`shared_ptr` `std::__1::__stable_sort`

Re-exports `Pure.StableSort` and all 5 ProofLib V5 canonical byte-matched `libc++`
`<__algorithm/stable_sort.h>` / `<__algorithm/inplace_merge.h>` runtime templates for 64-byte
movable elements containing three `std::shared_ptr` members (`Movable64Sp3`: `iter_swap`,
`~unique_ptr<Movable64Sp3, __destruct_n&>`, `__inplace_merge`, `__stable_sort_move`, and
`__stable_sort`), together with turnkey bundled theorems
(`libcxx_std_inplace_merge_mov64_sp3_bundled_*`,
`libcxx_std_stable_sort_move_mov64_sp3_bundled_*`, and
`libcxx_std_stable_sort_mov64_sp3_bundled_*`) that wire `iter_swap`, `~unique_ptr`,
`__inplace_merge`, and the mutual recursion between `__stable_sort` and `__stable_sort_move`
automatically from the downstream binary's carved `CodeAtom`s.

Only `mergeAtom`, `moveAtom`, and `sortAtom` require live-veneer hypotheses; `swapAtom` and
`dtorAtom` execute zero external calls on moved-from / swapped slots and need zero veneer
hypotheses.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort

public section

/-- Bundled placement-generic `FnSpecAt` for
    `std::__1::__inplace_merge<_ClassicAlgPolicy, Cmp&, Movable64Sp3*>`, wiring `iter_swap` and
    `~unique_ptr<Movable64Sp3, __destruct_n&>` automatically from their byte-matched carved
    `CodeAtom`s (zero veneer hypotheses needed for `swapAtom` and `dtorAtom`). -/
theorem libcxx_std_inplace_merge_mov64_sp3_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack depth buffSize : Nat)
    (xs1 xs2 : List Movable64Sp3Val)
    {mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt
      releaseWeakMergeTgt releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id := by first | rfl | simp)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id := by first | rfl | simp)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false := by first | rfl | simp)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false := by first | rfl | simp)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false := by first | rfl | simp) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mergeAtom.id)
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs1 xs2) :=
  libcxx_std_inplace_merge_mov64_sp3_fnSpecAt hord valid cmpMem cmpStack depth buffSize xs1 xs2
    hMatchMerge hCodeMerge hVenMerge hWeakCmp hWeakSwap hWeakDtor hCmp
    (fun dq1 dq2 p1 p2 e1 e2 => by
      rw [hSwapAddr]
      exact libcxx_std_iter_swap_mov64_sp3_fnSpecAt dq1 dq2 p1 p2 e1 e2 hMatchSwap hCodeSwap)
    (fun bufPtr countPtr dqDel n => by
      rw [hDtorAddr]
      exact libcxx_std_destruct_n_mov64_sp3_fnSpecAt bufPtr countPtr dqDel n hMatchDtor hCodeDtor)

/-- Bundled placement-generic `AbiCallOk` for
    `std::__1::__inplace_merge<_ClassicAlgPolicy, Cmp&, Movable64Sp3*>`. -/
theorem libcxx_std_inplace_merge_mov64_sp3_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack depth buffSize : Nat)
    (xs1 xs2 : List Movable64Sp3Val)
    {mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt
      releaseWeakMergeTgt releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id := by first | rfl | simp)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id := by first | rfl | simp)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false := by first | rfl | simp)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false := by first | rfl | simp)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false := by first | rfl | simp) :
    AbiCallOk onExit (pl.atomAddr mergeAtom.id) ctx
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs1 xs2).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_std_inplace_merge_mov64_sp3_bundled_fnSpecAt hord valid cmpMem cmpStack depth buffSize
      xs1 xs2 hMatchMerge hMatchSwap hMatchDtor hCodeMerge hVenMerge hCodeSwap hCodeDtor
      hCmp hSwapAddr hDtorAddr hWeakCmp hWeakSwap hWeakDtor)

end

private theorem libcxx_std_stable_sort_mov64_sp3_bundled_mutual
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack : Nat)
    {sortAtom moveAtom mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt mergeTgt moveTgt sortTgt
      releaseWeakSortTgt releaseWeakMoveTgt releaseWeakMergeTgt
      releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchSort : isStdStableSortMov64Sp3Atom cmpTgt swapTgt moveTgt mergeTgt dtorTgt
      releaseWeakSortTgt sortAtom = true)
    (hMatchMove : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakMoveTgt
      moveAtom = true)
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hCodeMove : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVenMove : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id)
    (hMergeAddr : pl.resolveTarget mergeTgt 0 = pl.atomAddr mergeAtom.id)
    (hMoveAddr : pl.resolveTarget moveTgt 0 = pl.atomAddr moveAtom.id)
    (hSortAddr : pl.resolveTarget sortTgt 0 = pl.atomAddr sortAtom.id)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false) :
    ∀ depth,
      (∀ buffSize xs,
        ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id)
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs)) ∧
      (∀ xs,
        ctx ⊢ FnSpecAt onExit (pl.atomAddr moveAtom.id)
          (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs)) := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    refine ⟨?_, ?_⟩
    · intro buffSize xs
      exact libcxx_std_stable_sort_mov64_sp3_step_fnSpecAt hord valid cmpMem cmpStack depth buffSize
        xs hMatchSort hCodeSort hVenSort hWeakCmp hWeakSwap hWeakMove hWeakMerge hWeakDtor
        (fun eA eB => by rw [← LinkPlacement.resolveTarget_zero]; exact hCmp eA eB)
        (fun p1 p2 e1 e2 => by
          rw [← LinkPlacement.resolveTarget_zero, hSwapAddr]
          exact libcxx_std_iter_swap_mov64_sp3_fnSpecAt .full .full p1 p2 e1 e2 hMatchSwap
            hCodeSwap)
        (fun bufPtr countPtr n => by
          rw [← LinkPlacement.resolveTarget_zero, hDtorAddr]
          exact libcxx_std_destruct_n_mov64_sp3_fnSpecAt bufPtr countPtr .full n hMatchDtor
            hCodeDtor)
        (fun ys1 ys2 => by
          rw [← LinkPlacement.resolveTarget_zero, hMergeAddr]
          exact libcxx_std_inplace_merge_mov64_sp3_bundled_fnSpecAt hord valid cmpMem cmpStack depth
            buffSize ys1 ys2 hMatchMerge hMatchSwap hMatchDtor hCodeMerge hVenMerge hCodeSwap
            hCodeDtor hCmp hSwapAddr hDtorAddr hWeakCmp hWeakSwap hWeakDtor)
        (fun d hd ys => (ih d hd).1 buffSize ys)
        (fun d hd ys => by
          rw [← LinkPlacement.resolveTarget_zero, hMoveAddr]
          exact (ih d hd).2 ys)
    · intro xs
      exact libcxx_std_stable_sort_move_mov64_sp3_step_fnSpecAt depth lt hord valid cmpMem cmpStack
        xs hMatchMove hCodeMove hVenMove hWeakCmp hWeakSort hWeakDtor hCmp
        (by
          rw [hDtorAddr]
          exact libcxx_std_destruct_n_mov64_sp3_fnSpecAt 0#64 0#64 .full 0 hMatchDtor hCodeDtor)
        (fun d hd buffSize' ys => by
          rw [hSortAddr]
          exact (ih d hd).1 buffSize' ys)

public section

/-- Bundled placement-generic `FnSpecAt` for
    `std::__1::__stable_sort_move<_ClassicAlgPolicy, Cmp&, Movable64Sp3*>`, discharging
    `iter_swap`, `~unique_ptr`, `__inplace_merge`, and the mutual recursion with `__stable_sort`
    automatically from the 5 byte-matched carved `CodeAtom`s. -/
theorem libcxx_std_stable_sort_move_mov64_sp3_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack depth : Nat)
    (xs : List Movable64Sp3Val)
    {sortAtom moveAtom mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt mergeTgt moveTgt sortTgt
      releaseWeakSortTgt releaseWeakMoveTgt releaseWeakMergeTgt
      releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchSort : isStdStableSortMov64Sp3Atom cmpTgt swapTgt moveTgt mergeTgt dtorTgt
      releaseWeakSortTgt sortAtom = true)
    (hMatchMove : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakMoveTgt
      moveAtom = true)
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hCodeMove : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVenMove : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id := by first | rfl | simp)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id := by first | rfl | simp)
    (hMergeAddr : pl.resolveTarget mergeTgt 0 = pl.atomAddr mergeAtom.id := by first | rfl | simp)
    (hMoveAddr : pl.resolveTarget moveTgt 0 = pl.atomAddr moveAtom.id := by first | rfl | simp)
    (hSortAddr : pl.resolveTarget sortTgt 0 = pl.atomAddr sortAtom.id := by first | rfl | simp)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false := by first | rfl | simp)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false := by first | rfl | simp)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false := by first | rfl | simp)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false := by first | rfl | simp)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false := by first | rfl | simp)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false := by first | rfl | simp) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr moveAtom.id)
      (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs) :=
  (libcxx_std_stable_sort_mov64_sp3_bundled_mutual hord valid cmpMem cmpStack
    hMatchSort hMatchMove hMatchMerge hMatchSwap hMatchDtor
    hCodeSort hVenSort hCodeMove hVenMove hCodeMerge hVenMerge hCodeSwap hCodeDtor
    hCmp hSwapAddr hDtorAddr hMergeAddr hMoveAddr hSortAddr
    hWeakCmp hWeakSwap hWeakDtor hWeakMerge hWeakMove hWeakSort depth).2 xs

/-- Bundled placement-generic `AbiCallOk` for
    `std::__1::__stable_sort_move<_ClassicAlgPolicy, Cmp&, Movable64Sp3*>`. -/
theorem libcxx_std_stable_sort_move_mov64_sp3_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack depth : Nat)
    (xs : List Movable64Sp3Val)
    {sortAtom moveAtom mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt mergeTgt moveTgt sortTgt
      releaseWeakSortTgt releaseWeakMoveTgt releaseWeakMergeTgt
      releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchSort : isStdStableSortMov64Sp3Atom cmpTgt swapTgt moveTgt mergeTgt dtorTgt
      releaseWeakSortTgt sortAtom = true)
    (hMatchMove : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakMoveTgt
      moveAtom = true)
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hCodeMove : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVenMove : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id := by first | rfl | simp)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id := by first | rfl | simp)
    (hMergeAddr : pl.resolveTarget mergeTgt 0 = pl.atomAddr mergeAtom.id := by first | rfl | simp)
    (hMoveAddr : pl.resolveTarget moveTgt 0 = pl.atomAddr moveAtom.id := by first | rfl | simp)
    (hSortAddr : pl.resolveTarget sortTgt 0 = pl.atomAddr sortAtom.id := by first | rfl | simp)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false := by first | rfl | simp)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false := by first | rfl | simp)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false := by first | rfl | simp)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false := by first | rfl | simp)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false := by first | rfl | simp)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false := by first | rfl | simp) :
    AbiCallOk onExit (pl.atomAddr moveAtom.id) ctx
      (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack depth xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_std_stable_sort_move_mov64_sp3_bundled_fnSpecAt hord valid cmpMem cmpStack depth xs
      hMatchSort hMatchMove hMatchMerge hMatchSwap hMatchDtor
      hCodeSort hVenSort hCodeMove hVenMove hCodeMerge hVenMerge hCodeSwap hCodeDtor
      hCmp hSwapAddr hDtorAddr hMergeAddr hMoveAddr hSortAddr
      hWeakCmp hWeakSwap hWeakDtor hWeakMerge hWeakMove hWeakSort)

/-- Bundled placement-generic `FnSpecAt` for
    `std::__1::__stable_sort<_ClassicAlgPolicy, Cmp&, Movable64Sp3*>`, discharging `iter_swap`,
    `~unique_ptr`, `__inplace_merge`, and the mutual recursion with `__stable_sort_move`
    automatically from the 5 byte-matched carved `CodeAtom`s. -/
theorem libcxx_std_stable_sort_mov64_sp3_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack depth buffSize : Nat)
    (xs : List Movable64Sp3Val)
    {sortAtom moveAtom mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt mergeTgt moveTgt sortTgt
      releaseWeakSortTgt releaseWeakMoveTgt releaseWeakMergeTgt
      releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchSort : isStdStableSortMov64Sp3Atom cmpTgt swapTgt moveTgt mergeTgt dtorTgt
      releaseWeakSortTgt sortAtom = true)
    (hMatchMove : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakMoveTgt
      moveAtom = true)
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hCodeMove : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVenMove : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id := by first | rfl | simp)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id := by first | rfl | simp)
    (hMergeAddr : pl.resolveTarget mergeTgt 0 = pl.atomAddr mergeAtom.id := by first | rfl | simp)
    (hMoveAddr : pl.resolveTarget moveTgt 0 = pl.atomAddr moveAtom.id := by first | rfl | simp)
    (hSortAddr : pl.resolveTarget sortTgt 0 = pl.atomAddr sortAtom.id := by first | rfl | simp)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false := by first | rfl | simp)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false := by first | rfl | simp)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false := by first | rfl | simp)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false := by first | rfl | simp)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false := by first | rfl | simp)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false := by first | rfl | simp) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id)
      (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs) :=
  (libcxx_std_stable_sort_mov64_sp3_bundled_mutual hord valid cmpMem cmpStack
    hMatchSort hMatchMove hMatchMerge hMatchSwap hMatchDtor
    hCodeSort hVenSort hCodeMove hVenMove hCodeMerge hVenMerge hCodeSwap hCodeDtor
    hCmp hSwapAddr hDtorAddr hMergeAddr hMoveAddr hSortAddr
    hWeakCmp hWeakSwap hWeakDtor hWeakMerge hWeakMove hWeakSort depth).1 buffSize xs

/-- Bundled placement-generic `AbiCallOk` for
    `std::__1::__stable_sort<_ClassicAlgPolicy, Cmp&, Movable64Sp3*>`. -/
theorem libcxx_std_stable_sort_mov64_sp3_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool} (hord : StrictWeakOrder lt)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack depth buffSize : Nat)
    (xs : List Movable64Sp3Val)
    {sortAtom moveAtom mergeAtom swapAtom dtorAtom : CodeAtom}
    {cmpTgt swapTgt dtorTgt mergeTgt moveTgt sortTgt
      releaseWeakSortTgt releaseWeakMoveTgt releaseWeakMergeTgt
      releaseWeakSwapTgt releaseWeakDtorTgt : TargetRef}
    (hMatchSort : isStdStableSortMov64Sp3Atom cmpTgt swapTgt moveTgt mergeTgt dtorTgt
      releaseWeakSortTgt sortAtom = true)
    (hMatchMove : isStdStableSortMoveMov64Sp3Atom cmpTgt sortTgt dtorTgt releaseWeakMoveTgt
      moveAtom = true)
    (hMatchMerge : isStdInplaceMergeMov64Sp3Atom cmpTgt swapTgt dtorTgt releaseWeakMergeTgt
      mergeAtom = true)
    (hMatchSwap : isStdIterSwapMov64Sp3Atom releaseWeakSwapTgt swapAtom = true)
    (hMatchDtor : isStdDestructNMov64Sp3Atom releaseWeakDtorTgt dtorAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ StdStableSortMov64Sp3LiveVeneersLoaded sortAtom pl)
    (hCodeMove : ctx ⊢ CodeAtomLoaded moveAtom pl)
    (hVenMove : ctx ⊢ StdStableSortMoveMov64Sp3LiveVeneersLoaded moveAtom pl)
    (hCodeMerge : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hVenMerge : ctx ⊢ StdInplaceMergeMov64Sp3LiveVeneersLoaded mergeAtom pl)
    (hCodeSwap : ctx ⊢ CodeAtomLoaded swapAtom pl)
    (hCodeDtor : ctx ⊢ CodeAtomLoaded dtorAtom pl)
    (hCmp : ∀ eA eB,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget cmpTgt 0)
        (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB))
    (hSwapAddr : pl.resolveTarget swapTgt 0 = pl.atomAddr swapAtom.id := by first | rfl | simp)
    (hDtorAddr : pl.resolveTarget dtorTgt 0 = pl.atomAddr dtorAtom.id := by first | rfl | simp)
    (hMergeAddr : pl.resolveTarget mergeTgt 0 = pl.atomAddr mergeAtom.id := by first | rfl | simp)
    (hMoveAddr : pl.resolveTarget moveTgt 0 = pl.atomAddr moveAtom.id := by first | rfl | simp)
    (hSortAddr : pl.resolveTarget sortTgt 0 = pl.atomAddr sortAtom.id := by first | rfl | simp)
    (hWeakCmp : pl.isUndefWeakTarget cmpTgt = false := by first | rfl | simp)
    (hWeakSwap : pl.isUndefWeakTarget swapTgt = false := by first | rfl | simp)
    (hWeakDtor : pl.isUndefWeakTarget dtorTgt = false := by first | rfl | simp)
    (hWeakMerge : pl.isUndefWeakTarget mergeTgt = false := by first | rfl | simp)
    (hWeakMove : pl.isUndefWeakTarget moveTgt = false := by first | rfl | simp)
    (hWeakSort : pl.isUndefWeakTarget sortTgt = false := by first | rfl | simp) :
    AbiCallOk onExit (pl.atomAddr sortAtom.id) ctx
      (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_std_stable_sort_mov64_sp3_bundled_fnSpecAt hord valid cmpMem cmpStack depth buffSize xs
      hMatchSort hMatchMove hMatchMerge hMatchSwap hMatchDtor
      hCodeSort hVenSort hCodeMove hVenMove hCodeMerge hVenMerge hCodeSwap hCodeDtor
      hCmp hSwapAddr hDtorAddr hMergeAddr hMoveAddr hSortAddr
      hWeakCmp hWeakSwap hWeakDtor hWeakMerge hWeakMove hWeakSort)

end

end VerifiedLibraries.Libcxx.Sort
