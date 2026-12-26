/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndSortSmall
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndPart
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndInsSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndHeap
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndIntrosort

/-!
# Umbrella & Bundled End-to-End Theorems for 16-Byte POD Indirect-Comparator `std::__1::__introsort`

Re-exports all 8 ProofLib V5 canonical byte-matched `libc++` `<__algorithm/sort.h>` templates for
16-byte POD structs compared via an indirect function pointer `bool (*&)(T, T)` (`__sort4`,
`__sort5`, `__partition_with_equals_on_left`, `__partition_with_equals_on_right`,
`__insertion_sort_incomplete`, `__sift_down`, `__sort_heap`, and `__introsort`) and provides
turnkey bundled theorems (`libcxx_std_introsort_pod16_ind_bundled_*` and
`libcxx_std_introsort_pod16_ind_top_bundled_*`) that wire all 7 internal callees automatically
from the downstream binary's carved `CodeAtom`s.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort

private theorem unpack_isStdInsSortIncPod16IndAtom {atom : CodeAtom}
    {sort4Sym sort5Sym : String}
    (hMatch : isStdInsSortIncPod16IndAtom atom sort4Sym sort5Sym = true) :
    atom.bytes = stdInsSortIncPod16IndCanonAtom.bytes ∧
    atom.relocs = stdInsSortIncPod16IndCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdInsSortIncPod16IndId atom.id)
        (pod16IndSymMap (sort4Sym := sort4Sym) (sort5Sym := sort5Sym))) ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdInsSortIncPod16IndAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩

public section

/-- Bundled placement-generic `FnSpecAt` for
    `std::__1::__introsort<_ClassicAlgPolicy, bool (*&)(T, T), T*, false>` wiring all 7 internal
    `libc++` callees (`__sort4`, `__sort5`, `__partition_with_equals_on_left`,
    `__partition_with_equals_on_right`, `__insertion_sort_incomplete`, `__sift_down`, and
    `__sort_heap`) directly from their byte-matched carved `CodeAtom`s. -/
theorem libcxx_std_introsort_pod16_ind_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {introsortAtom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom sortHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16IndAtom introsortAtom
      introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym sortHeapSym = true)
    (hMatchSort4 : isStdSort4Pod16IndAtom sort4Atom = true)
    (hMatchSort5 : isStdSort5Pod16IndAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16IndAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16IndAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16IndAtom insSortIncAtom sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16IndAtom siftDownAtom = true)
    (hMatchSortHeap : isStdSortHeapPod16IndAtom sortHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodeSortHeap : ctx ⊢ CodeAtomLoaded sortHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hSortHeapAddr : pl.symAddr sortHeapSym = pl.atomAddr sortHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost
        dqSent sentVal cmpStack) := by
  have hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack) := by
    intro a0 a1 a2 a3
    rw [hSort4Addr]
    exact libcxx_std_sort4_pod16_ind_fnSpecAt hord valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack
      hMatchSort4 hCodeSort4 hCmp
  have hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack) := by
    intro a0 a1 a2 a3 a4
    rw [hSort5Addr]
    exact libcxx_std_sort5_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4
      cmpStack sort4Sym hMatchSort5 hCodeSort5 hVenSort5 hWeakSort4 hCmp hSort4
  have hInsUnpack := unpack_isStdInsSortIncPod16IndAtom hMatchInsSortInc
  exact libcxx_std_introsort_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn xs depth
    leftmost dqSent sentVal cmpStack
    introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym siftDownSym sortHeapSym
    hMatchIntrosort hCodeIntrosort hVenIntrosort hSelfAddr
    hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
    hWeakSiftDown hWeakSortHeap hCmp
    hSort4 hSort5
    (fun ys => by
      rw [hPartLeftAddr]
      exact libcxx_std_part_left_pod16_ind_fnSpecAt lt valid cmpMem dqComp cmpFn ys cmpStack
        hord hMatchPartLeft hCodePartLeft hCmp)
    (fun ys => by
      rw [hPartRightAddr]
      exact libcxx_std_part_right_pod16_ind_fnSpecAt lt valid cmpMem dqComp cmpFn ys cmpStack
        hord hMatchPartRight hCodePartRight hCmp)
    (fun ys => by
      rw [hInsSortIncAddr]
      exact libcxx_std_ins_sort_inc_pod16_ind_fnSpecAt_remap hord valid cmpMem dqComp cmpFn ys
        cmpStack sort4Sym sort5Sym hInsUnpack.1 hInsUnpack.2.1 hInsUnpack.2.2
        hCodeInsSortInc hVenInsSortInc hWeakSort4 hWeakSort5 hCmp hSort4 hSort5)
    (fun ys startIdx => by
      rw [hSiftDownAddr]
      exact libcxx_std_sift_down_pod16_ind_fnSpecAt lt hord valid cmpMem dqComp cmpFn ys startIdx
        cmpStack hMatchSiftDown hCodeSiftDown hCmp)
    (fun ys => by
      rw [hSortHeapAddr]
      exact libcxx_std_sort_heap_pod16_ind_fnSpecAt lt hord valid cmpMem dqComp cmpFn ys cmpStack
        hMatchSortHeap hCodeSortHeap hCmp)

/-- Bundled placement-generic `AbiCallOk` for
    `std::__1::__introsort<_ClassicAlgPolicy, bool (*&)(T, T), T*, false>`. -/
theorem libcxx_std_introsort_pod16_ind_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {introsortAtom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom sortHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16IndAtom introsortAtom
      introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym sortHeapSym = true)
    (hMatchSort4 : isStdSort4Pod16IndAtom sort4Atom = true)
    (hMatchSort5 : isStdSort5Pod16IndAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16IndAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16IndAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16IndAtom insSortIncAtom sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16IndAtom siftDownAtom = true)
    (hMatchSortHeap : isStdSortHeapPod16IndAtom sortHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodeSortHeap : ctx ⊢ CodeAtomLoaded sortHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hSortHeapAddr : pl.symAddr sortHeapSym = pl.atomAddr sortHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost
        dqSent sentVal cmpStack).toAbiSpec .sysv :=
  fnSpecAt_iff_abiCallOk.mp
    (libcxx_std_introsort_pod16_ind_bundled_fnSpecAt hord valid cmpMem dqComp cmpFn xs depth
      leftmost dqSent sentVal cmpStack
      introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym siftDownSym sortHeapSym
      hMatchIntrosort hMatchSort4 hMatchSort5 hMatchPartLeft hMatchPartRight hMatchInsSortInc
      hMatchSiftDown hMatchSortHeap
      hCodeIntrosort hVenIntrosort hCodeSort4 hCodeSort5 hVenSort5 hCodePartLeft hCodePartRight
      hCodeInsSortInc hVenInsSortInc hCodeSiftDown hCodeSortHeap
      hSelfAddr hSort4Addr hSort5Addr hPartLeftAddr hPartRightAddr hInsSortIncAddr hSiftDownAddr
      hSortHeapAddr hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
      hWeakSiftDown hWeakSortHeap hCmp)

/-- Bundled top-level (`leftmost = true`) placement-generic `FnSpecAt` for
    `std::__1::__introsort<_ClassicAlgPolicy, bool (*&)(T, T), T*, false>`. -/
theorem libcxx_std_introsort_pod16_ind_top_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {introsortAtom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom sortHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16IndAtom introsortAtom
      introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym sortHeapSym = true)
    (hMatchSort4 : isStdSort4Pod16IndAtom sort4Atom = true)
    (hMatchSort5 : isStdSort5Pod16IndAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16IndAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16IndAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16IndAtom insSortIncAtom sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16IndAtom siftDownAtom = true)
    (hMatchSortHeap : isStdSortHeapPod16IndAtom sortHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodeSortHeap : ctx ⊢ CodeAtomLoaded sortHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hSortHeapAddr : pl.symAddr sortHeapSym = pl.atomAddr sortHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortPod16IndTopSpec lt valid cmpMem dqComp cmpFn xs depth cmpStack) := by
  have hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack) := by
    intro a0 a1 a2 a3
    rw [hSort4Addr]
    exact libcxx_std_sort4_pod16_ind_fnSpecAt hord valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack
      hMatchSort4 hCodeSort4 hCmp
  have hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack) := by
    intro a0 a1 a2 a3 a4
    rw [hSort5Addr]
    exact libcxx_std_sort5_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4
      cmpStack sort4Sym hMatchSort5 hCodeSort5 hVenSort5 hWeakSort4 hCmp hSort4
  have hInsUnpack := unpack_isStdInsSortIncPod16IndAtom hMatchInsSortInc
  exact libcxx_std_introsort_pod16_ind_top_fnSpecAt_sym hord valid cmpMem dqComp cmpFn xs depth
    cmpStack introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym siftDownSym
    sortHeapSym hMatchIntrosort hCodeIntrosort hVenIntrosort hSelfAddr
    hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
    hWeakSiftDown hWeakSortHeap hCmp
    hSort4 hSort5
    (fun ys => by
      rw [hPartLeftAddr]
      exact libcxx_std_part_left_pod16_ind_fnSpecAt lt valid cmpMem dqComp cmpFn ys cmpStack
        hord hMatchPartLeft hCodePartLeft hCmp)
    (fun ys => by
      rw [hPartRightAddr]
      exact libcxx_std_part_right_pod16_ind_fnSpecAt lt valid cmpMem dqComp cmpFn ys cmpStack
        hord hMatchPartRight hCodePartRight hCmp)
    (fun ys => by
      rw [hInsSortIncAddr]
      exact libcxx_std_ins_sort_inc_pod16_ind_fnSpecAt_remap hord valid cmpMem dqComp cmpFn ys
        cmpStack sort4Sym sort5Sym hInsUnpack.1 hInsUnpack.2.1 hInsUnpack.2.2
        hCodeInsSortInc hVenInsSortInc hWeakSort4 hWeakSort5 hCmp hSort4 hSort5)
    (fun ys startIdx => by
      rw [hSiftDownAddr]
      exact libcxx_std_sift_down_pod16_ind_fnSpecAt lt hord valid cmpMem dqComp cmpFn ys startIdx
        cmpStack hMatchSiftDown hCodeSiftDown hCmp)
    (fun ys => by
      rw [hSortHeapAddr]
      exact libcxx_std_sort_heap_pod16_ind_fnSpecAt lt hord valid cmpMem dqComp cmpFn ys cmpStack
        hMatchSortHeap hCodeSortHeap hCmp)

/-- Bundled top-level (`leftmost = true`) placement-generic `AbiCallOk` for
    `std::__1::__introsort<_ClassicAlgPolicy, bool (*&)(T, T), T*, false>`. -/
theorem libcxx_std_introsort_pod16_ind_top_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {introsortAtom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom sortHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16IndAtom introsortAtom
      introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym sortHeapSym = true)
    (hMatchSort4 : isStdSort4Pod16IndAtom sort4Atom = true)
    (hMatchSort5 : isStdSort5Pod16IndAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16IndAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16IndAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16IndAtom insSortIncAtom sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16IndAtom siftDownAtom = true)
    (hMatchSortHeap : isStdSortHeapPod16IndAtom sortHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodeSortHeap : ctx ⊢ CodeAtomLoaded sortHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hSortHeapAddr : pl.symAddr sortHeapSym = pl.atomAddr sortHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortPod16IndTopSpec lt valid cmpMem dqComp cmpFn xs depth cmpStack).toAbiSpec
      .sysv :=
  fnSpecAt_iff_abiCallOk.mp
    (libcxx_std_introsort_pod16_ind_top_bundled_fnSpecAt hord valid cmpMem dqComp cmpFn xs depth
      cmpStack introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym siftDownSym
      sortHeapSym hMatchIntrosort hMatchSort4 hMatchSort5 hMatchPartLeft hMatchPartRight
      hMatchInsSortInc hMatchSiftDown hMatchSortHeap
      hCodeIntrosort hVenIntrosort hCodeSort4 hCodeSort5 hVenSort5 hCodePartLeft hCodePartRight
      hCodeInsSortInc hVenInsSortInc hCodeSiftDown hCodeSortHeap
      hSelfAddr hSort4Addr hSort5Addr hPartLeftAddr hPartRightAddr hInsSortIncAddr hSiftDownAddr
      hSortHeapAddr hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
      hWeakSiftDown hWeakSortHeap hCmp)

end

end VerifiedLibraries.Libcxx.Sort
