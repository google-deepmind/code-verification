/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexSort3
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexSort4
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexSort5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexPartLeft
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexPartRight
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexInsSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexSiftDown
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexPopHeap
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosort

/-!
# Umbrella & Bundled End-to-End Theorems for 16-Byte Lexicographic-Slice `std::__1::__introsort`

Re-exports all 9 canonical byte-matched `libc++` `<__algorithm/sort.h>` templates for 16-byte
`(data, len)` byte-slice structs compared via inlined unsigned lexicographical `ldrb` loops
(`std::__1::__less<void, void>&`): `__sort3`, `__sort4`, `__sort5`,
`__partition_with_equals_on_left`, `__partition_with_equals_on_right`,
`__insertion_sort_incomplete`, `__sift_down`, `__pop_heap`, and `__introsort`, and provides
turnkey bundled theorems (`libcxx_std_introsort_pod16_lex_bundled_*` and
`libcxx_std_introsort_pod16_lex_top_bundled_*`) that wire all 8 internal callees automatically
from the downstream binary's carved `CodeAtom`s.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort

private theorem atomVeneersLoaded_of_isStdSort3Pod16LexAtom
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {atom : CodeAtom}
    (hMatch : isStdSort3Pod16LexAtom atom = true) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmpty : atom.relocs = [] := by
    unfold isStdSort3Pod16LexAtom at hMatch
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hMatch
    exact hMatch.1.2
  exact Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_noRelocs hEmpty)

public section

/-- Bundled placement-generic `FnSpecAt` for
    `std::__1::__introsort<_ClassicAlgPolicy, __less<void, void>&, Slice16*, false>` wiring all 8
    internal `libc++` callees (`__sort3`, `__sort4`, `__sort5`,
    `__partition_with_equals_on_left`, `__partition_with_equals_on_right`,
    `__insertion_sort_incomplete`, `__sift_down`, and `__pop_heap`) directly from their
    byte-matched carved `CodeAtom`s. -/
theorem libcxx_std_introsort_pod16_lex_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {introsortAtom sort3Atom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom popHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16LexAtom introsortAtom
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym = true)
    (hMatchSort3 : isStdSort3Pod16LexAtom sort3Atom = true)
    (hMatchSort4 : isStdSort4Pod16LexAtom sort4Atom sort3Sym = true)
    (hMatchSort5 : isStdSort5Pod16LexAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16LexAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16LexAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16LexAtom insSortIncAtom sort3Sym sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16LexAtom siftDownAtom = true)
    (hMatchPopHeap : isStdPopHeapPod16LexAtom popHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort3 : ctx ⊢ CodeAtomLoaded sort3Atom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hVenSort4 : ctx ⊢ AtomVeneersLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodePopHeap : ctx ⊢ CodeAtomLoaded popHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort3Addr : pl.symAddr sort3Sym = pl.atomAddr sort3Atom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hPopHeapAddr : pl.symAddr popHeapSym = pl.atomAddr popHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal) := by
  have hVenSort3 : ctx ⊢ AtomVeneersLoaded sort3Atom pl :=
    atomVeneersLoaded_of_isStdSort3Pod16LexAtom hMatchSort3
  have hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2) := by
    intro a0 a1 a2
    rw [hSort3Addr]
    exact libcxx_std_sort3_pod16_lex_fnSpecAt reader a0 a1 a2 hMatchSort3 hCodeSort3 hVenSort3
  have hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3) := by
    intro a0 a1 a2 a3
    rw [hSort4Addr]
    exact libcxx_std_sort4_pod16_lex_fnSpecAt reader a0 a1 a2 a3 sort3Sym hMatchSort4 hCodeSort4
      hVenSort4 hWeakSort3 hSort3
  have hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4) := by
    intro a0 a1 a2 a3 a4
    rw [hSort5Addr]
    exact libcxx_std_sort5_pod16_lex_fnSpecAt reader a0 a1 a2 a3 a4 sort4Sym hMatchSort5 hCodeSort5
      hVenSort5 hWeakSort4 hSort4
  exact libcxx_std_introsort_pod16_lex_fnSpecAt_sym reader xs depth leftmost dqSent sentVal
    introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
    siftDownSym popHeapSym hMatchIntrosort hCodeIntrosort hVenIntrosort hSelfAddr
    hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
    hWeakInsSortInc hWeakSiftDown hWeakPopHeap
    hSort3 hSort4 hSort5
    (fun ys => by
      rw [hPartLeftAddr]
      exact libcxx_std_part_left_pod16_lex_fnSpecAt reader ys hMatchPartLeft hCodePartLeft)
    (fun ys => by
      rw [hPartRightAddr]
      exact libcxx_std_part_right_pod16_lex_fnSpecAt reader ys hMatchPartRight hCodePartRight)
    (fun ys => by
      rw [hInsSortIncAddr]
      exact libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt_sym reader ys sort3Sym sort4Sym sort5Sym
        hMatchInsSortInc hCodeInsSortInc hVenInsSortInc hWeakSort3 hWeakSort4 hWeakSort5
        hSort3 hSort4 hSort5)
    (fun ys startIdx => by
      rw [hSiftDownAddr]
      exact libcxx_std_sift_down_pod16_lex_fnSpecAt reader ys startIdx hMatchSiftDown hCodeSiftDown)
    (fun ys => by
      rw [hPopHeapAddr]
      exact libcxx_std_pop_heap_pod16_lex_fnSpecAt reader ys hMatchPopHeap hCodePopHeap)

/-- Bundled placement-generic `AbiCallOk` for
    `std::__1::__introsort<_ClassicAlgPolicy, __less<void, void>&, Slice16*, false>`. -/
theorem libcxx_std_introsort_pod16_lex_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {introsortAtom sort3Atom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom popHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16LexAtom introsortAtom
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym = true)
    (hMatchSort3 : isStdSort3Pod16LexAtom sort3Atom = true)
    (hMatchSort4 : isStdSort4Pod16LexAtom sort4Atom sort3Sym = true)
    (hMatchSort5 : isStdSort5Pod16LexAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16LexAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16LexAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16LexAtom insSortIncAtom sort3Sym sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16LexAtom siftDownAtom = true)
    (hMatchPopHeap : isStdPopHeapPod16LexAtom popHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort3 : ctx ⊢ CodeAtomLoaded sort3Atom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hVenSort4 : ctx ⊢ AtomVeneersLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodePopHeap : ctx ⊢ CodeAtomLoaded popHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort3Addr : pl.symAddr sort3Sym = pl.atomAddr sort3Atom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hPopHeapAddr : pl.symAddr popHeapSym = pl.atomAddr popHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal).toAbiSpec .sysv :=
  fnSpecAt_iff_abiCallOk.mp
    (libcxx_std_introsort_pod16_lex_bundled_fnSpecAt reader xs depth leftmost dqSent sentVal
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym hMatchIntrosort hMatchSort3 hMatchSort4 hMatchSort5 hMatchPartLeft
      hMatchPartRight hMatchInsSortInc hMatchSiftDown hMatchPopHeap
      hCodeIntrosort hVenIntrosort hCodeSort3 hCodeSort4 hVenSort4 hCodeSort5 hVenSort5
      hCodePartLeft hCodePartRight hCodeInsSortInc hVenInsSortInc hCodeSiftDown hCodePopHeap
      hSelfAddr hSort3Addr hSort4Addr hSort5Addr hPartLeftAddr hPartRightAddr hInsSortIncAddr
      hSiftDownAddr hPopHeapAddr hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft
      hWeakPartRight hWeakInsSortInc hWeakSiftDown hWeakPopHeap)

/-- Bundled top-level (`leftmost = true`) placement-generic `FnSpecAt` for
    `std::__1::__introsort<_ClassicAlgPolicy, __less<void, void>&, Slice16*, false>`. -/
theorem libcxx_std_introsort_pod16_lex_top_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {introsortAtom sort3Atom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom popHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16LexAtom introsortAtom
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym = true)
    (hMatchSort3 : isStdSort3Pod16LexAtom sort3Atom = true)
    (hMatchSort4 : isStdSort4Pod16LexAtom sort4Atom sort3Sym = true)
    (hMatchSort5 : isStdSort5Pod16LexAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16LexAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16LexAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16LexAtom insSortIncAtom sort3Sym sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16LexAtom siftDownAtom = true)
    (hMatchPopHeap : isStdPopHeapPod16LexAtom popHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort3 : ctx ⊢ CodeAtomLoaded sort3Atom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hVenSort4 : ctx ⊢ AtomVeneersLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodePopHeap : ctx ⊢ CodeAtomLoaded popHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort3Addr : pl.symAddr sort3Sym = pl.atomAddr sort3Atom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hPopHeapAddr : pl.symAddr popHeapSym = pl.atomAddr popHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortPod16LexTopSpec reader xs depth) := by
  have hVenSort3 : ctx ⊢ AtomVeneersLoaded sort3Atom pl :=
    atomVeneersLoaded_of_isStdSort3Pod16LexAtom hMatchSort3
  have hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2) := by
    intro a0 a1 a2
    rw [hSort3Addr]
    exact libcxx_std_sort3_pod16_lex_fnSpecAt reader a0 a1 a2 hMatchSort3 hCodeSort3 hVenSort3
  have hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3) := by
    intro a0 a1 a2 a3
    rw [hSort4Addr]
    exact libcxx_std_sort4_pod16_lex_fnSpecAt reader a0 a1 a2 a3 sort3Sym hMatchSort4 hCodeSort4
      hVenSort4 hWeakSort3 hSort3
  have hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4) := by
    intro a0 a1 a2 a3 a4
    rw [hSort5Addr]
    exact libcxx_std_sort5_pod16_lex_fnSpecAt reader a0 a1 a2 a3 a4 sort4Sym hMatchSort5 hCodeSort5
      hVenSort5 hWeakSort4 hSort4
  exact libcxx_std_introsort_pod16_lex_top_fnSpecAt_sym reader xs depth
    introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
    siftDownSym popHeapSym hMatchIntrosort hCodeIntrosort hVenIntrosort hSelfAddr
    hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
    hWeakInsSortInc hWeakSiftDown hWeakPopHeap
    hSort3 hSort4 hSort5
    (fun ys => by
      rw [hPartLeftAddr]
      exact libcxx_std_part_left_pod16_lex_fnSpecAt reader ys hMatchPartLeft hCodePartLeft)
    (fun ys => by
      rw [hPartRightAddr]
      exact libcxx_std_part_right_pod16_lex_fnSpecAt reader ys hMatchPartRight hCodePartRight)
    (fun ys => by
      rw [hInsSortIncAddr]
      exact libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt_sym reader ys sort3Sym sort4Sym sort5Sym
        hMatchInsSortInc hCodeInsSortInc hVenInsSortInc hWeakSort3 hWeakSort4 hWeakSort5
        hSort3 hSort4 hSort5)
    (fun ys startIdx => by
      rw [hSiftDownAddr]
      exact libcxx_std_sift_down_pod16_lex_fnSpecAt reader ys startIdx hMatchSiftDown hCodeSiftDown)
    (fun ys => by
      rw [hPopHeapAddr]
      exact libcxx_std_pop_heap_pod16_lex_fnSpecAt reader ys hMatchPopHeap hCodePopHeap)

/-- Bundled top-level (`leftmost = true`) placement-generic `AbiCallOk` for
    `std::__1::__introsort<_ClassicAlgPolicy, __less<void, void>&, Slice16*, false>`. -/
theorem libcxx_std_introsort_pod16_lex_top_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {introsortAtom sort3Atom sort4Atom sort5Atom partLeftAtom partRightAtom insSortIncAtom
      siftDownAtom popHeapAtom : CodeAtom}
    (hMatchIntrosort : isStdIntrosortPod16LexAtom introsortAtom
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym = true)
    (hMatchSort3 : isStdSort3Pod16LexAtom sort3Atom = true)
    (hMatchSort4 : isStdSort4Pod16LexAtom sort4Atom sort3Sym = true)
    (hMatchSort5 : isStdSort5Pod16LexAtom sort5Atom sort4Sym = true)
    (hMatchPartLeft : isStdPartLeftPod16LexAtom partLeftAtom = true)
    (hMatchPartRight : isStdPartRightPod16LexAtom partRightAtom = true)
    (hMatchInsSortInc : isStdInsSortIncPod16LexAtom insSortIncAtom sort3Sym sort4Sym sort5Sym = true)
    (hMatchSiftDown : isStdSiftDownPod16LexAtom siftDownAtom = true)
    (hMatchPopHeap : isStdPopHeapPod16LexAtom popHeapAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeSort3 : ctx ⊢ CodeAtomLoaded sort3Atom pl)
    (hCodeSort4 : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hVenSort4 : ctx ⊢ AtomVeneersLoaded sort4Atom pl)
    (hCodeSort5 : ctx ⊢ CodeAtomLoaded sort5Atom pl)
    (hVenSort5 : ctx ⊢ AtomVeneersLoaded sort5Atom pl)
    (hCodePartLeft : ctx ⊢ CodeAtomLoaded partLeftAtom pl)
    (hCodePartRight : ctx ⊢ CodeAtomLoaded partRightAtom pl)
    (hCodeInsSortInc : ctx ⊢ CodeAtomLoaded insSortIncAtom pl)
    (hVenInsSortInc : ctx ⊢ AtomVeneersLoaded insSortIncAtom pl)
    (hCodeSiftDown : ctx ⊢ CodeAtomLoaded siftDownAtom pl)
    (hCodePopHeap : ctx ⊢ CodeAtomLoaded popHeapAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hSort3Addr : pl.symAddr sort3Sym = pl.atomAddr sort3Atom.id)
    (hSort4Addr : pl.symAddr sort4Sym = pl.atomAddr sort4Atom.id)
    (hSort5Addr : pl.symAddr sort5Sym = pl.atomAddr sort5Atom.id)
    (hPartLeftAddr : pl.symAddr partLeftSym = pl.atomAddr partLeftAtom.id)
    (hPartRightAddr : pl.symAddr partRightSym = pl.atomAddr partRightAtom.id)
    (hInsSortIncAddr : pl.symAddr insSortIncSym = pl.atomAddr insSortIncAtom.id)
    (hSiftDownAddr : pl.symAddr siftDownSym = pl.atomAddr siftDownAtom.id)
    (hPopHeapAddr : pl.symAddr popHeapSym = pl.atomAddr popHeapAtom.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortPod16LexTopSpec reader xs depth).toAbiSpec .sysv :=
  fnSpecAt_iff_abiCallOk.mp
    (libcxx_std_introsort_pod16_lex_top_bundled_fnSpecAt reader xs depth
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym hMatchIntrosort hMatchSort3 hMatchSort4 hMatchSort5 hMatchPartLeft
      hMatchPartRight hMatchInsSortInc hMatchSiftDown hMatchPopHeap
      hCodeIntrosort hVenIntrosort hCodeSort3 hCodeSort4 hVenSort4 hCodeSort5 hVenSort5
      hCodePartLeft hCodePartRight hCodeInsSortInc hVenInsSortInc hCodeSiftDown hCodePopHeap
      hSelfAddr hSort3Addr hSort4Addr hSort5Addr hPartLeftAddr hPartRightAddr hInsSortIncAddr
      hSiftDownAddr hPopHeapAddr hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft
      hWeakPartRight hWeakInsSortInc hWeakSiftDown hWeakPopHeap)

end

end VerifiedLibraries.Libcxx.Sort
