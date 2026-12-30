/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64InsertionSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64PartialSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64BitsetPartition
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Sort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetInsertionSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetPartialSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosort

/-!
# Umbrella & Bundled End-to-End Theorems for LLVM 22 `libc++` `uint64_t*` Ascending Sort

Re-exports all 8 ProofLib V5 canonical byte-matched `libc++` `<__algorithm/sort.h>` 64-bit
unsigned-ascending runtime proofs covering both families:
1. **Branchless `uint64_t*` (`_UseBitsetPartition = true`, 5 atoms)**:
   `U64InsertionSort`, `U64PartialSort`, `U64BitsetPartition`, `U64Introsort`, `U64Sort`,
   with turnkey bundled theorems `libcxx_std_introsort_u64_bundled_{fnSpecAt,abi_ok}` and
   `libcxx_std_sort_u64_bundled_{fnSpecAt,abi_ok}`.
2. **Struct-wrapped 8-byte `uint64_t` (`_UseBitsetPartition = false`, 3 atoms)**:
   `U64NoBitsetInsertionSort`, `U64NoBitsetPartialSort`, `U64NoBitsetIntrosort`,
   with turnkey bundled theorems `libcxx_std_introsort_u64_nobitset_bundled_{fnSpecAt,abi_ok}`.

All matchers and bundled theorems are `TargetRef`-parametric, accepting both named `.sym` targets
(with arbitrary LLVM inline ABI tags) and section-local `.atom` targets (e.g. `--localize-hidden`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-- Bundled placement-generic `FnSpecAt` for `std::__1::__introsort<uint64_t*, true>` wiring
    `__bitset_partition`, `__partial_sort_impl`, and `__insertion_sort_incomplete` directly from
    their byte-matched carved `CodeAtom`s. -/
theorem libcxx_std_introsort_u64_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    (bitsetTgt : TargetRef := .sym stdBitsetPartitionU64Sym true)
    (partialTgt : TargetRef := .sym stdPartialSortU64Sym true)
    (insTgt : TargetRef := .sym stdInsertionSortU64Sym true)
    {introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatchIntrosort : isStdIntrosortU64Atom introsortTgt bitsetTgt partialTgt insTgt introsortAtom = true)
    (hMatchBitset : isStdBitsetPartitionU64Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU64Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU64Atom insAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hSelfAddr : pl.resolveTarget introsortTgt 0 = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.resolveTarget bitsetTgt 0 = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.resolveTarget partialTgt 0 = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.resolveTarget insTgt 0 = pl.atomAddr insAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget introsortTgt = false)
    (hWeakBitset : pl.isUndefWeakTarget bitsetTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget partialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget insTgt = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed) :=
  libcxx_std_introsort_u64_fnSpecAt xs depth leftmost dqSent sentVal stackNeed
    introsortTgt bitsetTgt partialTgt insTgt hDepth hStack hMatchIntrosort
    hCodeIntrosort hVenIntrosort hSelfAddr hWeakSelf hWeakBitset hWeakPartial hWeakIns
    (fun ys => by
      rw [hBitsetAddr]
      exact libcxx_std_bitset_partition_u64_fnSpecAt onExit pl ctx bitsetAtom ys 0 hMatchBitset hCodeBitset)
    (fun ys => by
      rw [hPartialAddr]
      exact libcxx_std_partial_sort_impl_u64_fnSpecAt onExit pl ctx partialAtom ys 0 hMatchPartial hCodePartial)
    (fun ys => by
      rw [hInsAddr]
      exact libcxx_std_insertion_sort_incomplete_u64_fnSpecAt onExit pl ctx insAtom ys 0 hMatchIns hCodeIns)

/-- Bundled placement-generic `AbiCallOk` for `std::__1::__introsort<uint64_t*, true>`. -/
theorem libcxx_std_introsort_u64_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    (bitsetTgt : TargetRef := .sym stdBitsetPartitionU64Sym true)
    (partialTgt : TargetRef := .sym stdPartialSortU64Sym true)
    (insTgt : TargetRef := .sym stdInsertionSortU64Sym true)
    {introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatchIntrosort : isStdIntrosortU64Atom introsortTgt bitsetTgt partialTgt insTgt introsortAtom = true)
    (hMatchBitset : isStdBitsetPartitionU64Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU64Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU64Atom insAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hSelfAddr : pl.resolveTarget introsortTgt 0 = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.resolveTarget bitsetTgt 0 = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.resolveTarget partialTgt 0 = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.resolveTarget insTgt 0 = pl.atomAddr insAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget introsortTgt = false)
    (hWeakBitset : pl.isUndefWeakTarget bitsetTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget partialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget insTgt = false) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed).toAbiSpec .sysv :=
  libcxx_std_introsort_u64_abi_ok xs depth leftmost dqSent sentVal stackNeed
    introsortTgt bitsetTgt partialTgt insTgt hDepth hStack hMatchIntrosort
    hCodeIntrosort hVenIntrosort hSelfAddr hWeakSelf hWeakBitset hWeakPartial hWeakIns
    (fun ys => by
      rw [hBitsetAddr]
      exact libcxx_std_bitset_partition_u64_fnSpecAt onExit pl ctx bitsetAtom ys 0 hMatchBitset hCodeBitset)
    (fun ys => by
      rw [hPartialAddr]
      exact libcxx_std_partial_sort_impl_u64_fnSpecAt onExit pl ctx partialAtom ys 0 hMatchPartial hCodePartial)
    (fun ys => by
      rw [hInsAddr]
      exact libcxx_std_insertion_sort_incomplete_u64_fnSpecAt onExit pl ctx insAtom ys 0 hMatchIns hCodeIns)

/-- Bundled end-to-end `FnSpecAt` for `std::__1::__sort<uint64_t*>` wiring `__introsort`,
    `__bitset_partition`, `__partial_sort_impl`, and `__insertion_sort_incomplete` directly from
    their byte-matched carved `CodeAtom`s (`12192 ≤ stackNeed`, since `96 * 127 = 12192`). -/
theorem libcxx_std_sort_u64_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    (bitsetTgt : TargetRef := .sym stdBitsetPartitionU64Sym true)
    (partialTgt : TargetRef := .sym stdPartialSortU64Sym true)
    (insTgt : TargetRef := .sym stdInsertionSortU64Sym true)
    {sortAtom introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hStack : 96 * 127 ≤ stackNeed)
    (hMatchSort : isStdSortU64Atom introsortTgt sortAtom = true)
    (hMatchIntrosort : isStdIntrosortU64Atom introsortTgt bitsetTgt partialTgt insTgt introsortAtom = true)
    (hMatchBitset : isStdBitsetPartitionU64Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU64Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU64Atom insAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ AtomVeneersLoaded sortAtom pl)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hIntrosortAddr : pl.resolveTarget introsortTgt 0 = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.resolveTarget bitsetTgt 0 = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.resolveTarget partialTgt 0 = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.resolveTarget insTgt 0 = pl.atomAddr insAtom.id)
    (hWeakIntrosort : pl.isUndefWeakTarget introsortTgt = false)
    (hWeakBitset : pl.isUndefWeakTarget bitsetTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget partialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget insTgt = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id) (stdSortU64Spec xs stackNeed) :=
  libcxx_std_sort_u64_fnSpecAt xs stackNeed introsortTgt hMatchSort hCodeSort hVenSort hWeakIntrosort
    (fun depth hDepth127 => by
      rw [hIntrosortAddr]
      exact libcxx_std_introsort_u64_bundled_fnSpecAt xs depth true .full 0#64 stackNeed
        introsortTgt bitsetTgt partialTgt insTgt (by omega) (by omega)
        hMatchIntrosort hMatchBitset hMatchPartial hMatchIns
        hCodeIntrosort hVenIntrosort hCodeBitset hCodePartial hCodeIns
        hIntrosortAddr hBitsetAddr hPartialAddr hInsAddr
        hWeakIntrosort hWeakBitset hWeakPartial hWeakIns)

/-- Bundled end-to-end `AbiCallOk` for `std::__1::__sort<uint64_t*>`. -/
theorem libcxx_std_sort_u64_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    (bitsetTgt : TargetRef := .sym stdBitsetPartitionU64Sym true)
    (partialTgt : TargetRef := .sym stdPartialSortU64Sym true)
    (insTgt : TargetRef := .sym stdInsertionSortU64Sym true)
    {sortAtom introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hStack : 96 * 127 ≤ stackNeed)
    (hMatchSort : isStdSortU64Atom introsortTgt sortAtom = true)
    (hMatchIntrosort : isStdIntrosortU64Atom introsortTgt bitsetTgt partialTgt insTgt introsortAtom = true)
    (hMatchBitset : isStdBitsetPartitionU64Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU64Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU64Atom insAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ AtomVeneersLoaded sortAtom pl)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hIntrosortAddr : pl.resolveTarget introsortTgt 0 = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.resolveTarget bitsetTgt 0 = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.resolveTarget partialTgt 0 = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.resolveTarget insTgt 0 = pl.atomAddr insAtom.id)
    (hWeakIntrosort : pl.isUndefWeakTarget introsortTgt = false)
    (hWeakBitset : pl.isUndefWeakTarget bitsetTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget partialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget insTgt = false) :
    AbiCallOk onExit (pl.atomAddr sortAtom.id) ctx (stdSortU64Spec xs stackNeed).toAbiSpec .sysv :=
  libcxx_std_sort_u64_abi_ok xs stackNeed introsortTgt hMatchSort hCodeSort hVenSort hWeakIntrosort
    (fun depth hDepth127 => by
      rw [hIntrosortAddr]
      exact libcxx_std_introsort_u64_bundled_fnSpecAt xs depth true .full 0#64 stackNeed
        introsortTgt bitsetTgt partialTgt insTgt (by omega) (by omega)
        hMatchIntrosort hMatchBitset hMatchPartial hMatchIns
        hCodeIntrosort hVenIntrosort hCodeBitset hCodePartial hCodeIns
        hIntrosortAddr hBitsetAddr hPartialAddr hInsAddr
        hWeakIntrosort hWeakBitset hWeakPartial hWeakIns)

/-- Bundled placement-generic `FnSpecAt` for `std::__1::__introsort<u64_struct*, false>`
    (`_UseBitsetPartition = false`, 8-byte unsigned `uint64_t` struct wrapper) wiring
    `__partial_sort_impl` and `__insertion_sort_incomplete` directly from their byte-matched
    carved `CodeAtom`s. -/
theorem libcxx_std_introsort_u64_nobitset_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (nbIntrosortTgt : TargetRef := .sym stdIntrosortU64NoBitsetSym true)
    (nbPartialTgt : TargetRef := .sym stdPartialSortU64NoBitsetSym true)
    (nbInsTgt : TargetRef := .sym stdInsertionSortU64NoBitsetSym true)
    {introsortAtom partialAtom insAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 80 * (depth + 1) ≤ stackNeed)
    (hMatchIntrosort : isStdIntrosortU64NoBitsetAtom nbIntrosortTgt nbPartialTgt nbInsTgt introsortAtom = true)
    (hMatchPartial : isStdPartialSortU64NoBitsetAtom partialAtom = true)
    (hMatchIns : isStdInsertionSortU64NoBitsetAtom insAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hSelfAddr : pl.resolveTarget nbIntrosortTgt 0 = pl.atomAddr introsortAtom.id)
    (hPartialAddr : pl.resolveTarget nbPartialTgt 0 = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.resolveTarget nbInsTgt 0 = pl.atomAddr insAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget nbIntrosortTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget nbPartialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget nbInsTgt = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed) :=
  libcxx_std_introsort_u64_nobitset_fnSpecAt xs depth leftmost dqSent sentVal stackNeed
    nbIntrosortTgt nbPartialTgt nbInsTgt hDepth hStack hMatchIntrosort
    hCodeIntrosort hVenIntrosort hSelfAddr hWeakSelf hWeakPartial hWeakIns
    (fun ys => by
      rw [hPartialAddr]
      exact libcxx_std_partial_sort_impl_u64_nobitset_fnSpecAt onExit pl ctx partialAtom ys 0
        hMatchPartial hCodePartial)
    (fun ys => by
      rw [hInsAddr]
      exact libcxx_std_insertion_sort_incomplete_u64_nobitset_fnSpecAt onExit pl ctx insAtom ys 0
        hMatchIns hCodeIns)

/-- Bundled placement-generic `AbiCallOk` for `std::__1::__introsort<u64_struct*, false>`. -/
theorem libcxx_std_introsort_u64_nobitset_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (nbIntrosortTgt : TargetRef := .sym stdIntrosortU64NoBitsetSym true)
    (nbPartialTgt : TargetRef := .sym stdPartialSortU64NoBitsetSym true)
    (nbInsTgt : TargetRef := .sym stdInsertionSortU64NoBitsetSym true)
    {introsortAtom partialAtom insAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 80 * (depth + 1) ≤ stackNeed)
    (hMatchIntrosort : isStdIntrosortU64NoBitsetAtom nbIntrosortTgt nbPartialTgt nbInsTgt introsortAtom = true)
    (hMatchPartial : isStdPartialSortU64NoBitsetAtom partialAtom = true)
    (hMatchIns : isStdInsertionSortU64NoBitsetAtom insAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hSelfAddr : pl.resolveTarget nbIntrosortTgt 0 = pl.atomAddr introsortAtom.id)
    (hPartialAddr : pl.resolveTarget nbPartialTgt 0 = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.resolveTarget nbInsTgt 0 = pl.atomAddr insAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget nbIntrosortTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget nbPartialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget nbInsTgt = false) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed).toAbiSpec .sysv :=
  libcxx_std_introsort_u64_nobitset_abi_ok xs depth leftmost dqSent sentVal stackNeed
    nbIntrosortTgt nbPartialTgt nbInsTgt hDepth hStack hMatchIntrosort
    hCodeIntrosort hVenIntrosort hSelfAddr hWeakSelf hWeakPartial hWeakIns
    (fun ys => by
      rw [hPartialAddr]
      exact libcxx_std_partial_sort_impl_u64_nobitset_fnSpecAt onExit pl ctx partialAtom ys 0
        hMatchPartial hCodePartial)
    (fun ys => by
      rw [hInsAddr]
      exact libcxx_std_insertion_sort_incomplete_u64_nobitset_fnSpecAt onExit pl ctx insAtom ys 0
        hMatchIns hCodeIns)

end VerifiedLibraries.Libcxx.SortU64

end
