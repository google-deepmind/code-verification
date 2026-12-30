/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.HeapsortU32U32
public import VerifiedLibraries.RustStd.Proofs.Sort.HeapsortU32Usize
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U32U32
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U32Usize
public import VerifiedLibraries.RustStd.Proofs.Sort.Sort4StableU32Usize
public import VerifiedLibraries.RustStd.Proofs.Sort.Sort8StableU32Usize
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32Usize
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortU32U32
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortU32Usize

/-!
# Turnkey Bundled ProofLib V5 Templates for Rust 1.98.1 Pair `core::slice::sort::unstable`

Opt-in umbrella bundling the ProofLib V5 machine-code templates for Rust 1.98.1 lexicographic
`PartialOrd::lt` pair `sort_unstable` (`(u32, u32)` 8-byte and `(u32, usize)` 16-byte pairs)
into single-call `FnSpecAt` and `AbiCallOk` theorems requiring only:

1. `by decide` byte-and-relocation checks (`isHeapsort*Atom`, `isMedian3Rec*Atom`,
   `isSort4StableU32UsizeAtom`, `isSort8StableU32UsizeAtom`, `isQuicksort*Atom`,
   `isIpnsort*Atom`),
2. `CodeAtomLoaded` (and `AtomVeneersLoaded` for atoms with external relocations; zero-reloc
   atoms `heapsort`, `median3_rec`, and `sort4_stable` discharge `AtomVeneersLoaded`
   automatically),
3. the address link `pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id`, and
4. for `(u32, u32)`, a `memcpy` `FnSpecAt` contract (`ipnsortMemcpySpec`, directly compatible
   with `MuslRust.memcpySpec` / `Musl.memcpySpec`).

Kept out of the bare `VerifiedLibraries.RustStd` umbrella so consumers opt in directly with a
minimal `.olean` cone.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure

private theorem pairAtomVeneersLoaded_of_relocs_nil {ctx : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} (hNil : atom.relocs = []) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (Entails.trans (pure_intro trivial) (Entails.of_eq pure_true))
    (atomVeneersLoaded_of_noRelocs hNil)

private theorem pairIsZeroRelocSortAtom_relocs_nil {canon atom : CodeAtom}
    (h : isZeroRelocSortAtom canon atom = true) : atom.relocs = [] := by
  unfold isZeroRelocSortAtom at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h.1.2

/-! ## 1. Bundled `(u32, u32)` Templates -/

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::quicksort::quicksort<(u32, u32)>`,
    discharging its `median3_rec` and `heapsort` callees internally. -/
public theorem ruststd_quicksort_u32_u32_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU32U32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32U32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32U32Atom heapsortAtom = true)
    (hStack : quicksortU32U32StackNeed limit len memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortAtom.id)
      (quicksortU32U32Spec bs len anc limit stackNeed) := by
  have hMed3Ven : ctx ⊢ AtomVeneersLoaded median3Atom pl :=
    pairAtomVeneersLoaded_of_relocs_nil (pairIsZeroRelocSortAtom_relocs_nil hMed3Match)
  have hHeapVen : ctx ⊢ AtomVeneersLoaded heapsortAtom pl :=
    pairAtomVeneersLoaded_of_relocs_nil (pairIsZeroRelocSortAtom_relocs_nil hHeapMatch)
  exact ruststd_quicksort_u32_u32_fnSpecAt quicksortAtom median3Atom.id heapsortSym panicSym
    bs len anc limit stackNeed memcpyStack hQuickMatch hStack hQuickCode hQuickVen
    (fun base subBs subLen lo hi iA iB iC n hn =>
      ruststd_median3_rec_u32_u32_fnSpecAt median3Atom hMed3Match .full base subBs subLen lo hi
        iA iB iC n (median3StackNeed (len / 8)) (median3StackNeed_mono_of_le hn) hMed3Code hMed3Ven)
    (fun subBs subLen => by
      rw [hHeapAddr]
      exact ruststd_heapsort_u32_u32_fnSpecAt heapsortAtom subBs subLen 0 hHeapMatch hHeapCode hHeapVen)
    hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::quicksort::quicksort<(u32, u32)>`. -/
public theorem ruststd_quicksort_u32_u32_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU32U32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32U32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32U32Atom heapsortAtom = true)
    (hStack : quicksortU32U32StackNeed limit len memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr quicksortAtom.id) ctx
      (quicksortU32U32Spec bs len anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_quicksort_u32_u32_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym bs len anc limit stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::ipnsort<(u32, u32)>`,
    discharging `quicksort`, `median3_rec`, and `heapsort` internally. -/
public theorem ruststd_ipnsort_u32_u32_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU32U32Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU32U32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32U32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32U32Atom heapsortAtom = true)
    (hStack : quicksortU32U32StackNeed (ipnsortLimit len) len memcpyStack ≤ stackNeed)
    (hIpnCode : ctx ⊢ CodeAtomLoaded ipnsortAtom pl)
    (hIpnVen : ctx ⊢ AtomVeneersLoaded ipnsortAtom pl)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortAtom.id) (ipnsortU32U32Spec bs len stackNeed) :=
  ruststd_ipnsort_u32_u32_fnSpecAt ipnsortAtom quicksortAtom.id bs len stackNeed
    hIpnMatch hIpnCode hIpnVen
    (ruststd_quicksort_u32_u32_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym bs len none (ipnsortLimit len) stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::ipnsort<(u32, u32)>`. -/
public theorem ruststd_ipnsort_u32_u32_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU32U32Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU32U32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32U32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32U32Atom heapsortAtom = true)
    (hStack : quicksortU32U32StackNeed (ipnsortLimit len) len memcpyStack ≤ stackNeed)
    (hIpnCode : ctx ⊢ CodeAtomLoaded ipnsortAtom pl)
    (hIpnVen : ctx ⊢ AtomVeneersLoaded ipnsortAtom pl)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr ipnsortAtom.id) ctx
      (ipnsortU32U32Spec bs len stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u32_u32_bundled_fnSpecAt ipnsortAtom quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym bs len stackNeed memcpyStack
      hIpnMatch hQuickMatch hMed3Match hHeapMatch hStack
      hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy)

/-! ## 2. Bundled `(u32, usize)` Templates -/

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::shared::smallsort::sort8_stable<(u32, usize)>`,
    discharging `sort4_stable` internally. -/
public theorem ruststd_sort8_stable_u32_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (sort8Atom sort4Atom : CodeAtom)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat := 48)
    (hSort8Match : isSort8StableU32UsizeAtom sort8Atom sort4Atom.id panicSym = true)
    (hSort4Match : isSort4StableU32UsizeAtom sort4Atom = true)
    (hStack : 48 ≤ mcs)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8Atom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8Atom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4Atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sort8Atom.id)
      (sort8StableU32UsizeSpec dq srcBs mcs) := by
  have hSort4Ven : ctx ⊢ AtomVeneersLoaded sort4Atom pl :=
    pairAtomVeneersLoaded_of_relocs_nil (pairIsZeroRelocSortAtom_relocs_nil hSort4Match)
  exact ruststd_sort8_stable_u32_usize_fnSpecAt sort8Atom sort4Atom.id panicSym
    hSort8Match dq srcBs mcs hStack hSort8Code hSort8Ven
    (fun subBs =>
      ruststd_sort4_stable_u32_usize_fnSpecAt sort4Atom hSort4Match dq subBs 0 hSort4Code hSort4Ven)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::shared::smallsort::sort8_stable<(u32, usize)>`. -/
public theorem ruststd_sort8_stable_u32_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (sort8Atom sort4Atom : CodeAtom)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (mcs : Nat := 48)
    (hSort8Match : isSort8StableU32UsizeAtom sort8Atom sort4Atom.id panicSym = true)
    (hSort4Match : isSort4StableU32UsizeAtom sort4Atom = true)
    (hStack : 48 ≤ mcs)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8Atom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8Atom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4Atom pl) :
    AbiCallOk onExit (pl.atomAddr sort8Atom.id) ctx
      (sort8StableU32UsizeSpec dq srcBs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_sort8_stable_u32_usize_bundled_fnSpecAt sort8Atom sort4Atom panicSym
      dq srcBs mcs hSort8Match hSort4Match hStack hSort8Code hSort8Ven hSort4Code)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::quicksort::quicksort<(u32, usize)>`,
    discharging `sort8_stable`, `median3_rec`, `heapsort`, and `sort4_stable` internally. -/
public theorem ruststd_quicksort_u32_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom sort8Atom median3Atom sort4Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (hQuickMatch : isQuicksortU32UsizeAtom quicksortAtom sort8Atom.id median3Atom.id
      sort4Atom.id heapsortSym panicSym = true)
    (hSort8Match : isSort8StableU32UsizeAtom sort8Atom sort4Atom.id panicSym = true)
    (hMed3Match : isMedian3RecU32UsizeAtom median3Atom = true)
    (hSort4Match : isSort4StableU32UsizeAtom sort4Atom = true)
    (hHeapMatch : isHeapsortU32UsizeAtom heapsortAtom = true)
    (hStack : quicksortU32UsizeStackNeed limit len ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8Atom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8Atom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortAtom.id)
      (quicksortU32UsizeSpec bs len anc limit stackNeed) := by
  have hMed3Ven : ctx ⊢ AtomVeneersLoaded median3Atom pl :=
    pairAtomVeneersLoaded_of_relocs_nil (pairIsZeroRelocSortAtom_relocs_nil hMed3Match)
  have hSort4Ven : ctx ⊢ AtomVeneersLoaded sort4Atom pl :=
    pairAtomVeneersLoaded_of_relocs_nil (pairIsZeroRelocSortAtom_relocs_nil hSort4Match)
  have hHeapVen : ctx ⊢ AtomVeneersLoaded heapsortAtom pl :=
    pairAtomVeneersLoaded_of_relocs_nil (pairIsZeroRelocSortAtom_relocs_nil hHeapMatch)
  exact ruststd_quicksort_u32_usize_fnSpecAt quicksortAtom sort8Atom.id median3Atom.id
    sort4Atom.id heapsortSym panicSym bs len anc limit stackNeed
    hQuickMatch hStack hQuickCode hQuickVen
    (fun subBs =>
      ruststd_sort8_stable_u32_usize_bundled_fnSpecAt sort8Atom sort4Atom panicSym .full subBs 48
        hSort8Match hSort4Match (Nat.le_refl _) hSort8Code hSort8Ven hSort4Code)
    (fun base subBs subLen lo hi iA iB iC n hn =>
      ruststd_median3_rec_u32_usize_fnSpecAt median3Atom hMed3Match .full base subBs subLen lo hi
        iA iB iC n (median3StackNeed (len / 8)) (median3StackNeed_mono_of_le hn) hMed3Code hMed3Ven)
    (fun subBs subLen => by
      rw [hHeapAddr]
      exact ruststd_heapsort_u32_usize_fnSpecAt heapsortAtom subBs subLen 16 (Nat.le_refl _)
        hHeapMatch hHeapCode hHeapVen)
    (fun subBs =>
      ruststd_sort4_stable_u32_usize_fnSpecAt sort4Atom hSort4Match .full subBs 0 hSort4Code hSort4Ven)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::quicksort::quicksort<(u32, usize)>`. -/
public theorem ruststd_quicksort_u32_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom sort8Atom median3Atom sort4Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (hQuickMatch : isQuicksortU32UsizeAtom quicksortAtom sort8Atom.id median3Atom.id
      sort4Atom.id heapsortSym panicSym = true)
    (hSort8Match : isSort8StableU32UsizeAtom sort8Atom sort4Atom.id panicSym = true)
    (hMed3Match : isMedian3RecU32UsizeAtom median3Atom = true)
    (hSort4Match : isSort4StableU32UsizeAtom sort4Atom = true)
    (hHeapMatch : isHeapsortU32UsizeAtom heapsortAtom = true)
    (hStack : quicksortU32UsizeStackNeed limit len ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8Atom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8Atom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id) :
    AbiCallOk onExit (pl.atomAddr quicksortAtom.id) ctx
      (quicksortU32UsizeSpec bs len anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_quicksort_u32_usize_bundled_fnSpecAt quicksortAtom sort8Atom median3Atom sort4Atom
      heapsortAtom heapsortSym panicSym bs len anc limit stackNeed
      hQuickMatch hSort8Match hMed3Match hSort4Match hHeapMatch hStack
      hQuickCode hQuickVen hSort8Code hSort8Ven hMed3Code hSort4Code hHeapCode hHeapAddr)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::ipnsort<(u32, usize)>`,
    discharging `quicksort`, `sort8_stable`, `median3_rec`, `sort4_stable`, and `heapsort`
    internally. -/
public theorem ruststd_ipnsort_u32_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom sort8Atom median3Atom sort4Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len stackNeed : Nat)
    (hIpnMatch : isIpnsortU32UsizeAtom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU32UsizeAtom quicksortAtom sort8Atom.id median3Atom.id
      sort4Atom.id heapsortSym panicSym = true)
    (hSort8Match : isSort8StableU32UsizeAtom sort8Atom sort4Atom.id panicSym = true)
    (hMed3Match : isMedian3RecU32UsizeAtom median3Atom = true)
    (hSort4Match : isSort4StableU32UsizeAtom sort4Atom = true)
    (hHeapMatch : isHeapsortU32UsizeAtom heapsortAtom = true)
    (hStack : quicksortU32UsizeStackNeed (ipnsortLimit len) len ≤ stackNeed)
    (hIpnCode : ctx ⊢ CodeAtomLoaded ipnsortAtom pl)
    (hIpnVen : ctx ⊢ AtomVeneersLoaded ipnsortAtom pl)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8Atom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8Atom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortAtom.id) (ipnsortU32UsizeSpec bs len stackNeed) :=
  ruststd_ipnsort_u32_usize_fnSpecAt ipnsortAtom quicksortAtom.id bs len stackNeed
    hIpnMatch hIpnCode hIpnVen
    (ruststd_quicksort_u32_usize_bundled_fnSpecAt quicksortAtom sort8Atom median3Atom sort4Atom
      heapsortAtom heapsortSym panicSym bs len none (ipnsortLimit len) stackNeed
      hQuickMatch hSort8Match hMed3Match hSort4Match hHeapMatch hStack
      hQuickCode hQuickVen hSort8Code hSort8Ven hMed3Code hSort4Code hHeapCode hHeapAddr)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::ipnsort<(u32, usize)>`. -/
public theorem ruststd_ipnsort_u32_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom sort8Atom median3Atom sort4Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len stackNeed : Nat)
    (hIpnMatch : isIpnsortU32UsizeAtom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU32UsizeAtom quicksortAtom sort8Atom.id median3Atom.id
      sort4Atom.id heapsortSym panicSym = true)
    (hSort8Match : isSort8StableU32UsizeAtom sort8Atom sort4Atom.id panicSym = true)
    (hMed3Match : isMedian3RecU32UsizeAtom median3Atom = true)
    (hSort4Match : isSort4StableU32UsizeAtom sort4Atom = true)
    (hHeapMatch : isHeapsortU32UsizeAtom heapsortAtom = true)
    (hStack : quicksortU32UsizeStackNeed (ipnsortLimit len) len ≤ stackNeed)
    (hIpnCode : ctx ⊢ CodeAtomLoaded ipnsortAtom pl)
    (hIpnVen : ctx ⊢ AtomVeneersLoaded ipnsortAtom pl)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8Atom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8Atom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id) :
    AbiCallOk onExit (pl.atomAddr ipnsortAtom.id) ctx
      (ipnsortU32UsizeSpec bs len stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u32_usize_bundled_fnSpecAt ipnsortAtom quicksortAtom sort8Atom median3Atom
      sort4Atom heapsortAtom heapsortSym panicSym bs len stackNeed
      hIpnMatch hQuickMatch hSort8Match hMed3Match hSort4Match hHeapMatch hStack
      hIpnCode hIpnVen hQuickCode hQuickVen hSort8Code hSort8Ven hMed3Code hSort4Code
      hHeapCode hHeapAddr)

end VerifiedLibraries.RustStd.Sort
