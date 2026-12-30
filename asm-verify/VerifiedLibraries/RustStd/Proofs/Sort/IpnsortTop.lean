/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.HeapsortU64
public import VerifiedLibraries.RustStd.Proofs.Sort.HeapsortU32
public import VerifiedLibraries.RustStd.Proofs.Sort.HeapsortU16
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U64
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U32
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U16
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU64
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU16
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortU64
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortU32
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortU16

/-!
# Turnkey Bundled ProofLib V5 Templates for Rust 1.98.1 `core::slice::sort::unstable`

Bundles the four ProofLib V5 machine-code templates (`heapsort`, `median3_rec`, `quicksort`,
`ipnsort`) for each ascending scalar element width (`u64`/`usize`, `u32`, `u16`) into
single-call `FnSpecAt` and `AbiCallOk` theorems requiring only:

1. `by decide` byte-and-relocation checks (`isHeapsort*Atom`, `isMedian3Rec*Atom`,
   `isQuicksort*Atom`, `isIpnsort*Atom`),
2. `CodeAtomLoaded` (and `AtomVeneersLoaded` for `quicksort`/`ipnsort`; zero-reloc atoms
   `heapsort` and `median3_rec` discharge `AtomVeneersLoaded` automatically),
3. the address link `pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id`, and
4. a `memcpy` `FnSpecAt` contract (`ipnsortMemcpySpec`, directly compatible with
   `MuslRust.memcpySpec` / `Musl.memcpySpec`).

On AArch64 (`usize = u64`), `rustc 1.98.1` emits byte-identical code for `u64` and `usize`, so
the `*_usize_*` theorems alias the `*_u64_*` theorems directly.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort

private theorem driftsortMedian3Depth_mono : ∀ {n m : Nat}, n ≤ m →
    driftsortMedian3Depth n ≤ driftsortMedian3Depth m := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ {m}, n ≤ m →
      driftsortMedian3Depth n ≤ driftsortMedian3Depth m) n ?_
  intro n ih m hle
  rw [driftsortMedian3Depth.eq_def, driftsortMedian3Depth.eq_def]
  dsimp only
  split
  · split <;> omega
  · split
    · omega
    · have hsub : n / 8 < n := Nat.div_lt_self (by omega) (by omega)
      have hle' : n / 8 ≤ m / 8 := Nat.div_le_div_right hle
      have hrec := ih (n / 8) hsub hle'
      omega

/-- `median3StackNeed` is monotone in the chunk length `n`. -/
public theorem median3StackNeed_mono {n m : Nat} (hle : n ≤ m) :
    median3StackNeed n ≤ median3StackNeed m := by
  unfold median3StackNeed
  have h := driftsortMedian3Depth_mono hle
  omega

private theorem atomVeneersLoaded_of_relocs_nil {ctx : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} (hNil : atom.relocs = []) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (Entails.trans (pure_intro trivial) (Entails.of_eq pure_true))
    (atomVeneersLoaded_of_noRelocs hNil)

private theorem isZeroRelocSortAtom_relocs_nil {canon atom : CodeAtom}
    (h : isZeroRelocSortAtom canon atom = true) : atom.relocs = [] := by
  unfold isZeroRelocSortAtom at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h.1.2

/-! ## 1. Bundled `u64` / `usize` Templates -/

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::quicksort::quicksort<u64/usize>`,
    discharging its `median3_rec` and `heapsort` callees internally. -/
public theorem ruststd_quicksort_u64_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortAtom.id)
      (quicksortU64Spec xs anc limit stackNeed) := by
  have hMed3Ven : ctx ⊢ AtomVeneersLoaded median3Atom pl :=
    atomVeneersLoaded_of_relocs_nil (isZeroRelocSortAtom_relocs_nil hMed3Match)
  have hHeapVen : ctx ⊢ AtomVeneersLoaded heapsortAtom pl :=
    atomVeneersLoaded_of_relocs_nil (isZeroRelocSortAtom_relocs_nil hHeapMatch)
  exact ruststd_quicksort_u64_fnSpecAt quicksortAtom median3Atom.id heapsortSym panicSym
    xs anc limit stackNeed memcpyStack hQuickMatch hStack hQuickCode hQuickVen
    (fun base ys iA iB iC n hn =>
      ruststd_median3_rec_u64_fnSpecAt median3Atom hMed3Match .full base ys iA iB iC n
        (median3StackNeed (xs.length / 8)) (median3StackNeed_mono hn) hMed3Code hMed3Ven)
    (fun ys => by
      rw [hHeapAddr]
      exact ruststd_heapsort_u64_fnSpecAt heapsortAtom ys 0 hHeapMatch hHeapCode hHeapVen)
    hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::quicksort::quicksort<u64/usize>`. -/
public theorem ruststd_quicksort_u64_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr quicksortAtom.id) ctx
      (quicksortU64Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_quicksort_u64_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs anc limit stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::ipnsort<u64/usize>`,
    discharging `quicksort`, `median3_rec`, and `heapsort` internally. -/
public theorem ruststd_ipnsort_u64_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU64Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortAtom.id) (ipnsortU64Spec xs stackNeed) :=
  ruststd_ipnsort_u64_fnSpecAt ipnsortAtom quicksortAtom.id xs stackNeed
    hIpnMatch hIpnCode hIpnVen
    (ruststd_quicksort_u64_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs none (ipnsortLimit xs.length) stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::ipnsort<u64/usize>`. -/
public theorem ruststd_ipnsort_u64_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU64Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
      (ipnsortU64Spec xs stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u64_bundled_fnSpecAt ipnsortAtom quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs stackNeed memcpyStack
      hIpnMatch hQuickMatch hMed3Match hHeapMatch hStack
      hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- `usize` alias of `ruststd_quicksort_u64_bundled_fnSpecAt` (`u64` and `usize` codegen is
    byte-identical on AArch64). -/
public theorem ruststd_quicksort_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortAtom.id)
      (quicksortU64Spec xs anc limit stackNeed) :=
  ruststd_quicksort_u64_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
    heapsortSym panicSym xs anc limit stackNeed memcpyStack
    hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
    hMed3Code hHeapCode hHeapAddr hMemcpy

/-- `usize` alias of `ruststd_quicksort_u64_bundled_abi_ok`. -/
public theorem ruststd_quicksort_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (anc : AncPivot 64) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr quicksortAtom.id) ctx
      (quicksortU64Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  ruststd_quicksort_u64_bundled_abi_ok quicksortAtom median3Atom heapsortAtom
    heapsortSym panicSym xs anc limit stackNeed memcpyStack
    hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
    hMed3Code hHeapCode hHeapAddr hMemcpy

/-- `usize` alias of `ruststd_ipnsort_u64_bundled_fnSpecAt`. -/
public theorem ruststd_ipnsort_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU64Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortAtom.id) (ipnsortU64Spec xs stackNeed) :=
  ruststd_ipnsort_u64_bundled_fnSpecAt ipnsortAtom quicksortAtom median3Atom heapsortAtom
    heapsortSym panicSym xs stackNeed memcpyStack
    hIpnMatch hQuickMatch hMed3Match hHeapMatch hStack
    hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy

/-- `usize` alias of `ruststd_ipnsort_u64_bundled_abi_ok`. -/
public theorem ruststd_ipnsort_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 64)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU64Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU64Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU64Atom median3Atom = true)
    (hHeapMatch : isHeapsortU64Atom heapsortAtom = true)
    (hStack : quicksortU64StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
      (ipnsortU64Spec xs stackNeed).toAbiSpec .sysv :=
  ruststd_ipnsort_u64_bundled_abi_ok ipnsortAtom quicksortAtom median3Atom heapsortAtom
    heapsortSym panicSym xs stackNeed memcpyStack
    hIpnMatch hQuickMatch hMed3Match hHeapMatch hStack
    hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy

/-! ## 2. Bundled `u32` Templates -/

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::quicksort::quicksort<u32>`. -/
public theorem ruststd_quicksort_u32_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 32)) (anc : AncPivot 32) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32Atom heapsortAtom = true)
    (hStack : quicksortU32StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortAtom.id)
      (quicksortU32Spec xs anc limit stackNeed) :=
  ruststd_quicksort_u32_fnSpecAt quicksortAtom median3Atom.id heapsortSym panicSym
    xs anc limit stackNeed memcpyStack hQuickMatch hStack hQuickCode hQuickVen
    (fun base ys iA iB iC n hn =>
      ruststd_median3_rec_u32_fnSpecAt median3Atom .full base ys iA iB iC n
        (median3StackNeed (xs.length / 8)) (median3StackNeed_mono hn) hMed3Match hMed3Code)
    (fun ys => by
      rw [hHeapAddr]
      exact ruststd_heapsort_u32_fnSpecAt heapsortAtom ys 0 hHeapMatch hHeapCode)
    hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::quicksort::quicksort<u32>`. -/
public theorem ruststd_quicksort_u32_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 32)) (anc : AncPivot 32) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32Atom heapsortAtom = true)
    (hStack : quicksortU32StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr quicksortAtom.id) ctx
      (quicksortU32Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_quicksort_u32_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs anc limit stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::ipnsort<u32>`. -/
public theorem ruststd_ipnsort_u32_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 32)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU32Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32Atom heapsortAtom = true)
    (hStack : quicksortU32StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortAtom.id) (ipnsortU32Spec xs stackNeed) :=
  ruststd_ipnsort_u32_fnSpecAt ipnsortAtom quicksortAtom.id xs stackNeed
    hIpnMatch hIpnCode hIpnVen
    (ruststd_quicksort_u32_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs none (ipnsortLimit xs.length) stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::ipnsort<u32>`. -/
public theorem ruststd_ipnsort_u32_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 32)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU32Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU32Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU32Atom median3Atom = true)
    (hHeapMatch : isHeapsortU32Atom heapsortAtom = true)
    (hStack : quicksortU32StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
      (ipnsortU32Spec xs stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u32_bundled_fnSpecAt ipnsortAtom quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs stackNeed memcpyStack
      hIpnMatch hQuickMatch hMed3Match hHeapMatch hStack
      hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy)

/-! ## 3. Bundled `u16` Templates -/

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::quicksort::quicksort<u16>`. -/
public theorem ruststd_quicksort_u16_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 16)) (anc : AncPivot 16) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU16Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU16Atom median3Atom = true)
    (hHeapMatch : isHeapsortU16Atom heapsortAtom = true)
    (hStack : quicksortU16StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortAtom.id)
      (quicksortU16Spec xs anc limit stackNeed) :=
  ruststd_quicksort_u16_fnSpecAt quicksortAtom median3Atom.id heapsortSym panicSym
    xs anc limit stackNeed memcpyStack hQuickMatch hStack hQuickCode hQuickVen
    (fun base ys iA iB iC n hn =>
      ruststd_median3_rec_u16_fnSpecAt median3Atom .full base ys iA iB iC n
        (median3StackNeed (xs.length / 8)) (median3StackNeed_mono hn) hMed3Match hMed3Code)
    (fun ys => by
      rw [hHeapAddr]
      exact ruststd_heapsort_u16_fnSpecAt heapsortAtom ys 0 hHeapMatch hHeapCode)
    hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::quicksort::quicksort<u16>`. -/
public theorem ruststd_quicksort_u16_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 16)) (anc : AncPivot 16) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hQuickMatch : isQuicksortU16Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU16Atom median3Atom = true)
    (hHeapMatch : isHeapsortU16Atom heapsortAtom = true)
    (hStack : quicksortU16StackNeed limit xs.length memcpyStack ≤ stackNeed)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3Atom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortAtom pl)
    (hHeapAddr : pl.symAddr heapsortSym = pl.atomAddr heapsortAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr quicksortAtom.id) ctx
      (quicksortU16Spec xs anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_quicksort_u16_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs anc limit stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::unstable::ipnsort<u16>`. -/
public theorem ruststd_ipnsort_u16_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 16)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU16Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU16Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU16Atom median3Atom = true)
    (hHeapMatch : isHeapsortU16Atom heapsortAtom = true)
    (hStack : quicksortU16StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortAtom.id) (ipnsortU16Spec xs stackNeed) :=
  ruststd_ipnsort_u16_fnSpecAt ipnsortAtom quicksortAtom.id xs stackNeed
    hIpnMatch hIpnCode hIpnVen
    (ruststd_quicksort_u16_bundled_fnSpecAt quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs none (ipnsortLimit xs.length) stackNeed memcpyStack
      hQuickMatch hMed3Match hHeapMatch hStack hQuickCode hQuickVen
      hMed3Code hHeapCode hHeapAddr hMemcpy)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::unstable::ipnsort<u16>`. -/
public theorem ruststd_ipnsort_u16_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ipnsortAtom quicksortAtom median3Atom heapsortAtom : CodeAtom)
    (heapsortSym : String) (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (xs : List (BitVec 16)) (stackNeed : Nat) (memcpyStack : Nat := 0)
    (hIpnMatch : isIpnsortU16Atom ipnsortAtom quicksortAtom.id = true)
    (hQuickMatch : isQuicksortU16Atom quicksortAtom median3Atom.id heapsortSym panicSym = true)
    (hMed3Match : isMedian3RecU16Atom median3Atom = true)
    (hHeapMatch : isHeapsortU16Atom heapsortAtom = true)
    (hStack : quicksortU16StackNeed (ipnsortLimit xs.length) xs.length memcpyStack ≤ stackNeed)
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
      (ipnsortU16Spec xs stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u16_bundled_fnSpecAt ipnsortAtom quicksortAtom median3Atom heapsortAtom
      heapsortSym panicSym xs stackNeed memcpyStack
      hIpnMatch hQuickMatch hMed3Match hHeapMatch hStack
      hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy)

end VerifiedLibraries.RustStd.Sort
