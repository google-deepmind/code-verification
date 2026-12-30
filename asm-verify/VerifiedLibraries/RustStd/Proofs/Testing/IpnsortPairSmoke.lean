/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairTop

/-!
# Smoke & Byte-Match Composition Tests for Pair `ipnsort` Templates (`Testing.IpnsortPairSmoke`)

Exercises end-to-end `by decide` canonical atom matching and bundled `FnSpecAt` / `AbiCallOk`
composition for Rust 1.98.1 lexicographic `(u32, u32)` and `(u32, usize)` `ipnsort` templates
without importing `ProofLib.Arm64.V5` or any `Generated/` module.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Testing

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Sort

private theorem canon_u32_u32_match :
    isHeapsortU32U32Atom heapsortU32U32CanonAtom = true ∧
    isMedian3RecU32U32Atom median3RecU32U32CanonAtom = true ∧
    isQuicksortU32U32Atom quicksortU32U32CanonAtom canonMedian3RecU32U32AtomId
      ipnsortHeapsortU32U32Sym = true ∧
    isIpnsortU32U32Atom ipnsortU32U32CanonAtom canonQuicksortU32U32AtomId = true := by
  decide +kernel

private theorem canon_u32_usize_match :
    isHeapsortU32UsizeAtom heapsortU32UsizeCanonAtom = true ∧
    isMedian3RecU32UsizeAtom median3RecU32UsizeCanonAtom = true ∧
    isSort4StableU32UsizeAtom sort4StableU32UsizeCanonAtom = true ∧
    isSort8StableU32UsizeAtom sort8StableU32UsizeCanonAtom canonSort4StableU32UsizeAtomId = true ∧
    isQuicksortU32UsizeAtom quicksortU32UsizeCanonAtom canonSort8StableU32UsizeAtomId
      canonMedian3RecU32UsizeAtomId canonSort4StableU32UsizeAtomId
      ipnsortHeapsortU32UsizeSym = true ∧
    isIpnsortU32UsizeAtom ipnsortU32UsizeCanonAtom canonQuicksortU32UsizeAtomId = true := by
  decide +kernel

private theorem smoke_ipnsort_u32_u32_bundled
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (len : Nat)
    (hIpnCode : ctx ⊢ CodeAtomLoaded ipnsortU32U32CanonAtom pl)
    (hIpnVen : ctx ⊢ AtomVeneersLoaded ipnsortU32U32CanonAtom pl)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortU32U32CanonAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortU32U32CanonAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3RecU32U32CanonAtom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortU32U32CanonAtom pl)
    (hHeapAddr : pl.symAddr ipnsortHeapsortU32U32Sym = pl.atomAddr heapsortU32U32CanonAtom.id)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym) (ipnsortMemcpySpec .full dstBs srcBs 0)) :
    AbiCallOk onExit (pl.atomAddr ipnsortU32U32CanonAtom.id) ctx
      (ipnsortU32U32Spec bs len (quicksortU32U32StackNeed (ipnsortLimit len) len 0)).toAbiSpec .sysv :=
  ruststd_ipnsort_u32_u32_bundled_abi_ok
    ipnsortU32U32CanonAtom quicksortU32U32CanonAtom median3RecU32U32CanonAtom heapsortU32U32CanonAtom
    ipnsortHeapsortU32U32Sym ipnsortPanicOnOrdViolationSym bs len
    (quicksortU32U32StackNeed (ipnsortLimit len) len 0) 0
    canon_u32_u32_match.2.2.2 canon_u32_u32_match.2.2.1
    canon_u32_u32_match.2.1 canon_u32_u32_match.1
    (Nat.le_refl _) hIpnCode hIpnVen hQuickCode hQuickVen hMed3Code hHeapCode hHeapAddr hMemcpy

private theorem smoke_ipnsort_u32_usize_bundled
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (len : Nat)
    (hIpnCode : ctx ⊢ CodeAtomLoaded ipnsortU32UsizeCanonAtom pl)
    (hIpnVen : ctx ⊢ AtomVeneersLoaded ipnsortU32UsizeCanonAtom pl)
    (hQuickCode : ctx ⊢ CodeAtomLoaded quicksortU32UsizeCanonAtom pl)
    (hQuickVen : ctx ⊢ AtomVeneersLoaded quicksortU32UsizeCanonAtom pl)
    (hSort8Code : ctx ⊢ CodeAtomLoaded sort8StableU32UsizeCanonAtom pl)
    (hSort8Ven : ctx ⊢ AtomVeneersLoaded sort8StableU32UsizeCanonAtom pl)
    (hMed3Code : ctx ⊢ CodeAtomLoaded median3RecU32UsizeCanonAtom pl)
    (hSort4Code : ctx ⊢ CodeAtomLoaded sort4StableU32UsizeCanonAtom pl)
    (hHeapCode : ctx ⊢ CodeAtomLoaded heapsortU32UsizeCanonAtom pl)
    (hHeapAddr : pl.symAddr ipnsortHeapsortU32UsizeSym = pl.atomAddr heapsortU32UsizeCanonAtom.id) :
    AbiCallOk onExit (pl.atomAddr ipnsortU32UsizeCanonAtom.id) ctx
      (ipnsortU32UsizeSpec bs len (quicksortU32UsizeStackNeed (ipnsortLimit len) len)).toAbiSpec .sysv :=
  ruststd_ipnsort_u32_usize_bundled_abi_ok
    ipnsortU32UsizeCanonAtom quicksortU32UsizeCanonAtom sort8StableU32UsizeCanonAtom
    median3RecU32UsizeCanonAtom sort4StableU32UsizeCanonAtom heapsortU32UsizeCanonAtom
    ipnsortHeapsortU32UsizeSym ipnsortPanicOnOrdViolationSym bs len
    (quicksortU32UsizeStackNeed (ipnsortLimit len) len)
    canon_u32_usize_match.2.2.2.2.2 canon_u32_usize_match.2.2.2.2.1
    canon_u32_usize_match.2.2.2.1 canon_u32_usize_match.2.1
    canon_u32_usize_match.2.2.1 canon_u32_usize_match.1
    (Nat.le_refl _) hIpnCode hIpnVen hQuickCode hQuickVen hSort8Code hSort8Ven
    hMed3Code hSort4Code hHeapCode hHeapAddr

end VerifiedLibraries.RustStd.Testing
